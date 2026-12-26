/-
  DeepSonarVulnology 命令行入口。
  支持单次验证（`verify`）、常驻 JSONL 服务（`serve`）与规则目录查询（`list`）。
-/
import DeepSonarVulnology.Runner.Kernel

open Lean
open DeepSonarVulnology.Runner

private structure CliOpts where
  cmd : String := "verify"
  inputFile : Option System.FilePath := none
  baseDir : System.FilePath := "."
  blobDir : Option System.FilePath := none
  oleanDir : Option System.FilePath := none

private def parseArgs (args : List String) : Except String CliOpts := do
  let mut opts : CliOpts := {}
  let mut rest := args
  match rest with
  | c :: tl =>
    if c == "verify" || c == "serve" || c == "list" then
      opts := { opts with cmd := c }
      rest := tl
    else if c == "-h" || c == "--help" then
      opts := { opts with cmd := "help" }
      rest := []
  | [] => pure ()

  while !rest.isEmpty do
    match rest with
    | "--base-dir" :: dir :: tl =>
      opts := { opts with baseDir := System.FilePath.mk dir }
      rest := tl
    | "--blob-dir" :: dir :: tl =>
      opts := { opts with blobDir := some (System.FilePath.mk dir) }
      rest := tl
    | "--olean-dir" :: dir :: tl =>
      opts := { opts with oleanDir := some (System.FilePath.mk dir) }
      rest := tl
    | "-h" :: _ | "--help" :: _ =>
      return { opts with cmd := "help" }
    | flag :: tl =>
      if flag.startsWith "-" then
        throw s!"未知参数: {flag}"
      else
        opts := { opts with inputFile := some (System.FilePath.mk flag) }
        rest := tl
    | [] => break
  return opts

private def printUsage : IO Unit := do
  IO.println "deepsonar-vulnology — DeepSonar 原生 Lean 4 形式化漏洞与门禁验证内核"
  IO.println ""
  IO.println "用法:"
  IO.println "  deepsonar-vulnology verify [evidence.json] [--base-dir DIR] [--blob-dir DIR] [--olean-dir DIR]"
  IO.println "  deepsonar-vulnology serve                  [--base-dir DIR] [--blob-dir DIR] [--olean-dir DIR]"
  IO.println "  deepsonar-vulnology list"

private def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  let mut acc := ""
  repeat do
    let chunk ← stdin.getLine
    if chunk.isEmpty then
      break
    acc := acc ++ chunk
  return acc

private def verdictOf (j : Json) : String :=
  match j.getObjValAs? String "verdict" with
  | .ok s => s
  | .error _ => ""

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error err =>
      IO.eprintln s!"参数错误: {err}"
      return 2

  match opts.cmd with
  | "help" =>
    printUsage
    return 0
  | "list" =>
    let entries := registry.map fun spec =>
      Json.mkObj [
        ("id", .str spec.id),
        ("aliases", Json.arr (spec.aliases.map Json.str).toArray),
        ("mode", .str (if spec.mode == .witness then "witness" else "decidable")),
        ("lifts", Json.arr (spec.lifts.map (fun l => Json.str l.parentId)).toArray)
      ]
    IO.println (Json.pretty (Json.arr entries.toArray))
    return 0
  | "serve" =>
    let dirs ← resolveOleanDirs opts.oleanDir
    let env ← loadKernelEnv dirs
    let resolvedBlobDir ← match opts.blobDir with
      | some d => pure (some d)
      | none => pure ((← IO.getEnv "DEEPSONAR_VULNOLOGY_BLOB_DIR").map System.FilePath.mk)
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    repeat do
      let line ← stdin.getLine
      if line.isEmpty then
        break
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty then
        continue
      let resp ← match Json.parse trimmed with
        | .ok payload => verifyRequest env opts.baseDir payload resolvedBlobDir
        | .error err => pure (Json.mkObj [
            ("verdict", .str "rejected"),
            ("error", .str s!"非法 JSON: {err}")
          ])
      stdout.putStrLn resp.compress
      stdout.flush
    return 0
  | _ =>
    let raw ← match opts.inputFile with
      | some p => IO.FS.readFile p
      | none => readAllStdin
    let payload ← match Json.parse raw with
      | .ok j => pure j
      | .error err =>
        IO.println (Json.pretty (Json.mkObj [
          ("verdict", .str "rejected"),
          ("error", .str s!"非法 JSON: {err}")
        ]))
        return 1
    let dirs ← resolveOleanDirs opts.oleanDir
    let env ← loadKernelEnv dirs
    let resolvedBlobDir ← match opts.blobDir with
      | some d => pure (some d)
      | none => pure ((← IO.getEnv "DEEPSONAR_VULNOLOGY_BLOB_DIR").map System.FilePath.mk)
    let resp ← verifyRequest env opts.baseDir payload resolvedBlobDir
    IO.println (Json.pretty resp)
    match verdictOf resp with
    | "proved" | "safe" => return 0
    | _ => return 1

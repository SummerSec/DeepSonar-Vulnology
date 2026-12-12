/-
  `lake lint` 原生健全性审计驱动：
  1. 扫描 `DeepSonarVulnology/` 下全部 `.lean` 源文件，禁止出现 `sorry`、`admit`、`axiom`、`unsafe`、`implemented_by`、`@[extern`
  2. 加载预编译内核环境，审计全部注册规则的可靠性定理与父级提升定理公理集合，确保只依赖三个标准公理
-/
import Lean
import DeepSonarVulnology.Core.Audit
import DeepSonarVulnology.Runner.Kernel
import DeepSonarVulnology.Runner.Registry

open Lean
open DeepSonarVulnology.Core
open DeepSonarVulnology.Runner

private partial def collectLeanFiles (dir : System.FilePath) : IO (List System.FilePath) := do
  let mut acc : List System.FilePath := []
  if !(← dir.pathExists) then
    return acc
  for entry in (← dir.readDir) do
    let p := entry.path
    if ← p.isDir then
      acc := acc ++ (← collectLeanFiles p)
    else if p.extension == some "lean" then
      acc := acc ++ [p]
  return acc

private def forbiddenPatterns : List (String × String) := [
  ("sorry", "禁止出现 sorry 占位证明"),
  ("admit", "禁止出现 admit 跳过证明"),
  ("axiom ", "禁止声明自定义公理"),
  ("unsafe ", "禁止使用 unsafe 代码"),
  ("implemented_by", "禁止使用 implemented_by 绕过内核"),
  ("@[extern", "禁止使用外部 FFI 声明")
]

private def stripLineComment (line : String) : String :=
  match line.splitOn "--" with
  | head :: _ => head
  | [] => ""

private def auditSourceFile (path : System.FilePath) : IO (List String) := do
  let content ← IO.FS.readFile path
  let mut errs : List String := []
  let mut inBlockComment := false
  for (line, idx) in content.splitOn "\n" |>.zipIdx do
    let trimmed := line.trim
    if trimmed.startsWith "/-" then
      if !(trimmed.endsWith "-/") then
        inBlockComment := true
      continue
    if inBlockComment then
      if trimmed.endsWith "-/" then
        inBlockComment := false
      continue
    let code := stripLineComment line
    for (pat, reason) in forbiddenPatterns do
      if (code.splitOn pat).length > 1 then
        errs := errs ++ [s!"{path}:{idx + 1}: {reason}（命中 '{pat}'）"]
  return errs

private def auditRegisteredAxioms (env : Environment) : List String := Id.run do
  let mut errs : List String := []
  for spec in registry do
    let decls := spec.soundThm :: spec.lifts.map (·.liftThm)
    for d in decls do
      if env.find? d |>.isNone then
        errs := errs ++ [s!"规则 {spec.id} 引用了不存在的声明: {d}"]
      else
        let (_, st) := (CollectAxioms.collect d).run env {}
        for ax in st.axioms.toList do
          if !permittedAxioms.contains ax then
            errs := errs ++ [s!"规则 {spec.id} 的定理 {d} 依赖禁止公理: {ax}"]
  return errs

def main : IO UInt32 := do
  let files ← collectLeanFiles (System.FilePath.mk "DeepSonarVulnology")
  let mut errs : List String := []
  for f in files do
    errs := errs ++ (← auditSourceFile f)

  let dirs ← resolveOleanDirs none
  let env ← loadKernelEnv dirs
  errs := errs ++ auditRegisteredAxioms env

  if errs.isEmpty then
    IO.println s!"DeepSonarVulnology 审计通过: 扫描 {files.length} 个 Lean 源文件，审计 {registry.length} 条内核规则，零 sorry / 零自定义公理"
    return 0
  else
    for e in errs do
      IO.eprintln s!"[LINT FAIL] {e}"
    return 1

/-
  运行器公共类型、JSON 编码器与宿主侧源码字节核验。
  源码绑定对齐 DeepSonar `docs/EVIDENCE_TRACE.md`：
  - 拒绝符号链接与越出 `baseDir` 的路径
  - 共享 8 MiB 读取预算
  - 真实计算字节区间 SHA-256 并比对声明摘要
-/
import Lean
import DeepSonarVulnology.Core.Sha256

namespace DeepSonarVulnology.Runner

open Lean
open DeepSonarVulnology.Core.Sha256

/-- 核验模式：双向可判定 vs 单向轨迹见证（禁止证明安全）。 -/
inductive CheckMode where
  | decidable
  | witness
  deriving DecidableEq, Repr

/-- 父级分类提升定理描述。 -/
structure LiftSpec where
  parentId : String
  liftThm : Name

/-- 验证规则注册表项。 -/
structure RuleSpec where
  id : String
  aliases : List String := []
  mode : CheckMode
  checkFn : Name
  soundThm : Name
  encode : Json → Except String Expr
  diagnose : Json → List String := fun _ => []
  classifyState : Option (Json → String) := none
  lifts : List LiftSpec := []

/-- 通过宿主核验的外部源码切片记录。 -/
structure VerifiedSource where
  path : String
  sha256 : String
  startByte : Nat
  endByte : Nat
  byteCount : Nat
  deriving Repr

def VerifiedSource.toJson (s : VerifiedSource) : Json :=
  Json.mkObj [
    ("path", .str s.path),
    ("sha256", .str s.sha256),
    ("start_byte", .num s.startByte),
    ("end_byte", .num s.endByte),
    ("byte_count", .num s.byteCount)
  ]

/-! ### Lean 4 内核 `Expr` 构造辅助函数 -/

def boolExpr (b : Bool) : Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

def natExpr (n : Nat) : Expr :=
  mkNatLit n

def intExpr (i : Int) : Expr :=
  match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

def optExpr (ty : Expr) (enc : α → Expr) : Option α → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) ty
  | some v => mkApp2 (mkConst ``Option.some [Level.zero]) ty (enc v)

def listExpr (ty : Expr) (enc : α → Expr) : List α → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) ty
  | x :: xs => mkApp3 (mkConst ``List.cons [Level.zero]) ty (enc x) (listExpr ty enc xs)

/-- 构造 `Eq.refl (α := Bool) b` 证明项。 -/
def boolRefl (b : Bool) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (boolExpr b)

/-! ### JSON 严格字段读取辅助函数 -/

def reqObj (j : Json) (field : String) : Except String Json := do
  match j.getObjVal? field with
  | .ok (.obj m) => return .obj m
  | .ok _ => throw s!"字段 '{field}' 必须是 JSON 对象"
  | .error _ => throw s!"缺少必填对象字段 '{field}'"

def reqBool (j : Json) (field : String) : Except String Bool :=
  match j.getObjValAs? Bool field with
  | .ok b => .ok b
  | .error _ => .error s!"缺少或非法的布尔字段 '{field}'"

def optBoolDef (j : Json) (field : String) (default : Bool) : Except String Bool :=
  match j.getObjVal? field with
  | .error _ => .ok default
  | .ok .null => .ok default
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"字段 '{field}' 必须是布尔值"

def reqOptBool (j : Json) (field : String) : Except String (Option Bool) :=
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.bool b) => .ok (some b)
  | .ok _ => .error s!"字段 '{field}' 必须是布尔值或 null"

def reqStr (j : Json) (field : String) : Except String String :=
  match j.getObjValAs? String field with
  | .ok s => .ok s
  | .error _ => .error s!"缺少或非法的字符串字段 '{field}'"

def reqNat (j : Json) (field : String) : Except String Nat :=
  match j.getObjValAs? Nat field with
  | .ok n => .ok n
  | .error _ => .error s!"缺少或非法的自然数字段 '{field}'"

def reqInt (j : Json) (field : String) : Except String Int :=
  match j.getObjValAs? Int field with
  | .ok i => .ok i
  | .error _ => .error s!"缺少或非法的整数字段 '{field}'"

/-! ### 宿主侧源码 SHA-256、字节区间与符号链接核验 -/

private def maxSharedSourceBytes : Nat := 8 * 1024 * 1024

private def isSafeRelativePath (p : String) : Bool :=
  if p.isEmpty || p.startsWith "/" || p.startsWith "\\" then false
  else
    let parts := p.splitOn "/"
    parts.all fun seg => seg != ".." && seg != "" && !(seg.contains '\\')

private def checkNoSymlinkPrefix (baseDir : System.FilePath) (relPath : String) : IO Bool := do
  let canonBase ← try
    IO.FS.realPath baseDir
  catch _ =>
    return false
  let parts := relPath.splitOn "/"
  let mut cur := canonBase
  for seg in parts do
    cur := cur / seg
    let resolved ← try
      let r ← IO.FS.realPath cur
      pure (some r)
    catch _ =>
      pure none
    match resolved with
    | none => return false
    | some r =>
      if r.toString != cur.toString then
        return false
  return true

/-- 核验请求中的 `sources` 数组（可选）；若提供，每一项均必须通过路径、符号链接、预算与 SHA-256 核验。 -/
def validateSources (baseDir : System.FilePath) (payload : Json) :
    IO (Except String (List VerifiedSource)) := do
  let rawSources := match payload.getObjVal? "sources" with
    | .ok (.arr arr) => some arr
    | .ok .null => none
    | .error _ => none
    | .ok _ => some #[] -- 触发下方校验
  match payload.getObjVal? "sources" with
  | .ok (.arr _) | .ok .null | .error _ => pure ()
  | .ok _ => return .error "字段 'sources' 必须是数组"
  let some arr := rawSources | return .ok []
  let mut verified : List VerifiedSource := []
  let mut totalBytes : Nat := 0
  for item in arr do
    let .ok relPath := reqStr item "path"
      | return .error "sources 项缺少字符串字段 'path'"
    let .ok expectedSha := reqStr item "sha256"
      | return .error s!"sources[{relPath}] 缺少字符串字段 'sha256'"
    if !isSafeRelativePath relPath then
      return .error s!"拒绝非法或越界源码路径: {relPath}"
    let noSymlink ← checkNoSymlinkPrefix baseDir relPath
    if !noSymlink then
      return .error s!"拒绝不存在或包含符号链接的源码路径: {relPath}"
    let fullPath := baseDir / relPath
    let content ← try
      IO.FS.readBinFile fullPath
    catch err =>
      return .error s!"读取源码文件失败 ({relPath}): {err}"
    let startByte := match item.getObjValAs? Nat "start_byte" with
      | .ok n => n
      | .error _ => 0
    let endByte := match item.getObjValAs? Nat "end_byte" with
      | .ok n => n
      | .error _ => content.size
    if startByte > endByte || endByte > content.size then
      return .error s!"源码字节区间越界 ({relPath}): [{startByte}, {endByte}) 超出文件长度 {content.size}"
    let sliceLen := endByte - startByte
    totalBytes := totalBytes + sliceLen
    if totalBytes > maxSharedSourceBytes then
      return .error s!"源码共享读取预算超过 8 MiB 上限 ({totalBytes} bytes)"
    let slice := content.extract startByte endByte
    let actualSha := digestHex slice
    if actualSha.toLower != expectedSha.toLower then
      return .error s!"源码 SHA-256 摘要不匹配 ({relPath}): 期望 {expectedSha}，实测 {actualSha}"
    verified := verified ++ [{
      path := relPath
      sha256 := actualSha
      startByte := startByte
      endByte := endByte
      byteCount := sliceLen
    }]
  return .ok verified

end DeepSonarVulnology.Runner

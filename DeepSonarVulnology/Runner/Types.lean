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

/-- 通过宿主核验的外部证据切片记录（本地工作区文件或受管不可变 CAS Blob）。 -/
structure VerifiedSource where
  kind : String := "workspace"
  path : String
  sha256 : String
  startByte : Nat
  endByte : Nat
  byteCount : Nat
  sliceSha256 : Option String := none
  deriving Repr

def VerifiedSource.toJson (s : VerifiedSource) : Json :=
  let base : List (String × Json) := [
    ("kind", .str s.kind),
    ("path", .str s.path),
    ("sha256", .str s.sha256),
    ("start_byte", .num s.startByte),
    ("end_byte", .num s.endByte),
    ("byte_count", .num s.byteCount)
  ]
  match s.sliceSha256 with
  | some h => Json.mkObj (base ++ [("slice_sha256", .str h)])
  | none => Json.mkObj base

/-- 验证规则注册表项。 -/
structure RuleSpec where
  id : String
  aliases : List String := []
  mode : CheckMode
  checkFn : Name
  soundThm : Name
  encode : List VerifiedSource → Json → Except String Expr
  diagnose : List VerifiedSource → Json → List String := fun _ _ => []
  classifyState : Option (Json → String) := none
  lifts : List LiftSpec := []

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

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isHexChar (c : Char) : Bool :=
  isLowerHexChar c || ('A' ≤ c && c ≤ 'F')

def isSha256Hex (s : String) : Bool :=
  let cs := s.toList
  cs.length == 64 && cs.all isHexChar

private def isLowerSha256Hex (s : String) : Bool :=
  let cs := s.toList
  cs.length == 64 && cs.all isLowerHexChar

private def isLowerShardHex (shard fullSha : String) : Bool :=
  let scs := shard.toList
  scs.length == 2 && scs.all isLowerHexChar && scs == fullSha.toList.take 2

private def isLowerUuid (s : String) : Bool :=
  let parts := s.splitOn "-"
  match parts with
  | [a, b, c, d, e] =>
    a.toList.length == 8 && a.toList.all isLowerHexChar &&
    b.toList.length == 4 && b.toList.all isLowerHexChar &&
    c.toList.length == 4 && c.toList.all isLowerHexChar &&
    d.toList.length == 4 && d.toList.all isLowerHexChar &&
    e.toList.length == 12 && e.toList.all isLowerHexChar
  | _ => false

/-- 校验并提取受管不可变 CAS Blob URI 内嵌的 64 位小写 SHA-256。
    严格对齐 DeepSonar `apps/scheduler/src/blob-store/keys.ts` 的 3 类已发布键格式：
    - `shared-assets/sha256/<2-hex>/<64-hex>`
    - `workspace-snapshots/sha256/<2-hex>/<64-hex>`
    - `traffic-evidence/<uuid>/<uuid>/<2-hex>/<64-hex>` -/
def parseManagedCasBlobUri (uri : String) : Except String String := do
  if !isSafeRelativePath uri then
    throw s!"拒绝非法或越界 cas_blob URI: {uri}"
  if uri.contains '.' then
    throw s!"拒绝未发布临时上传或含点段的 cas_blob URI: {uri}"
  match uri.splitOn "/" with
  | ["shared-assets", "sha256", shard, fullSha] =>
    if !isLowerSha256Hex fullSha || !isLowerShardHex shard fullSha then
      throw s!"非法 shared-assets cas_blob URI 或分片前缀不匹配: {uri}"
    return fullSha
  | ["workspace-snapshots", "sha256", shard, fullSha] =>
    if !isLowerSha256Hex fullSha || !isLowerShardHex shard fullSha then
      throw s!"非法 workspace-snapshots cas_blob URI 或分片前缀不匹配: {uri}"
    return fullSha
  | ["traffic-evidence", pid, aid, shard, fullSha] =>
    if !isLowerUuid pid || !isLowerUuid aid then
      throw s!"非法 traffic-evidence cas_blob URI 作用域 UUID: {uri}"
    if !isLowerSha256Hex fullSha || !isLowerShardHex shard fullSha then
      throw s!"非法 traffic-evidence cas_blob URI 或分片前缀不匹配: {uri}"
    return fullSha
  | _ =>
    throw s!"不支持的受管 cas_blob URI 格式: {uri}"

/-- 核验请求中的 `sources` 数组（可选）；支持本地工作区文件（`workspace`）与受管不可变 CAS Blob（`cas_blob`）。
    每一项均必须通过路径安全、逐级防符号链接、跨项共享 8 MiB 预算与纯 Lean 4 SHA-256 核验。 -/
def validateSources (baseDir : System.FilePath) (blobDir : Option System.FilePath) (payload : Json) :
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
    let kind ← match item.getObjVal? "kind" with
      | .error _ | .ok .null => pure "workspace"
      | .ok (.str s) => pure s
      | .ok _ => return .error "sources 项字段 'kind' 必须是字符串"
    if kind == "workspace" then
      if (item.getObjVal? "blob_uri").isOk then
        return .error "sources[workspace] 不得包含 'blob_uri' 字段"
      let .ok relPath := reqStr item "path"
        | return .error "sources 项缺少字符串字段 'path'"
      let .ok expectedSha := reqStr item "sha256"
        | return .error s!"sources[{relPath}] 缺少字符串字段 'sha256'"
      if !isSha256Hex expectedSha then
        return .error s!"sources[{relPath}] 的 'sha256' 必须是 64 位十六进制摘要"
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
        kind := "workspace"
        path := relPath
        sha256 := actualSha
        startByte := startByte
        endByte := endByte
        byteCount := sliceLen
      }]
    else if kind == "cas_blob" then
      if (item.getObjVal? "path").isOk then
        return .error "sources[cas_blob] 不得包含 'path' 字段，请使用 'blob_uri'"
      let .ok blobUri := reqStr item "blob_uri"
        | return .error "sources[cas_blob] 缺少字符串字段 'blob_uri'"
      let .ok expectedSha := reqStr item "sha256"
        | return .error s!"sources[{blobUri}] 缺少字符串字段 'sha256'"
      if !isSha256Hex expectedSha then
        return .error s!"sources[{blobUri}] 的 'sha256' 必须是 64 位十六进制摘要"
      let some rootDir := blobDir
        | return .error "未配置 --blob-dir，拒绝 cas_blob 证据锚定"
      let embeddedSha ← match parseManagedCasBlobUri blobUri with
        | .ok s => pure s
        | .error err => return .error err
      if embeddedSha != expectedSha.toLower then
        return .error s!"cas_blob URI 内嵌摘要与声明 'sha256' 不一致 ({blobUri}): URI={embeddedSha}，声明={expectedSha}"
      let noSymlink ← checkNoSymlinkPrefix rootDir blobUri
      if !noSymlink then
        return .error s!"拒绝不存在或包含符号链接的 cas_blob 路径: {blobUri}"
      let fullPath := rootDir / blobUri
      let content ← try
        IO.FS.readBinFile fullPath
      catch err =>
        return .error s!"读取 cas_blob 文件失败 ({blobUri}): {err}"
      totalBytes := totalBytes + content.size
      if totalBytes > maxSharedSourceBytes then
        return .error s!"源码与 cas_blob 共享读取预算超过 8 MiB 上限 ({totalBytes} bytes)"
      let actualFullSha := digestHex content
      if actualFullSha.toLower != expectedSha.toLower then
        return .error s!"cas_blob 全量 SHA-256 摘要不匹配 ({blobUri}): 期望 {expectedSha}，实测 {actualFullSha}"
      let hasStart := (item.getObjVal? "start_byte").isOk
      let hasEnd := (item.getObjVal? "end_byte").isOk
      let hasSliceSha := (item.getObjVal? "slice_sha256").isOk
      let (startByte, endByte, sliceShaOpt) ←
        if hasStart || hasEnd || hasSliceSha then
          let sByte := match item.getObjValAs? Nat "start_byte" with
            | .ok n => n
            | .error _ => 0
          let eByte := match item.getObjValAs? Nat "end_byte" with
            | .ok n => n
            | .error _ => content.size
          if sByte > eByte || eByte > content.size then
            return .error s!"cas_blob 字节区间越界 ({blobUri}): [{sByte}, {eByte}) 超出文件长度 {content.size}"
          let .ok expectedSliceSha := reqStr item "slice_sha256"
            | return .error s!"cas_blob 指定字节区间时必须提供 'slice_sha256' ({blobUri})"
          if !isSha256Hex expectedSliceSha then
            return .error s!"sources[{blobUri}] 的 'slice_sha256' 必须是 64 位十六进制摘要"
          let slice := content.extract sByte eByte
          let actualSliceSha := digestHex slice
          if actualSliceSha.toLower != expectedSliceSha.toLower then
            return .error s!"cas_blob 切片 SHA-256 摘要不匹配 ({blobUri}): 期望 {expectedSliceSha}，实测 {actualSliceSha}"
          pure (sByte, eByte, some actualSliceSha)
        else
          pure (0, content.size, none)
      verified := verified ++ [{
        kind := "cas_blob"
        path := blobUri
        sha256 := actualFullSha
        startByte := startByte
        endByte := endByte
        byteCount := endByte - startByte
        sliceSha256 := sliceShaOpt
      }]
    else
      return .error s!"不支持的 sources 项类型 'kind': {kind}（可选: workspace | cas_blob）"
  return .ok verified

end DeepSonarVulnology.Runner

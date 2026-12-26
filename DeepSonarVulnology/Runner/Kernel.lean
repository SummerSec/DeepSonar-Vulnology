/-
  进程内 Lean 4 C++ 内核验证器与公理审计。
  直接调用 `Environment.addDeclCore`（`trustLevel := 0`）将待证命题提交至
  真实 Lean 4 内核，完成定理检查、父级分类链式提升与公理白名单审计。
-/
import Lean
import DeepSonarVulnology.Core.Audit
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Runner.Types
import DeepSonarVulnology.Runner.Registry

namespace DeepSonarVulnology.Runner

open Lean
open DeepSonarVulnology.Core

/-- 解析 `.olean` 搜索路径。 -/
def resolveOleanDirs (optDir : Option System.FilePath := none) : IO (List System.FilePath) := do
  let mut dirs : List System.FilePath := []
  if let some d := optDir then
    dirs := dirs ++ [d]
  if let some envDir ← IO.getEnv "DEEPSONAR_VULNOLOGY_OLEAN_DIR" then
    dirs := dirs ++ [System.FilePath.mk envDir]
  dirs := dirs ++ [System.FilePath.mk ".lake/build/lib/lean"]
  let appDir ← IO.appDir
  dirs := dirs ++ [appDir / ".." / "lib" / "lean"]
  return dirs

/-- 以 `trustLevel := 0` 一次性加载预编译规则模块环境。 -/
def loadKernelEnv (oleanDirs : List System.FilePath := []) : IO Environment := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot oleanDirs
  Lean.importModules adapterImports {} (trustLevel := 0)

private def collectDeclAxioms (env : Environment) (declName : Name) : List Name :=
  collectEnvAxioms env declName

private def auditDecls (env : Environment) (decls : List Name) : Except String (List String) := do
  let mut all : List Name := []
  for d in decls do
    for ax in collectDeclAxioms env d do
      if !permittedAxioms.contains ax then
        throw s!"检测到禁止的内核公理（声明 {d}）: {ax}"
      if !all.contains ax then
        all := all ++ [ax]
  return (all.map (·.toString)).mergeSort (· < ·)

private def submitTheorem (env : Environment) (name : Name) (type value : Expr) :
    Except String Environment :=
  let decl := Declaration.thmDecl {
    name := name
    levelParams := []
    type := type
    value := value
  }
  match env.addDeclCore 0 0 decl none with
  | .ok env' => .ok env'
  | .error ex =>
    match ex with
    | .appTypeMismatch .. => .error "Lean 4 内核拒绝证明项（参数类型不匹配，前提不满足）"
    | .declTypeMismatch .. => .error "Lean 4 内核拒绝定理声明（声明类型不匹配）"
    | .unknownConstant _ n => .error s!"Lean 4 内核错误：未知常量 {n}"
    | _ => .error "Lean 4 内核拒绝证明声明"

/-- 从可靠性定理签名提取 `(EvidenceType, PredicateLambda)`。
    - `decidable`: `∀ e : E, Iff (eval e = true) (P e)`
    - `witness`:   `∀ e : E, eval e = true → P e` -/
private def extractPredFromSound (env : Environment) (mode : CheckMode) (soundThm : Name) :
    Except String (Expr × Expr) := do
  let some info := env.find? soundThm
    | throw s!"环境中缺少可靠性定理: {soundThm}"
  match info.type with
  | .forallE binderName evTy body binderInfo =>
    match mode with
    | .decidable =>
      if body.isAppOfArity ``Iff 2 then
        let propBody := body.appArg!
        return (evTy, Expr.lam binderName evTy propBody binderInfo)
      else
        throw s!"可判定可靠性定理 {soundThm} 缺少 Iff 结论"
    | .witness =>
      match body with
      | .forallE _ _ propBody _ =>
        return (evTy, Expr.lam binderName evTy (propBody.lowerLooseBVars 1 1) binderInfo)
      | _ => throw s!"见证可靠性定理 {soundThm} 缺少蕴含结论"
  | _ => throw s!"可靠性定理 {soundThm} 缺少全称量化绑定"

private def instantiateLiftTarget (env : Environment) (liftThm : Name) (args : Array Expr) :
    Except String Expr := do
  let some info := env.find? liftThm
    | throw s!"环境中缺少父级提升定理: {liftThm}"
  let mut cur := info.type
  for arg in args do
    match cur with
    | .forallE _ _ body _ => cur := body.instantiate1 arg
    | _ => throw s!"提升定理 {liftThm} 参数数量不足"
  return cur

private def buildVerdictJson
    (verdict ruleId : String)
    (reportable : Option Bool)
    (claimState : Option String)
    (lifted : List String)
    (failedGates : List String)
    (axioms : List String)
    (sources : List VerifiedSource)
    (elapsedMs : Float)
    (errMsg : Option String := none) : Json :=
  let base : List (String × Json) := [
    ("verdict", .str verdict),
    ("rule", .str ruleId),
    ("lifted_parents", Json.arr (lifted.map Json.str).toArray),
    ("failed_gates", Json.arr (failedGates.map Json.str).toArray),
    ("axioms", Json.arr (axioms.map Json.str).toArray),
    ("verified_sources", Json.arr (sources.map VerifiedSource.toJson).toArray),
    ("elapsed_ms", Json.num (JsonNumber.mk (Int.ofNat (elapsedMs * 10.0).round.toUInt64.toNat) 1))
  ]
  let withRep := match reportable with
    | some r => base ++ [("reportable", .bool r)]
    | none => base
  let withState := match claimState with
    | some cs => withRep ++ [("claim_state", .str cs)]
    | none => withRep
  let fields := match errMsg with
    | some e => withState ++ [("error", .str e)]
    | none => withState
  Json.mkObj fields

/-- 提取请求中的规则标识（兼容 `rule` 与 `cwe` 两种键名）。 -/
private def extractRuleKey (payload : Json) : Except String String :=
  match payload.getObjValAs? String "rule" with
  | .ok s => .ok s
  | .error _ =>
    match payload.getObjValAs? String "cwe" with
    | .ok s => .ok s
    | .error _ => .error "请求缺少字符串字段 'rule'（或 'cwe'）"

/-- 对单条 JSON 证据请求执行完整内核证明、父级提升与公理审计。 -/
def verifyRequest (baseEnv : Environment) (baseDir : System.FilePath) (payload : Json)
    (blobDir : Option System.FilePath := none) : IO Json := do
  let t0 ← IO.monoNanosNow
  let elapsedMs := fun (t1 : Nat) => (t1 - t0).toFloat / 1000000.0

  let .ok ruleKey := extractRuleKey payload
    | return buildVerdictJson "rejected" "" none none [] [] [] []
        (elapsedMs (← IO.monoNanosNow)) (some "请求缺少字符串字段 'rule'（或 'cwe'）")

  let some spec := findRule ruleKey
    | return buildVerdictJson "rejected" ruleKey none none [] [] [] []
        (elapsedMs (← IO.monoNanosNow)) (some s!"不支持的规则或 CWE: {ruleKey}")

  let expect := match payload.getObjValAs? String "expect" with
    | .ok s => s
    | .error _ => "vulnerable"
  if expect != "vulnerable" && expect != "safe" then
    return buildVerdictJson "rejected" spec.id none none [] [] [] []
      (elapsedMs (← IO.monoNanosNow)) (some s!"非法 expect 值: {expect}（可选: vulnerable | safe）")

  -- 轨迹见证类规则明确拦截 `expect = "safe"` 过度声明
  if expect == "safe" && spec.mode == .witness then
    return buildVerdictJson "rejected" spec.id (some false) none []
      ["Witness.cannot_prove_safety_from_single_trace"] [] []
      (elapsedMs (← IO.monoNanosNow))
      (some s!"{spec.id} 为执行轨迹见证模式：单条未触发轨迹不能证明安全")

  -- 第一步：宿主侧源码与受管 CAS Blob SHA-256、字节区间及符号链接核验
  let sources ← match ← validateSources baseDir blobDir payload with
    | .ok s => pure s
    | .error err =>
      return buildVerdictJson "rejected" spec.id (some false) none []
        ["SourceBinding.verification_failed"] [] []
        (elapsedMs (← IO.monoNanosNow)) (some err)

  -- 第二步：将 JSON 证据编码为带类型的 Lean 4 内核 Expr
  let evJson ← match payload.getObjVal? "evidence" with
    | .ok j => pure j
    | .error _ =>
      return buildVerdictJson "rejected" spec.id (some false) none [] [] [] sources
        (elapsedMs (← IO.monoNanosNow)) (some "请求缺少 'evidence' 字段")

  let evExpr ← match spec.encode sources evJson with
    | .ok e => pure e
    | .error err =>
      return buildVerdictJson "rejected" spec.id (some false) none [] [] [] sources
        (elapsedMs (← IO.monoNanosNow)) (some err)

  let claimState := spec.classifyState.map fun f => f evJson
  let failedGates := spec.diagnose sources evJson

  -- 第三步：提取可靠性定理中的精确类型与谓词
  let (evTy, predLam) ← match extractPredFromSound baseEnv spec.mode spec.soundThm with
    | .ok pair => pure pair
    | .error err =>
      return buildVerdictJson "rejected" spec.id (some false) claimState [] failedGates [] sources
        (elapsedMs (← IO.monoNanosNow)) (some err)

  let targetProp := match predLam with
    | .lam _ _ body _ => body.instantiate1 evExpr
    | _ => mkApp predLam evExpr
  let checkConst := mkConst spec.checkFn
  let soundConst := mkConst spec.soundThm

  let proveHelper := match spec.mode with
    | .decidable => ``fromCheckTrue
    | .witness => ``fromWitnessTrue
  let proveTerm := mkAppN (mkConst proveHelper) #[
    evTy, predLam, checkConst, soundConst, evExpr, boolRefl true
  ]
  let refuteProp := mkApp (mkConst ``Not) targetProp
  let refuteTerm := mkAppN (mkConst ``fromCheckFalse) #[
    evTy, predLam, checkConst, soundConst, evExpr, boolRefl false
  ]

  -- 第四步：提交真实 Lean 4 C++ 内核检验
  let thmName := Name.mkSimple s!"_ds_verify_{spec.id}"
  if expect == "vulnerable" then
    match submitTheorem baseEnv thmName targetProp proveTerm with
    | .error err =>
      return buildVerdictJson "rejected" spec.id (some false) claimState [] failedGates [] sources
        (elapsedMs (← IO.monoNanosNow)) (some err)
    | .ok env1 =>
      -- 链式执行父级分类提升定理，每一步同样经过 Lean 4 内核检验
      let mut curEnv := env1
      let mut curProof := mkConst thmName
      let mut checkedDecls : List Name := [thmName]
      let mut lifted : List String := []
      for (lift, idx) in spec.lifts.zipIdx do
        let liftArgs := #[evExpr, curProof]
        let liftType ← match instantiateLiftTarget curEnv lift.liftThm liftArgs with
          | .ok ty => pure ty
          | .error err =>
            return buildVerdictJson "rejected" spec.id (some false) claimState lifted failedGates [] sources
              (elapsedMs (← IO.monoNanosNow)) (some err)
        let liftVal := mkAppN (mkConst lift.liftThm) liftArgs
        let liftName := Name.mkSimple s!"_ds_lift_{idx}_{lift.parentId}"
        match submitTheorem curEnv liftName liftType liftVal with
        | .ok envNext =>
          curEnv := envNext
          curProof := mkConst liftName
          checkedDecls := checkedDecls ++ [liftName]
          lifted := lifted ++ [lift.parentId]
        | .error err =>
          return buildVerdictJson "rejected" spec.id (some false) claimState lifted failedGates [] sources
            (elapsedMs (← IO.monoNanosNow)) (some err)
      match auditDecls curEnv checkedDecls with
      | .error err =>
        return buildVerdictJson "rejected" spec.id (some false) claimState lifted failedGates [] sources
          (elapsedMs (← IO.monoNanosNow)) (some err)
      | .ok axioms =>
        return buildVerdictJson "proved" spec.id (some true) claimState lifted [] axioms sources
          (elapsedMs (← IO.monoNanosNow))
  else
    match submitTheorem baseEnv thmName refuteProp refuteTerm with
    | .error err =>
      return buildVerdictJson "rejected" spec.id none claimState [] failedGates [] sources
        (elapsedMs (← IO.monoNanosNow)) (some err)
    | .ok env1 =>
      match auditDecls env1 [thmName] with
      | .error err =>
        return buildVerdictJson "rejected" spec.id none claimState [] failedGates [] sources
          (elapsedMs (← IO.monoNanosNow)) (some err)
      | .ok axioms =>
        return buildVerdictJson "safe" spec.id (some false) claimState [] failedGates axioms sources
          (elapsedMs (← IO.monoNanosNow))

end DeepSonarVulnology.Runner

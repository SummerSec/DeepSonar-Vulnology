/-
  验证规则注册表：将结构化 JSON 证据直接编码为 Lean 4 内核 `Expr`，
  关联判定函数、可靠性定理、父级提升定理与失败门禁诊断器。
-/
import DeepSonarVulnology.Runner.Types
import DeepSonarVulnology.Gates.ClaimGates
import DeepSonarVulnology.Gates.PlatformOracle
import DeepSonarVulnology.Domains.Policy
import DeepSonarVulnology.Domains.Web
import DeepSonarVulnology.Domains.OpenHarmony
import DeepSonarVulnology.Domains.Chrome
import DeepSonarVulnology.Domains.Database
import DeepSonarVulnology.Domains.Mobile
import DeepSonarVulnology.Domains.SeverityMatrix
import DeepSonarVulnology.Mechanisms.MemoryBounds
import DeepSonarVulnology.Mechanisms.ArithmeticOverflow
import DeepSonarVulnology.Mechanisms.TraceLifecycle
import DeepSonarVulnology.Mechanisms.CoreEight
import DeepSonarVulnology.Mechanisms.WebExtensions
import DeepSonarVulnology.Mechanisms.HighFreqCwe
import DeepSonarVulnology.Mechanisms.UnifiedFinding

namespace DeepSonarVulnology.Runner

open Lean
open DeepSonarVulnology.Theories.Arithmetic
open DeepSonarVulnology.Gates
open DeepSonarVulnology.Gates.PlatformOracle
open DeepSonarVulnology.Domains
open DeepSonarVulnology.Domains.Web
open DeepSonarVulnology.Domains.OpenHarmony
open DeepSonarVulnology.Domains.Chrome
open DeepSonarVulnology.Domains.Database
open DeepSonarVulnology.Domains.Mobile
open DeepSonarVulnology.Domains.SeverityMatrix
open DeepSonarVulnology.Mechanisms.MemoryBounds
open DeepSonarVulnology.Mechanisms.ArithmeticOverflow
open DeepSonarVulnology.Mechanisms.TraceLifecycle
open DeepSonarVulnology.Mechanisms.CoreEight
open DeepSonarVulnology.Mechanisms.WebExtensions
open DeepSonarVulnology.Mechanisms.HighFreqCwe
open DeepSonarVulnology.Mechanisms.UnifiedFinding

/-- 进程内内核验证器启动时一次性加载的预编译 `.olean` 模块列表。 -/
def adapterImports : Array Import := #[
  { module := `DeepSonarVulnology.Core.Verify },
  { module := `DeepSonarVulnology.Gates.ClaimGates },
  { module := `DeepSonarVulnology.Gates.PlatformOracle },
  { module := `DeepSonarVulnology.Domains.Policy },
  { module := `DeepSonarVulnology.Domains.Web },
  { module := `DeepSonarVulnology.Domains.OpenHarmony },
  { module := `DeepSonarVulnology.Domains.Chrome },
  { module := `DeepSonarVulnology.Domains.Database },
  { module := `DeepSonarVulnology.Domains.Mobile },
  { module := `DeepSonarVulnology.Domains.SeverityMatrix },
  { module := `DeepSonarVulnology.Mechanisms.MemoryBounds },
  { module := `DeepSonarVulnology.Mechanisms.ArithmeticOverflow },
  { module := `DeepSonarVulnology.Mechanisms.TraceLifecycle },
  { module := `DeepSonarVulnology.Mechanisms.CoreEight },
  { module := `DeepSonarVulnology.Mechanisms.WebExtensions },
  { module := `DeepSonarVulnology.Mechanisms.HighFreqCwe },
  { module := `DeepSonarVulnology.Mechanisms.UnifiedFinding }
]

/-! ### 枚举与公共结构解析 + `Expr` 编码 -/

private def parseInterval (j : Json) : Except String IntInterval := do
  return { lo := ← reqInt j "lo", hi := ← reqInt j "hi" }

private def intervalExpr (iv : IntInterval) : Expr :=
  mkApp2 (mkConst ``IntInterval.mk) (intExpr iv.lo) (intExpr iv.hi)

private def parseTransformDir (s : String) : Except String TransformDirection :=
  match s with
  | "larger" => .ok .larger
  | "indeterminate" => .ok .indeterminate
  | "smaller_or_safe" => .ok .smallerOrSafe
  | other => .error s!"非法 transform_direction: '{other}'（可选: larger | indeterminate | smaller_or_safe）"

private def transformDirExpr : TransformDirection → Expr
  | .larger => mkConst ``TransformDirection.larger
  | .indeterminate => mkConst ``TransformDirection.indeterminate
  | .smallerOrSafe => mkConst ``TransformDirection.smallerOrSafe

private def parseOptInterval (j : Json) (field : String) : Except String (Option IntInterval) :=
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok obj => return some (← parseInterval obj)

private def parseOptTransformDir (j : Json) (field : String) : Except String (Option TransformDirection) :=
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => return some (← parseTransformDir s)
  | .ok _ => .error s!"字段 '{field}' 必须是字符串或 null"

private def parseSeverity (s : String) : Except String Severity :=
  match s with
  | "critical" => .ok .critical
  | "high" => .ok .high
  | "medium" => .ok .medium
  | "low" => .ok .low
  | "none" => .ok .none
  | other => .error s!"非法 severity: '{other}'"

private def severityExpr : Severity → Expr
  | .critical => mkConst ``Severity.critical
  | .high => mkConst ``Severity.high
  | .medium => mkConst ``Severity.medium
  | .low => mkConst ``Severity.low
  | .none => mkConst ``Severity.none

private def parseConfidence (s : String) : Except String Confidence :=
  match s with
  | "high" => .ok .high
  | "medium" => .ok .medium
  | "low" => .ok .low
  | other => .error s!"非法 confidence: '{other}'"

private def confidenceExpr : Confidence → Expr
  | .high => mkConst ``Confidence.high
  | .medium => mkConst ``Confidence.medium
  | .low => mkConst ``Confidence.low

private def parseReportPolicy (j : Json) : Except String ReportPolicy :=
  match j.getObjVal? "report_policy" with
  | .error _ | .ok .null => .ok .chOnly
  | .ok (.str "ch_only") => .ok .chOnly
  | .ok (.str "program_table") => .ok .programTable
  | .ok (.str other) => .error s!"非法 report_policy: '{other}'"
  | .ok _ => .error "字段 'report_policy' 必须是字符串"

private def reportPolicyExpr : ReportPolicy → Expr
  | .chOnly => mkConst ``ReportPolicy.chOnly
  | .programTable => mkConst ``ReportPolicy.programTable

private def parseEnvTier (s : String) : Except String EnvironmentTier :=
  match s with
  | "prod" => .ok .prod
  | "preprod_isomorphic" => .ok .preprodIsomorphic
  | "preprod_mocked" => .ok .preprodMocked
  | "local_dev_only" => .ok .localDevOnly
  | other => .error s!"非法 environment: '{other}'"

private def envTierExpr : EnvironmentTier → Expr
  | .prod => mkConst ``EnvironmentTier.prod
  | .preprodIsomorphic => mkConst ``EnvironmentTier.preprodIsomorphic
  | .preprodMocked => mkConst ``EnvironmentTier.preprodMocked
  | .localDevOnly => mkConst ``EnvironmentTier.localDevOnly

/-! ### 1. 跨域证成门禁 G1–G5 -/

private def parseClaimEvidence (j : Json) : Except String ClaimEvidence := do
  let g1j ← reqObj j "g1"
  let g2j ← reqObj j "g2"
  let g3j ← reqObj j "g3"
  let g4j ← reqObj j "g4"
  let g5j ← reqObj j "g5"
  return {
    g1 := {
      attackerInThreatModel := ← reqBool g1j "attacker_in_threat_model"
      noExtraHighPrivilege := ← reqBool g1j "no_extra_high_privilege"
      noNonDefaultSwitch := ← reqBool g1j "no_non_default_switch"
      noUnprovenSecondBug := ← reqBool g1j "no_unproven_second_bug"
      presentInShippingChannel := ← reqBool g1j "present_in_shipping_channel"
    }
    g2 := {
      attackerControlledInput := ← reqBool g2j "attacker_controlled_input"
      everyHopReachable := ← reqBool g2j "every_hop_reachable"
      arithmeticTrigger := ← parseOptInterval g2j "arithmetic_trigger"
      arithmeticImplBound := ← parseOptInterval g2j "arithmetic_impl_bound"
      transformDirection := ← parseOptTransformDir g2j "transform_direction"
    }
    g3 := {
      calleeCheckRuledOut := ← reqBool g3j "callee_check_ruled_out"
      platformMechanismRuledOut := ← reqBool g3j "platform_mechanism_ruled_out"
      callerWhitelistRuledOut := ← reqBool g3j "caller_whitelist_ruled_out"
      victimSecondaryCheckRuledOut := ← reqBool g3j "victim_secondary_check_ruled_out"
      upstreamFixRuledOut := ← reqBool g3j "upstream_fix_ruled_out"
    }
    g4 := {
      concreteVictim := ← reqBool g4j "concrete_victim"
      defaultConfigHit := ← reqBool g4j "default_config_hit"
      realObservedOutcome := ← reqBool g4j "real_observed_outcome"
      weakSignalOnly := ← optBoolDef g4j "weak_signal_only" false
      selfHarmOnly := ← optBoolDef g4j "self_harm_only" false
    }
    g5 := {
      revisionPinned := ← reqBool g5j "revision_pinned"
      sourceBindingVerified := ← reqBool g5j "source_binding_verified"
      targetBranchVerified := ← reqBool g5j "target_branch_verified"
    }
    confirmedReadOnly := ← optBoolDef j "confirmed_read_only" false
    confirmedPublicContent := ← optBoolDef j "confirmed_public_content" false
    confirmedNoSecurityImpact := ← optBoolDef j "confirmed_no_security_impact" false
  }

private def claimEvidenceExpr (e : ClaimEvidence) : Expr :=
  let g1e := mkAppN (mkConst ``G1Evidence.mk) #[
    boolExpr e.g1.attackerInThreatModel,
    boolExpr e.g1.noExtraHighPrivilege,
    boolExpr e.g1.noNonDefaultSwitch,
    boolExpr e.g1.noUnprovenSecondBug,
    boolExpr e.g1.presentInShippingChannel
  ]
  let g2e := mkAppN (mkConst ``G2Evidence.mk) #[
    boolExpr e.g2.attackerControlledInput,
    boolExpr e.g2.everyHopReachable,
    optExpr (mkConst ``IntInterval) intervalExpr e.g2.arithmeticTrigger,
    optExpr (mkConst ``IntInterval) intervalExpr e.g2.arithmeticImplBound,
    optExpr (mkConst ``TransformDirection) transformDirExpr e.g2.transformDirection
  ]
  let g3e := mkAppN (mkConst ``G3Evidence.mk) #[
    boolExpr e.g3.calleeCheckRuledOut,
    boolExpr e.g3.platformMechanismRuledOut,
    boolExpr e.g3.callerWhitelistRuledOut,
    boolExpr e.g3.victimSecondaryCheckRuledOut,
    boolExpr e.g3.upstreamFixRuledOut
  ]
  let g4e := mkAppN (mkConst ``G4Evidence.mk) #[
    boolExpr e.g4.concreteVictim,
    boolExpr e.g4.defaultConfigHit,
    boolExpr e.g4.realObservedOutcome,
    boolExpr e.g4.weakSignalOnly,
    boolExpr e.g4.selfHarmOnly
  ]
  let g5e := mkAppN (mkConst ``G5Evidence.mk) #[
    boolExpr e.g5.revisionPinned,
    boolExpr e.g5.sourceBindingVerified,
    boolExpr e.g5.targetBranchVerified
  ]
  mkAppN (mkConst ``ClaimEvidence.mk) #[
    g1e, g2e, g3e, g4e, g5e,
    boolExpr e.confirmedReadOnly,
    boolExpr e.confirmedPublicContent,
    boolExpr e.confirmedNoSecurityImpact
  ]

private def claimStateStr : ClaimState → String
  | .established => "established"
  | .informationalFact => "informational_fact"
  | .insufficientEvidence => "insufficient_evidence"

/-! ### 2. 五大专项域门禁与统一 Finding 审核 -/

private def parseWebGate (j : Json) : Except String WebGateEvidence := do
  let scope ← match ← reqStr j "scope" with
    | "in_scope" => pure WebScope.inScope
    | "in_scope_with_conditions" => pure WebScope.inScopeWithConditions
    | "out_of_scope" => pure WebScope.outOfScope
    | "unlisted" => pure WebScope.unlisted
    | other => throw s!"非法 web scope: '{other}'"
  return {
    validThreatRole := ← reqBool j "valid_threat_role"
    impactExceedsExistingCapability := ← reqBool j "impact_exceeds_existing_capability"
    notSelfHarm := ← optBoolDef j "not_self_harm" true
    notThirdPartyOwned := ← optBoolDef j "not_third_party_owned" true
    scope := scope
    unlistedJustified := ← optBoolDef j "unlisted_justified" false
    env := ← parseEnvTier (← reqStr j "environment")
    hasObservableSecurityImpact := ← reqBool j "has_observable_security_impact"
    notExcludedCategory := ← optBoolDef j "not_excluded_category" true
  }

private def webScopeExpr : WebScope → Expr
  | .inScope => mkConst ``WebScope.inScope
  | .inScopeWithConditions => mkConst ``WebScope.inScopeWithConditions
  | .outOfScope => mkConst ``WebScope.outOfScope
  | .unlisted => mkConst ``WebScope.unlisted

private def webGateExpr (e : WebGateEvidence) : Expr :=
  mkAppN (mkConst ``WebGateEvidence.mk) #[
    boolExpr e.validThreatRole,
    boolExpr e.impactExceedsExistingCapability,
    boolExpr e.notSelfHarm,
    boolExpr e.notThirdPartyOwned,
    webScopeExpr e.scope,
    boolExpr e.unlistedJustified,
    envTierExpr e.env,
    boolExpr e.hasObservableSecurityImpact,
    boolExpr e.notExcludedCategory
  ]

private def parseOhGate (j : Json) : Except String OhGateEvidence := do
  let repoKind ← match ← reqStr j "repo_kind" with
    | "first_party_listed" => pure OhRepoKind.firstPartyListed
    | "third_party" => pure OhRepoKind.thirdParty
    | "vendor_or_board" => pure OhRepoKind.vendorOrBoard
    | "test_or_build" => pure OhRepoKind.testOrBuild
    | "not_in_list" => pure OhRepoKind.notInList
    | other => throw s!"非法 repo_kind: '{other}'"
  return {
    repoKind := repoKind
    thirdPartyDefaultE2E := ← optBoolDef j "third_party_default_e2e" false
    activePublicRelease := ← reqBool j "active_public_release"
    remoteOrThirdPartyHap := ← reqBool j "remote_or_third_party_hap"
    noSystemOrRootPrereq := ← reqBool j "no_system_or_root_prereq"
    noDevModeOrUnlockedBl := ← reqBool j "no_dev_mode_or_unlocked_bl"
    standardSystemDefaultPath := ← reqBool j "standard_system_default_path"
    selinuxSeccompReachable := ← reqBool j "selinux_seccomp_reachable"
    impactExceedsExistingCapability := ← reqBool j "impact_exceeds_existing_capability"
    chainClosedWithRepro := ← reqBool j "chain_closed_with_repro"
  }

private def ohRepoExpr : OhRepoKind → Expr
  | .firstPartyListed => mkConst ``OhRepoKind.firstPartyListed
  | .thirdParty => mkConst ``OhRepoKind.thirdParty
  | .vendorOrBoard => mkConst ``OhRepoKind.vendorOrBoard
  | .testOrBuild => mkConst ``OhRepoKind.testOrBuild
  | .notInList => mkConst ``OhRepoKind.notInList

private def ohGateExpr (e : OhGateEvidence) : Expr :=
  mkAppN (mkConst ``OhGateEvidence.mk) #[
    ohRepoExpr e.repoKind,
    boolExpr e.thirdPartyDefaultE2E,
    boolExpr e.activePublicRelease,
    boolExpr e.remoteOrThirdPartyHap,
    boolExpr e.noSystemOrRootPrereq,
    boolExpr e.noDevModeOrUnlockedBl,
    boolExpr e.standardSystemDefaultPath,
    boolExpr e.selinuxSeccompReachable,
    boolExpr e.impactExceedsExistingCapability,
    boolExpr e.chainClosedWithRepro
  ]

private def parseChromeGate (j : Json) : Except String ChromeGateEvidence := do
  let proc ← match ← reqStr j "target_process" with
    | "browser" => pure ChromeProcess.browser
    | "renderer" => pure ChromeProcess.renderer
    | "gpu" => pure ChromeProcess.gpu
    | "network" => pure ChromeProcess.network
    | "utility" => pure ChromeProcess.utility
    | "kernel" => pure ChromeProcess.kernel
    | "other" => pure ChromeProcess.other
    | other => throw s!"非法 target_process: '{other}'"
  return {
    inChromeScope := ← reqBool j "in_chrome_scope"
    notPureAiJailbreak := ← optBoolDef j "not_pure_ai_jailbreak" true
    targetProcess := proc
    sandboxClassifiedByWeakestPlatform := ← reqBool j "sandbox_classified_by_weakest_platform"
    notMisclassifiedSiteIsolationAsOsEscape := ← optBoolDef j "not_misclassified_site_isolation" true
    shippingChannelReachable := ← reqBool j "shipping_channel_reachable"
    noUnsafeOrSingleProcessFlag := ← reqBool j "no_unsafe_or_single_process_flag"
    notMiraclePtrProtected := ← reqBool j "not_miracle_ptr_protected"
    notCrashOnly := ← reqBool j "not_crash_only"
    impactExceedsExistingCapability := ← reqBool j "impact_exceeds_existing_capability"
    reproMeetsOfficialHarness := ← reqBool j "repro_meets_official_harness"
  }

private def chromeProcExpr : ChromeProcess → Expr
  | .browser => mkConst ``ChromeProcess.browser
  | .renderer => mkConst ``ChromeProcess.renderer
  | .gpu => mkConst ``ChromeProcess.gpu
  | .network => mkConst ``ChromeProcess.network
  | .utility => mkConst ``ChromeProcess.utility
  | .kernel => mkConst ``ChromeProcess.kernel
  | .other => mkConst ``ChromeProcess.other

private def chromeGateExpr (e : ChromeGateEvidence) : Expr :=
  mkAppN (mkConst ``ChromeGateEvidence.mk) #[
    boolExpr e.inChromeScope,
    boolExpr e.notPureAiJailbreak,
    chromeProcExpr e.targetProcess,
    boolExpr e.sandboxClassifiedByWeakestPlatform,
    boolExpr e.notMisclassifiedSiteIsolationAsOsEscape,
    boolExpr e.shippingChannelReachable,
    boolExpr e.noUnsafeOrSingleProcessFlag,
    boolExpr e.notMiraclePtrProtected,
    boolExpr e.notCrashOnly,
    boolExpr e.impactExceedsExistingCapability,
    boolExpr e.reproMeetsOfficialHarness
  ]

private def parseDbGate (j : Json) : Except String DbGateEvidence := do
  let vrt ← match ← reqStr j "vrt" with
    | "p1" | "P1" => pure VrtPriority.p1
    | "p2" | "P2" => pure VrtPriority.p2
    | "p3" | "P3" => pure VrtPriority.p3
    | "p4" | "P4" => pure VrtPriority.p4
    | "p5" | "P5" => pure VrtPriority.p5
    | other => throw s!"非法 vrt: '{other}'"
  return {
    inDbScope := ← reqBool j "in_db_scope"
    serverComponentOrCrossTenantCloud := ← reqBool j "server_component_or_cross_tenant_cloud"
    notSelfHarm := ← optBoolDef j "not_self_harm" true
    latestReleaseUnpatched := ← reqBool j "latest_release_unpatched"
    ciReleaseBuildNotDebug := ← reqBool j "ci_release_build_not_debug"
    noExperimentalFlags := ← reqBool j "no_experimental_flags"
    notCrashOnly := ← reqBool j "not_crash_only"
    impactExceedsExistingCapability := ← reqBool j "impact_exceeds_existing_capability"
    vrt := vrt
    minimalReproReady := ← reqBool j "minimal_repro_ready"
  }

private def vrtExpr : VrtPriority → Expr
  | .p1 => mkConst ``VrtPriority.p1
  | .p2 => mkConst ``VrtPriority.p2
  | .p3 => mkConst ``VrtPriority.p3
  | .p4 => mkConst ``VrtPriority.p4
  | .p5 => mkConst ``VrtPriority.p5

private def dbGateExpr (e : DbGateEvidence) : Expr :=
  mkAppN (mkConst ``DbGateEvidence.mk) #[
    boolExpr e.inDbScope,
    boolExpr e.serverComponentOrCrossTenantCloud,
    boolExpr e.notSelfHarm,
    boolExpr e.latestReleaseUnpatched,
    boolExpr e.ciReleaseBuildNotDebug,
    boolExpr e.noExperimentalFlags,
    boolExpr e.notCrashOnly,
    boolExpr e.impactExceedsExistingCapability,
    vrtExpr e.vrt,
    boolExpr e.minimalReproReady
  ]

private def parseMobileGate (j : Json) : Except String MobileGateEvidence := do
  return {
    inMobileAppScope := ← reqBool j "in_mobile_app_scope"
    notSelfHarm := ← optBoolDef j "not_self_harm" true
    latestOfficialReleaseBuild := ← reqBool j "latest_official_release_build"
    noRootOrJailbreakRequired := ← reqBool j "no_root_or_jailbreak_required"
    noUserDisabledProtection := ← reqBool j "no_user_disabled_protection"
    notLocalCrashOrDosOnly := ← reqBool j "not_local_crash_or_dos_only"
    notExportedSurfaceOnly := ← reqBool j "not_exported_surface_only"
    impactExceedsExistingCapability := ← reqBool j "impact_exceeds_existing_capability"
    minimalReproReady := ← reqBool j "minimal_repro_ready"
  }

private def mobileGateExpr (e : MobileGateEvidence) : Expr :=
  mkAppN (mkConst ``MobileGateEvidence.mk) #[
    boolExpr e.inMobileAppScope,
    boolExpr e.notSelfHarm,
    boolExpr e.latestOfficialReleaseBuild,
    boolExpr e.noRootOrJailbreakRequired,
    boolExpr e.noUserDisabledProtection,
    boolExpr e.notLocalCrashOrDosOnly,
    boolExpr e.notExportedSurfaceOnly,
    boolExpr e.impactExceedsExistingCapability,
    boolExpr e.minimalReproReady
  ]

private def reqOptNat (j : Json) (field : String) : Except String (Option Nat) :=
  match j.getObjVal? field with
  | .error _ | .ok .null => .ok none
  | .ok (.num _) =>
    match j.getObjValAs? Nat field with
    | .ok v => .ok (some v)
    | .error _ => .error s!"字段 '{field}' 必须是非负整数"
  | .ok _ => .error s!"字段 '{field}' 必须是非负整数或 null"

private def reqNatList (j : Json) (field : String) : Except String (List Nat) :=
  match j.getObjVal? field with
  | .ok (.arr arr) =>
    arr.toList.mapM fun item =>
      match item.getNat? with
      | .ok n => .ok n
      | .error _ => .error s!"字段 '{field}' 的元素必须是非负整数"
  | _ => .error s!"缺少或非法的自然数数组字段 '{field}'"

private def reqSha256Str (j : Json) (field : String) : Except String String := do
  let s ← reqStr j field
  if !isSha256Hex s then
    throw s!"字段 '{field}' 必须是 64 位十六进制 SHA-256"
  return s.toLower

/-- 解析 `platform_verifier` 确定性复现预言机证据。
    防作弊设计：拒绝调用方自报 `attack_artifact_anchored`、`control_artifact_anchored` 与 `digests_distinct` 布尔字段；
    锚定与摘要差分状态完全从宿主已完成 SHA-256 校验的 `cas_blob` 证据列表实时派生。 -/
private def parsePlatformOracle (sources : List VerifiedSource) (j : Json) :
    Except String PlatformOracleEvidence := do
  if (j.getObjVal? "attack_artifact_anchored").isOk then
    throw "严禁自报布尔字段 'attack_artifact_anchored'（由宿主 cas_blob 校验结果派生）"
  if (j.getObjVal? "control_artifact_anchored").isOk then
    throw "严禁自报布尔字段 'control_artifact_anchored'（由宿主 cas_blob 校验结果派生）"
  let attackSha ← reqSha256Str j "attack_sha256"
  let controlSha ← reqSha256Str j "control_sha256"
  let attackAnchored := sources.any fun s => s.kind == "cas_blob" && s.sha256.toLower == attackSha
  let controlAnchored := sources.any fun s => s.kind == "cas_blob" && s.sha256.toLower == controlSha
  let oracleObj ← reqObj j "oracle"
  let kind ← reqStr oracleObj "kind"
  let oracle ← match kind with
    | "exit_code_crash" =>
      pure (OraclePayload.exitCodeCrash {
        expectedExitCodes := ← reqNatList oracleObj "expected_exit_codes"
        controlExpectedExitCode := ← reqNat oracleObj "control_expected_exit_code"
        attackExitCode := ← reqNat oracleObj "attack_exit_code"
        controlExitCode := ← reqNat oracleObj "control_exit_code"
        requiresCrashSignature := ← optBoolDef oracleObj "requires_crash_signature" false
        crashSignatureNonTautological := ← optBoolDef oracleObj "crash_signature_non_tautological" false
        attackMatchedSignature := ← optBoolDef oracleObj "attack_matched_signature" false
        controlMatchedSignature := ← optBoolDef oracleObj "control_matched_signature" false
      })
    | "differential_response" =>
      if (oracleObj.getObjVal? "digests_distinct").isOk then
        throw "严禁自报布尔字段 'digests_distinct'（由 attack_sha256 与 control_sha256 比对派生）"
      pure (OraclePayload.differentialResponse {
        expectedAttackStatus := ← reqOptNat oracleObj "expected_attack_status"
        expectedControlStatus := ← reqOptNat oracleObj "expected_control_status"
        attackStatus := ← reqOptNat oracleObj "attack_status"
        controlStatus := ← reqOptNat oracleObj "control_status"
        markerNonTautological := ← reqBool oracleObj "marker_non_tautological"
        attackContainsMarker := ← reqBool oracleObj "attack_contains_marker"
        controlContainsMarker := ← reqBool oracleObj "control_contains_marker"
        requireDistinctDigest := ← optBoolDef oracleObj "require_distinct_digest" true
        digestsDistinct := attackSha != controlSha
      })
    | "oast_receipt" =>
      pure (OraclePayload.oastReceipt {
        tokenLength := ← reqNat oracleObj "token_length"
        minReceipts := ← reqNat oracleObj "min_receipts"
        attackReceipts := ← reqNat oracleObj "attack_receipts"
        requireZeroControl := ← optBoolDef oracleObj "require_zero_control" true
        controlReceipts := ← reqNat oracleObj "control_receipts"
      })
    | "log_pattern" =>
      pure (OraclePayload.logPattern {
        patternNonTautological := ← reqBool oracleObj "pattern_non_tautological"
        attackMatched := ← reqBool oracleObj "attack_matched"
        mustNotMatchControl := ← optBoolDef oracleObj "must_not_match_control" true
        controlMatched := ← reqBool oracleObj "control_matched"
      })
    | other =>
      throw s!"非法 oracle.kind: '{other}'（可选: exit_code_crash | differential_response | oast_receipt | log_pattern）"
  return {
    authorizationVerified := ← reqBool j "authorization_verified"
    replayPolicyAllowed := ← reqBool j "replay_policy_allowed"
    controlBaselinePresent := ← reqBool j "control_baseline_present"
    controlCommandDistinct := ← reqBool j "control_command_distinct"
    attackArtifactAnchored := attackAnchored
    controlArtifactAnchored := controlAnchored
    oracle := oracle
  }

private def oraclePayloadExpr : OraclePayload → Expr
  | .exitCodeCrash o =>
    mkApp (mkConst ``OraclePayload.exitCodeCrash) <|
      mkAppN (mkConst ``ExitCodeCrashObservation.mk) #[
        listExpr (mkConst ``Nat) natExpr o.expectedExitCodes,
        natExpr o.controlExpectedExitCode,
        natExpr o.attackExitCode,
        natExpr o.controlExitCode,
        boolExpr o.requiresCrashSignature,
        boolExpr o.crashSignatureNonTautological,
        boolExpr o.attackMatchedSignature,
        boolExpr o.controlMatchedSignature
      ]
  | .differentialResponse o =>
    mkApp (mkConst ``OraclePayload.differentialResponse) <|
      mkAppN (mkConst ``DifferentialResponseObservation.mk) #[
        optExpr (mkConst ``Nat) natExpr o.expectedAttackStatus,
        optExpr (mkConst ``Nat) natExpr o.expectedControlStatus,
        optExpr (mkConst ``Nat) natExpr o.attackStatus,
        optExpr (mkConst ``Nat) natExpr o.controlStatus,
        boolExpr o.markerNonTautological,
        boolExpr o.attackContainsMarker,
        boolExpr o.controlContainsMarker,
        boolExpr o.requireDistinctDigest,
        boolExpr o.digestsDistinct
      ]
  | .oastReceipt o =>
    mkApp (mkConst ``OraclePayload.oastReceipt) <|
      mkAppN (mkConst ``OastReceiptObservation.mk) #[
        natExpr o.tokenLength,
        natExpr o.minReceipts,
        natExpr o.attackReceipts,
        boolExpr o.requireZeroControl,
        natExpr o.controlReceipts
      ]
  | .logPattern o =>
    mkApp (mkConst ``OraclePayload.logPattern) <|
      mkAppN (mkConst ``LogPatternObservation.mk) #[
        boolExpr o.patternNonTautological,
        boolExpr o.attackMatched,
        boolExpr o.mustNotMatchControl,
        boolExpr o.controlMatched
      ]

private def platformOracleExpr (e : PlatformOracleEvidence) : Expr :=
  mkAppN (mkConst ``PlatformOracleEvidence.mk) #[
    boolExpr e.authorizationVerified,
    boolExpr e.replayPolicyAllowed,
    boolExpr e.controlBaselinePresent,
    boolExpr e.controlCommandDistinct,
    boolExpr e.attackArtifactAnchored,
    boolExpr e.controlArtifactAnchored,
    oraclePayloadExpr e.oracle
  ]

private def parseUnifiedFinding (sources : List VerifiedSource) (j : Json) :
    Except String UnifiedFindingEvidence := do
  let claim ← parseClaimEvidence (← reqObj j "claim")
  let domStr ← reqStr j "domain"
  let domObj ← reqObj j "domain_gate"
  let domainGate ← match domStr with
    | "web" => pure (DomainGatePayload.web (← parseWebGate domObj))
    | "oh" | "openharmony" => pure (DomainGatePayload.openharmony (← parseOhGate domObj))
    | "chrome" | "chromium" => pure (DomainGatePayload.chrome (← parseChromeGate domObj))
    | "db" | "database" => pure (DomainGatePayload.database (← parseDbGate domObj))
    | "mobile" => pure (DomainGatePayload.mobile (← parseMobileGate domObj))
    | other => throw s!"非法 domain: '{other}'（可选: web | openharmony | chrome | database | mobile）"
  let platformOracle ← match j.getObjVal? "platform_oracle" with
    | .error _ | .ok .null => pure none
    | .ok (.obj m) => pure (some (← parsePlatformOracle sources (.obj m)))
    | .ok _ => throw "字段 'platform_oracle' 必须是 JSON 对象或 null"
  return {
    claim := claim
    domainGate := domainGate
    severity := ← parseSeverity (← reqStr j "severity")
    confidence := ← parseConfidence (← reqStr j "confidence")
    policy := ← parseReportPolicy j
    platformOracle := platformOracle
  }

private def domainPayloadExpr : DomainGatePayload → Expr
  | .web e => mkApp (mkConst ``DomainGatePayload.web) (webGateExpr e)
  | .openharmony e => mkApp (mkConst ``DomainGatePayload.openharmony) (ohGateExpr e)
  | .chrome e => mkApp (mkConst ``DomainGatePayload.chrome) (chromeGateExpr e)
  | .database e => mkApp (mkConst ``DomainGatePayload.database) (dbGateExpr e)
  | .mobile e => mkApp (mkConst ``DomainGatePayload.mobile) (mobileGateExpr e)

private def unifiedFindingExpr (e : UnifiedFindingEvidence) : Expr :=
  mkAppN (mkConst ``UnifiedFindingEvidence.mk) #[
    claimEvidenceExpr e.claim,
    domainPayloadExpr e.domainGate,
    severityExpr e.severity,
    confidenceExpr e.confidence,
    reportPolicyExpr e.policy,
    optExpr (mkConst ``PlatformOracleEvidence) platformOracleExpr e.platformOracle
  ]

/-! ### 3. 底层数学、轨迹见证与八类通用机理编码器 -/

private def encodeBuffer (j : Json) : Except String Expr := do
  let opExpr ← match ← reqStr j "op" with
    | "read" => pure (mkConst ``AccessOp.read)
    | "write" => pure (mkConst ``AccessOp.write)
    | other => throw s!"非法 buffer op: '{other}'（可选: read | write）"
  return mkAppN (mkConst ``BufferEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    natExpr (← reqNat j "extent"),
    intExpr (← reqInt j "offset"),
    opExpr
  ]

private def encodeArithmetic (j : Json) : Except String Expr := do
  let trig ← parseInterval (← reqObj j "trigger_range")
  let bound ← parseInterval (← reqObj j "impl_bound")
  let dir ← parseTransformDir (← reqStr j "direction")
  return mkAppN (mkConst ``ArithmeticEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    intervalExpr trig,
    intervalExpr bound,
    transformDirExpr dir,
    boolExpr (← reqBool j "reaches_security_sink")
  ]

private def parseRaceEvent (j : Json) : Except String Expr := do
  let actor ← reqNat j "actor"
  match ← reqStr j "kind" with
  | "enter_exclusive" => return mkApp (mkConst ``RaceEvent.enterExclusive) (natExpr actor)
  | "exit_exclusive" => return mkApp (mkConst ``RaceEvent.exitExclusive) (natExpr actor)
  | "modify" => return mkApp (mkConst ``RaceEvent.modify) (natExpr actor)
  | other => throw s!"非法 race event kind: '{other}'"

private def encodeRace (j : Json) : Except String Expr := do
  let rawEvents ← match j.getObjVal? "events" with
    | .ok (.arr arr) => pure arr.toList
    | _ => throw "缺少数组字段 'events'"
  let mut evExprs : List Expr := []
  for item in rawEvents do
    evExprs := evExprs ++ [← parseRaceEvent item]
  return mkAppN (mkConst ``RaceEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "shared_resource"),
    boolExpr (← reqBool j "requires_exclusive_window"),
    listExpr (mkConst ``RaceEvent) id evExprs
  ]

private def parseMemEvent (j : Json) : Except String Expr :=
  match j with
  | .str "alloc" => .ok (mkConst ``MemEvent.alloc)
  | .str "use" => .ok (mkConst ``MemEvent.useObj)
  | .str "free" => .ok (mkConst ``MemEvent.freeObj)
  | .str other => .error s!"非法 memory event: '{other}'（可选: alloc | use | free）"
  | _ => .error "events 项必须是字符串（alloc | use | free）"

private def encodeMemLifecycle (j : Json) : Except String Expr := do
  let rawEvents ← match j.getObjVal? "events" with
    | .ok (.arr arr) => pure arr.toList
    | _ => throw "缺少数组字段 'events'"
  let mut evExprs : List Expr := []
  for item in rawEvents do
    evExprs := evExprs ++ [← parseMemEvent item]
  return mkAppN (mkConst ``MemLifecycleEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    listExpr (mkConst ``MemEvent) id evExprs
  ]

private def encodeInjection (j : Json) : Except String Expr := do
  let kindExpr ← match ← reqStr j "kind" with
    | "sql" => pure (mkConst ``InjectionKind.sql)
    | "os_command" | "command" => pure (mkConst ``InjectionKind.osCommand)
    | "nosql" => pure (mkConst ``InjectionKind.nosql)
    | "ldap" => pure (mkConst ``InjectionKind.ldap)
    | other => throw s!"非法 injection kind: '{other}'"
  return mkAppN (mkConst ``InjectionEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    kindExpr,
    boolExpr (← reqBool j "attacker_controlled"),
    boolExpr (← reqBool j "reaches_interpreter_sink"),
    boolExpr (← reqBool j "breaks_intended_structure"),
    boolExpr (← reqBool j "neutralization_missing_or_bypassed")
  ]

private def encodeRce (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``RceEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "attacker_controlled"),
    boolExpr (← reqBool j "reaches_exec_sink"),
    boolExpr (← optBoolDef j "via_relay" false),
    boolExpr (← optBoolDef j "relay_corroborated" false),
    boolExpr (← reqBool j "executes_attacker_payload")
  ]

private def encodeSsrf (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``SsrfEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "attacker_controls_target"),
    boolExpr (← reqBool j "server_issues_outbound_request"),
    boolExpr (← reqBool j "crosses_internal_or_metadata_boundary"),
    boolExpr (← reqBool j "has_observable_impact_or_sensitive_read")
  ]

private def encodeAuthz (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``AuthzEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "authorization_required"),
    boolExpr (← reqBool j "intended_authorized"),
    optExpr (mkConst ``Bool) boolExpr (← reqOptBool j "check_performed"),
    boolExpr (← optBoolDef j "exceeds_assigned_role" true),
    boolExpr (← reqBool j "effective_action_occurred")
  ]

private def encodeDeserialization (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``DeserializationEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "untrusted_input"),
    boolExpr (← reqBool j "reaches_deserializer"),
    boolExpr (← reqBool j "gadget_chain_reachable"),
    boolExpr (← reqBool j "no_effective_type_allowlist")
  ]

private def encodeFileAccess (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``FileAccessEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "attacker_controls_path_or_file"),
    boolExpr (← reqBool j "escapes_intended_root_or_writes_exec"),
    boolExpr (← reqBool j "normalization_check_missing_or_bypassed"),
    boolExpr (← reqBool j "reads_sensitive_or_executes")
  ]

private def encodeXxe (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``XxeEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "attacker_controls_xml"),
    boolExpr (← reqBool j "external_entities_enabled"),
    boolExpr (← reqBool j "reads_file_or_triggers_ssrf")
  ]

private def encodeSecrets (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``SecretsEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "credential_exposed"),
    boolExpr (← reqBool j "credential_valid_and_abusable"),
    boolExpr (← reqBool j "holds_without_missing_authz")
  ]

/-! ### 4. 六类 Web 扩展机理与严重度矩阵编码器 -/

private def encodeClientSide (j : Json) : Except String Expr := do
  let kindExpr ← match ← reqStr j "kind" with
    | "xss" | "uxss" | "xss_or_uxss" => pure (mkConst ``ClientSideKind.xssOrUxss)
    | "message_channel" | "postmessage" => pure (mkConst ``ClientSideKind.messageChannel)
    | "cors" => pure (mkConst ``ClientSideKind.cors)
    | "open_redirect" => pure (mkConst ``ClientSideKind.openRedirect)
    | "clickjacking" => pure (mkConst ``ClientSideKind.clickjacking)
    | other => throw s!"非法 client-side kind: '{other}'"
  return mkAppN (mkConst ``ClientSideEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    kindExpr,
    boolExpr (← reqBool j "attacker_controlled_context"),
    boolExpr (← reqBool j "reaches_other_user_session"),
    boolExpr (← reqBool j "steals_cred_or_cross_origin_exec_or_sensitive_action"),
    boolExpr (← optBoolDef j "credential_left_origin" false),
    boolExpr (← optBoolDef j "chains_to_script_exec" false),
    boolExpr (← optBoolDef j "drove_sensitive_action" false)
  ]

private def encodeLogicFlaw (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``LogicFlawEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "server_rule_bypassed"),
    boolExpr (← reqBool j "independent_of_missing_authz"),
    boolExpr (← reqBool j "grants_unauthorized_value_or_state"),
    boolExpr (← reqBool j "reproducible_outcome")
  ]

private def parseQuotaEvent (j : Json) : Except String Expr := do
  match ← reqStr j "kind" with
  | "check_quota" => return mkApp (mkConst ``QuotaEvent.checkQuota) (natExpr (← reqNat j "amount"))
  | "consume" => return mkApp (mkConst ``QuotaEvent.consume) (natExpr (← reqNat j "amount"))
  | "redeem_once" => return mkApp (mkConst ``QuotaEvent.redeemOnce) (natExpr (← reqNat j "token_id"))
  | other => throw s!"非法 quota event kind: '{other}'"

private def encodeLogicReplay (j : Json) : Except String Expr := do
  let rawEvents ← match j.getObjVal? "events" with
    | .ok (.arr arr) => pure arr.toList
    | _ => throw "缺少数组字段 'events'"
  let mut evExprs : List Expr := []
  for item in rawEvents do
    evExprs := evExprs ++ [← parseQuotaEvent item]
  return mkAppN (mkConst ``LogicReplayEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    natExpr (← reqNat j "initial_quota"),
    listExpr (mkConst ``QuotaEvent) id evExprs
  ]

private def encodeAiAgent (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``AiAgentEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "controls_context_or_tool_channel"),
    boolExpr (← reqBool j "boundary_check_missing"),
    boolExpr (← reqBool j "gains_unauthorized_data_cred_or_action"),
    boolExpr (← optBoolDef j "text_echo_only" false),
    boolExpr (← optBoolDef j "self_session_jailbreak_only" false),
    boolExpr (← optBoolDef j "reaches_server_exec_sink" false)
  ]

private def diagnoseAiAgent (j : Json) : List String :=
  match j.getObjValAs? Bool "reaches_server_exec_sink" with
  | .ok true => ["AiAgent.A7_reaches_server_exec_sink_must_route_to_rce"]
  | _ => []

private def encodeComponent (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``ComponentEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "reachable_in_deployment"),
    boolExpr (← reqBool j "realistic_preconditions"),
    boolExpr (← reqBool j "target_unpatched"),
    boolExpr (← reqBool j "not_sbom_or_version_only"),
    boolExpr (← optBoolDef j "is_supply_chain_pkg" false),
    boolExpr (← optBoolDef j "supply_chain_code_executed" false)
  ]

private def encodeCloudNative (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``CloudNativeEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "not_designed_public"),
    boolExpr (← reqBool j "not_already_cloud_admin"),
    boolExpr (← reqBool j "isolation_or_policy_broken"),
    boolExpr (← reqBool j "gains_cross_boundary_access_or_exec"),
    boolExpr (← optBoolDef j "not_health_or_version_only" true)
  ]

private def encodeCrypto (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``CryptoEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "trusted_authenticity_or_integrity_check"),
    boolExpr (← reqBool j "check_missing_bypassable_or_malleable"),
    boolExpr (← reqBool j "forged_data_accepted_by_system"),
    boolExpr (← reqBool j "realistic_attacker_model"),
    boolExpr (← optBoolDef j "not_weak_algo_theory_only" true)
  ]

private def parseDataScale (s : String) : Except String DataScale :=
  match s with
  | "none" => .ok .none
  | "single" => .ok .single
  | "enumerable" => .ok .enumerable
  | "full_dump" => .ok .fullDump
  | other => .error s!"非法 data_scale: '{other}'"

private def dataScaleExpr : DataScale → Expr
  | .none => mkConst ``DataScale.none
  | .single => mkConst ``DataScale.single
  | .enumerable => mkConst ``DataScale.enumerable
  | .fullDump => mkConst ``DataScale.fullDump

private def parseDataSens (s : String) : Except String DataSensitivity :=
  match s with
  | "low" => .ok .low
  | "medium" => .ok .medium
  | "high" => .ok .high
  | other => .error s!"非法 data_sensitivity: '{other}'"

private def dataSensExpr : DataSensitivity → Expr
  | .low => mkConst ``DataSensitivity.low
  | .medium => mkConst ``DataSensitivity.medium
  | .high => mkConst ``DataSensitivity.high

private def parseOptSeverity (j : Json) (field : String) : Except String (Option Severity) :=
  match j.getObjVal? field with
  | .error _ | .ok .null => .ok none
  | .ok (.str s) => return some (← parseSeverity s)
  | .ok _ => .error s!"字段 '{field}' 必须是严重度字符串或 null"

private def parseSeverityClaim (j : Json) : Except String SeverityClaimEvidence := do
  return {
    claimedSeverity := ← parseSeverity (← reqStr j "claimed_severity")
    designedPublic := ← optBoolDef j "designed_public" false
    unauthorizedAccessEstablished := ← reqBool j "unauthorized_access_established"
    scale := ← parseDataScale (← reqStr j "data_scale")
    sensitivity := ← parseDataSens (← reqStr j "data_sensitivity")
    lowFullDumpExtraImpact := ← optBoolDef j "low_full_dump_extra_impact" false
    env := ← parseEnvTier (← reqStr j "environment")
    chainTerminalSeverity := ← parseOptSeverity j "chain_terminal_severity"
    chainTerminalProven := ← optBoolDef j "chain_terminal_proven" false
    isRegressionBypass := ← optBoolDef j "is_regression_bypass" false
    regressionReRatedByActualImpact := ← optBoolDef j "regression_rerated_by_actual_impact" true
    isExactDuplicate := ← optBoolDef j "is_exact_duplicate" false
  }

private def severityClaimExpr (e : SeverityClaimEvidence) : Expr :=
  mkAppN (mkConst ``SeverityClaimEvidence.mk) #[
    severityExpr e.claimedSeverity,
    boolExpr e.designedPublic,
    boolExpr e.unauthorizedAccessEstablished,
    dataScaleExpr e.scale,
    dataSensExpr e.sensitivity,
    boolExpr e.lowFullDumpExtraImpact,
    envTierExpr e.env,
    optExpr (mkConst ``Severity) severityExpr e.chainTerminalSeverity,
    boolExpr e.chainTerminalProven,
    boolExpr e.isRegressionBypass,
    boolExpr e.regressionReRatedByActualImpact,
    boolExpr e.isExactDuplicate
  ]

/-! ### 5. 六项高频 CWE（287/306/352/23/36/77/78）编码器 -/

private def encodeAuth (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``AuthEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← optBoolDef j "critical_function" true),
    boolExpr (← reqBool j "auth_required"),
    boolExpr (← reqBool j "auth_checked"),
    boolExpr (← optBoolDef j "auth_bypassed_or_forged" false),
    boolExpr (← reqBool j "grants_protected_access")
  ]

private def encodeCsrf (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``CsrfEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "state_changing_action"),
    boolExpr (← reqBool j "ambient_credential_used"),
    boolExpr (← reqBool j "anti_csrf_missing_or_bypassed"),
    boolExpr (← reqBool j "causes_funds_privilege_or_takeover_impact")
  ]

private def encodePathTraversal (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``PathTraversalEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "attacker_controls_path"),
    boolExpr (← optBoolDef j "uses_relative_dot_dot" false),
    boolExpr (← optBoolDef j "uses_absolute_path" false),
    boolExpr (← reqBool j "escapes_intended_root"),
    boolExpr (← reqBool j "normalization_missing_or_bypassed"),
    boolExpr (← reqBool j "reaches_file_op")
  ]

private def encodeCommandInjection (j : Json) : Except String Expr := do
  return mkAppN (mkConst ``CommandInjectionEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "attacker_controlled"),
    boolExpr (← optBoolDef j "is_os_shell_command" true),
    boolExpr (← reqBool j "reaches_command_sink"),
    boolExpr (← reqBool j "breaks_command_structure"),
    boolExpr (← reqBool j "neutralization_missing_or_bypassed")
  ]

/-! ### 完整规则注册表 -/

def registry : List RuleSpec := [
  { id := "finding.gate"
    aliases := ["finding", "deeps.finding"]
    mode := .decidable
    checkFn := ``checkFormalFinding
    soundThm := ``checkFormalFinding_sound
    encode := fun sources j => do return unifiedFindingExpr (← parseUnifiedFinding sources j)
    diagnose := fun sources j =>
      match parseUnifiedFinding sources j with
      | .ok u => diagnoseUnifiedFailures u
      | .error _ => []
    classifyState := some fun j =>
      match parseUnifiedFinding [] j with
      | .ok u => claimStateStr (classifyClaim u.claim)
      | .error _ => "unknown" },

  { id := "platform.oracle"
    aliases := ["platform.verifier", "deterministic.poc"]
    mode := .decidable
    checkFn := ``checkPlatformOracle
    soundThm := ``checkPlatformOracle_sound
    encode := fun sources j => do return platformOracleExpr (← parsePlatformOracle sources j)
    diagnose := fun sources j =>
      match parsePlatformOracle sources j with
      | .ok po => diagnosePlatformOracleFailures po
      | .error _ => [] },

  { id := "claim.gates"
    aliases := ["G1-G5", "claim"]
    mode := .decidable
    checkFn := ``checkClaimEstablished
    soundThm := ``checkClaimEstablished_sound
    encode := fun _ j => do return claimEvidenceExpr (← parseClaimEvidence j)
    diagnose := fun _ j =>
      match parseClaimEvidence j with
      | .ok c => diagnoseClaimFailures c
      | .error _ => []
    classifyState := some fun j =>
      match parseClaimEvidence j with
      | .ok c => claimStateStr (classifyClaim c)
      | .error _ => "unknown" },

  { id := "CWE-125"
    aliases := ["oob-read"]
    mode := .decidable
    checkFn := ``checkOOBRead
    soundThm := ``checkOOBRead_sound
    encode := fun _ => encodeBuffer
    lifts := [{ parentId := "CWE-119", liftThm := ``lift_125_to_119 }] },

  { id := "CWE-787"
    aliases := ["oob-write"]
    mode := .decidable
    checkFn := ``checkOOBWrite
    soundThm := ``checkOOBWrite_sound
    encode := fun _ => encodeBuffer
    lifts := [{ parentId := "CWE-119", liftThm := ``lift_787_to_119 }] },

  { id := "CWE-119"
    aliases := ["buffer-bounds"]
    mode := .decidable
    checkFn := ``checkImproperBufferBounds
    soundThm := ``checkImproperBufferBounds_sound
    encode := fun _ => encodeBuffer },

  { id := "CWE-190"
    aliases := ["CWE-191", "CWE-681", "arithmetic"]
    mode := .decidable
    checkFn := ``checkArithmeticFlaw
    soundThm := ``checkArithmeticFlaw_sound
    encode := fun _ => encodeArithmetic
    lifts := [{ parentId := "CWE-682", liftThm := ``lift_arith_to_682 }] },

  { id := "CWE-362"
    aliases := ["CWE-367", "race", "toctou"]
    mode := .witness
    checkFn := ``checkRaceWitness
    soundThm := ``checkRaceWitness_sound
    encode := fun _ => encodeRace },

  { id := "CWE-416"
    aliases := ["uaf"]
    mode := .witness
    checkFn := ``checkUafWitness
    soundThm := ``checkUafWitness_sound
    encode := fun _ => encodeMemLifecycle
    lifts := [{ parentId := "CWE-404", liftThm := ``lift_uaf_to_memLifecycle }] },

  { id := "CWE-415"
    aliases := ["double-free"]
    mode := .witness
    checkFn := ``checkDoubleFreeWitness
    soundThm := ``checkDoubleFreeWitness_sound
    encode := fun _ => encodeMemLifecycle
    lifts := [{ parentId := "CWE-404", liftThm := ``lift_df_to_memLifecycle }] },

  { id := "mech.injection"
    aliases := ["injection", "CWE-89"]
    mode := .decidable
    checkFn := ``checkInjection
    soundThm := ``checkInjection_sound
    encode := fun _ => encodeInjection
    lifts := [{ parentId := "CWE-74", liftThm := ``lift_injection_to_74 }] },

  { id := "mech.rce"
    aliases := ["rce", "CWE-94"]
    mode := .decidable
    checkFn := ``checkRce
    soundThm := ``checkRce_sound
    encode := fun _ => encodeRce },

  { id := "mech.ssrf"
    aliases := ["ssrf", "CWE-918"]
    mode := .decidable
    checkFn := ``checkSsrf
    soundThm := ``checkSsrf_sound
    encode := fun _ => encodeSsrf },

  { id := "CWE-862"
    aliases := ["authz.missing"]
    mode := .decidable
    checkFn := ``checkMissingAuthz
    soundThm := ``checkMissingAuthz_sound
    encode := fun _ => encodeAuthz
    lifts := [
      { parentId := "CWE-285", liftThm := ``lift_862_to_285 },
      { parentId := "CWE-284", liftThm := ``lift_285_to_284 }
    ] },

  { id := "CWE-863"
    aliases := ["authz.incorrect"]
    mode := .decidable
    checkFn := ``checkIncorrectAuthz
    soundThm := ``checkIncorrectAuthz_sound
    encode := fun _ => encodeAuthz
    lifts := [
      { parentId := "CWE-285", liftThm := ``lift_863_to_285 },
      { parentId := "CWE-284", liftThm := ``lift_285_to_284 }
    ] },

  { id := "mech.authz"
    aliases := ["authz", "CWE-285"]
    mode := .decidable
    checkFn := ``checkAuthz
    soundThm := ``checkAuthz_sound
    encode := fun _ => encodeAuthz
    lifts := [{ parentId := "CWE-284", liftThm := ``lift_285_to_284 }] },

  { id := "mech.deserialization"
    aliases := ["deserialization", "CWE-502"]
    mode := .decidable
    checkFn := ``checkDeserialization
    soundThm := ``checkDeserialization_sound
    encode := fun _ => encodeDeserialization },

  { id := "mech.file-access"
    aliases := ["file-access", "CWE-22", "CWE-434"]
    mode := .decidable
    checkFn := ``checkFileAccess
    soundThm := ``checkFileAccess_sound
    encode := fun _ => encodeFileAccess },

  { id := "mech.xxe"
    aliases := ["xxe", "CWE-611"]
    mode := .decidable
    checkFn := ``checkXxe
    soundThm := ``checkXxe_sound
    encode := fun _ => encodeXxe },

  { id := "mech.secrets"
    aliases := ["secrets", "CWE-798"]
    mode := .decidable
    checkFn := ``checkSecrets
    soundThm := ``checkSecrets_sound
    encode := fun _ => encodeSecrets },

  { id := "mech.client-side"
    aliases := ["client-side", "CWE-79", "CWE-346", "CWE-942", "CWE-601", "CWE-1021"]
    mode := .decidable
    checkFn := ``checkClientSide
    soundThm := ``checkClientSide_sound
    encode := fun _ => encodeClientSide },

  { id := "mech.logic-flaw"
    aliases := ["logic-flaw", "CWE-840"]
    mode := .decidable
    checkFn := ``checkLogicFlaw
    soundThm := ``checkLogicFlaw_sound
    encode := fun _ => encodeLogicFlaw },

  { id := "mech.logic-replay"
    aliases := ["logic-replay", "quota-escape"]
    mode := .witness
    checkFn := ``checkLogicReplayWitness
    soundThm := ``checkLogicReplayWitness_sound
    encode := fun _ => encodeLogicReplay },

  { id := "mech.ai-agent"
    aliases := ["ai-agent", "CWE-1427"]
    mode := .decidable
    checkFn := ``checkAiAgent
    soundThm := ``checkAiAgent_sound
    encode := fun _ => encodeAiAgent
    diagnose := fun _ => diagnoseAiAgent },

  { id := "mech.component"
    aliases := ["component", "CWE-1395", "CWE-1188"]
    mode := .decidable
    checkFn := ``checkComponent
    soundThm := ``checkComponent_sound
    encode := fun _ => encodeComponent },

  { id := "mech.cloud-native"
    aliases := ["cloud-native", "CWE-653", "CWE-732"]
    mode := .decidable
    checkFn := ``checkCloudNative
    soundThm := ``checkCloudNative_sound
    encode := fun _ => encodeCloudNative },

  { id := "mech.crypto"
    aliases := ["crypto", "CWE-347", "CWE-353", "CWE-345", "CWE-295"]
    mode := .decidable
    checkFn := ``checkCrypto
    soundThm := ``checkCrypto_sound
    encode := fun _ => encodeCrypto },

  { id := "severity.matrix"
    aliases := ["matrix", "adj"]
    mode := .decidable
    checkFn := ``checkSeverityClaim
    soundThm := ``checkSeverityClaim_sound
    encode := fun _ j => do return severityClaimExpr (← parseSeverityClaim j)
    diagnose := fun _ j =>
      match parseSeverityClaim j with
      | .ok sc => diagnoseSeverityFailures sc
      | .error _ => [] },

  { id := "CWE-306"
    aliases := ["auth.missing"]
    mode := .decidable
    checkFn := ``checkMissingCriticalAuth
    soundThm := ``checkMissingCriticalAuth_sound
    encode := fun _ => encodeAuth
    lifts := [{ parentId := "CWE-287", liftThm := ``lift_306_to_287 }] },

  { id := "CWE-287"
    aliases := ["auth.improper"]
    mode := .decidable
    checkFn := ``checkImproperAuth
    soundThm := ``checkImproperAuth_sound
    encode := fun _ => encodeAuth },

  { id := "CWE-352"
    aliases := ["csrf"]
    mode := .decidable
    checkFn := ``checkCsrf
    soundThm := ``checkCsrf_sound
    encode := fun _ => encodeCsrf },

  { id := "CWE-23"
    aliases := ["path-traversal.relative"]
    mode := .decidable
    checkFn := ``checkRelativePathTraversal
    soundThm := ``checkRelativePathTraversal_sound
    encode := fun _ => encodePathTraversal
    lifts := [{ parentId := "CWE-22", liftThm := ``lift_23_to_22 }] },

  { id := "CWE-36"
    aliases := ["path-traversal.absolute"]
    mode := .decidable
    checkFn := ``checkAbsolutePathTraversal
    soundThm := ``checkAbsolutePathTraversal_sound
    encode := fun _ => encodePathTraversal
    lifts := [{ parentId := "CWE-22", liftThm := ``lift_36_to_22 }] },

  { id := "CWE-78"
    aliases := ["os-command-injection"]
    mode := .decidable
    checkFn := ``checkOsCommandInjection
    soundThm := ``checkOsCommandInjection_sound
    encode := fun _ => encodeCommandInjection
    lifts := [
      { parentId := "CWE-77", liftThm := ``lift_78_to_77 },
      { parentId := "CWE-74", liftThm := ``lift_77_to_74 }
    ] },

  { id := "CWE-77"
    aliases := ["command-injection"]
    mode := .decidable
    checkFn := ``checkCommandInjection
    soundThm := ``checkCommandInjection_sound
    encode := fun _ => encodeCommandInjection
    lifts := [{ parentId := "CWE-74", liftThm := ``lift_77_to_74 }] }
]

/-- 按主 ID 或别名查找验证规则。 -/
def findRule (key : String) : Option RuleSpec :=
  registry.find? fun spec => spec.id == key || spec.aliases.contains key

end DeepSonarVulnology.Runner

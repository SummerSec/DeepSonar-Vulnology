/-
  DeepSonar 统一 Finding 门禁合成模块。
  将跨域证成门禁（G1–G5）、五大专项域门禁与全局报告策略合成为单一可判定命题，
  对齐 `claim-gates.md` 顺序：`域资产范围 → G1–G5 → 域门禁 → 报告策略`。
-/
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Gates.ClaimGates
import DeepSonarVulnology.Gates.PlatformOracle
import DeepSonarVulnology.Domains.Policy
import DeepSonarVulnology.Domains.Web
import DeepSonarVulnology.Domains.OpenHarmony
import DeepSonarVulnology.Domains.Chrome
import DeepSonarVulnology.Domains.Database
import DeepSonarVulnology.Domains.Mobile

namespace DeepSonarVulnology.Mechanisms.UnifiedFinding

open DeepSonarVulnology.Core
open DeepSonarVulnology.Gates
open DeepSonarVulnology.Gates.PlatformOracle
open DeepSonarVulnology.Domains
open DeepSonarVulnology.Domains.Web
open DeepSonarVulnology.Domains.OpenHarmony
open DeepSonarVulnology.Domains.Chrome
open DeepSonarVulnology.Domains.Database
open DeepSonarVulnology.Domains.Mobile

/-- 按域携带对应的专项门禁证据。 -/
inductive DomainGatePayload where
  | web (e : WebGateEvidence)
  | openharmony (e : OhGateEvidence)
  | chrome (e : ChromeGateEvidence)
  | database (e : DbGateEvidence)
  | mobile (e : MobileGateEvidence)
  deriving DecidableEq, Repr

def DomainGatePayload.domain : DomainGatePayload → Domain
  | .web _ => .web
  | .openharmony _ => .openharmony
  | .chrome _ => .chrome
  | .database _ => .database
  | .mobile _ => .mobile

def DomainGatePayloadHolds : DomainGatePayload → Prop
  | .web e => WebGateHolds e
  | .openharmony e => OhGateHolds e
  | .chrome e => ChromeGateHolds e
  | .database e => DbGateHolds e
  | .mobile e => MobileGateHolds e

def checkDomainGatePayload : DomainGatePayload → Bool
  | .web e => checkWebGate e
  | .openharmony e => checkOhGate e
  | .chrome e => checkChromeGate e
  | .database e => checkDbGate e
  | .mobile e => checkMobileGate e

theorem checkDomainGatePayload_sound (p : DomainGatePayload) :
    checkDomainGatePayload p = true ↔ DomainGatePayloadHolds p := by
  cases p with
  | web e => exact checkWebGate_sound e
  | openharmony e => exact checkOhGate_sound e
  | chrome e => exact checkChromeGate_sound e
  | database e => exact checkDbGate_sound e
  | mobile e => exact checkMobileGate_sound e

def diagnoseDomainPayloadFailures : DomainGatePayload → List String
  | .web e => diagnoseWebFailures e
  | .openharmony e => diagnoseOhFailures e
  | .chrome e => diagnoseChromeFailures e
  | .database e => diagnoseDbFailures e
  | .mobile e => diagnoseMobileFailures e

/-- 统一 Finding 审核证据包（可选携带 `platform_verifier` 确定性复现预言机证据）。 -/
structure UnifiedFindingEvidence where
  claim : ClaimEvidence
  domainGate : DomainGatePayload
  severity : Severity
  confidence : Confidence
  policy : ReportPolicy
  platformOracle : Option PlatformOracleEvidence := none
  deriving DecidableEq, Repr

/-- 可选平台预言机成立命题：未提供时通过，提供时必须完全满足 `PlatformOracleEstablished`。 -/
def PlatformOracleHoldsOpt : Option PlatformOracleEvidence → Prop
  | none => True
  | some p => PlatformOracleEstablished p

def checkPlatformOracleOpt : Option PlatformOracleEvidence → Bool
  | none => true
  | some p => checkPlatformOracle p

theorem checkPlatformOracleOpt_sound (po : Option PlatformOracleEvidence) :
    checkPlatformOracleOpt po = true ↔ PlatformOracleHoldsOpt po := by
  cases po with
  | none => simp [checkPlatformOracleOpt, PlatformOracleHoldsOpt]
  | some p => exact checkPlatformOracle_sound p

/-- 计算经 Web 环境调整后的生效严重度（其他域保持原始定级）。 -/
def UnifiedFindingEvidence.effectiveSeverity (e : UnifiedFindingEvidence) : Severity :=
  match e.domainGate with
  | .web w => adjustSeverityByEnv e.severity w.env
  | _ => e.severity

def UnifiedFindingEvidence.toPolicyEvidence (e : UnifiedFindingEvidence) : PolicyEvidence :=
  { domain := e.domainGate.domain
    severity := e.effectiveSeverity
    confidence := e.confidence
    policy := e.policy }

/-- 统一正式 Finding 成立命题：G1–G5 成立 ∧ 域门禁成立 ∧ 报告策略准入 ∧ （若提供）平台预言机成立。 -/
def FormalFindingReportable (e : UnifiedFindingEvidence) : Prop :=
  ClaimEstablished e.claim ∧
  DomainGatePayloadHolds e.domainGate ∧
  ReportableByPolicy e.toPolicyEvidence ∧
  PlatformOracleHoldsOpt e.platformOracle

def checkFormalFinding (e : UnifiedFindingEvidence) : Bool :=
  checkClaimEstablished e.claim &&
  checkDomainGatePayload e.domainGate &&
  checkPolicy e.toPolicyEvidence &&
  checkPlatformOracleOpt e.platformOracle

theorem checkFormalFinding_sound (e : UnifiedFindingEvidence) :
    checkFormalFinding e = true ↔ FormalFindingReportable e := by
  simp [checkFormalFinding, FormalFindingReportable,
        checkClaimEstablished_sound, checkDomainGatePayload_sound,
        checkPolicy_sound, checkPlatformOracleOpt_sound, Bool.and_eq_true, and_assoc]

instance : DecidableClaim UnifiedFindingEvidence FormalFindingReportable where
  eval := checkFormalFinding
  complete := checkFormalFinding_sound

/-- 冲突取严定理：跨域证成门禁不通过时，即使域门禁与定级满足，也不得写入正式 Finding。 -/
theorem failed_claim_blocks_finding (e : UnifiedFindingEvidence)
    (hFail : ¬ ClaimEstablished e.claim) : ¬ FormalFindingReportable e := by
  intro h
  exact hFail h.1

/-- 冲突取严定理：携带的平台预言机未通过时，整条 Finding 不得报告。 -/
theorem failed_platformOracle_blocks_finding (e : UnifiedFindingEvidence) (po : PlatformOracleEvidence)
    (hPo : e.platformOracle = some po)
    (hFail : ¬ PlatformOracleEstablished po) : ¬ FormalFindingReportable e := by
  intro h
  have hOpt := h.2.2.2
  rw [hPo] at hOpt
  exact hFail hOpt

/-- 统一诊断失败门禁列表。 -/
def diagnoseUnifiedFailures (e : UnifiedFindingEvidence) : List String :=
  diagnoseClaimFailures e.claim ++
  diagnoseDomainPayloadFailures e.domainGate ++
  diagnosePolicyFailures e.toPolicyEvidence ++
  (match e.platformOracle with
   | none => []
   | some po => diagnosePlatformOracleFailures po)

end DeepSonarVulnology.Mechanisms.UnifiedFinding

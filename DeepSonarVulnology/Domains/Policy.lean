/-
  DeepSonar-Skills 全局定级与报告策略铁律。
  对齐 `shared/severity-policy.md`、`shared/finding-schema.md` 与 `vuln-definitions/references/severity-levels.md`。
-/
import DeepSonarVulnology.Core.Verify

namespace DeepSonarVulnology.Domains

open DeepSonarVulnology.Core

/-- 严重等级五档（`none` 永不写入正式 Finding）。 -/
inductive Severity where
  | critical
  | high
  | medium
  | low
  | none
  deriving DecidableEq, Repr

/-- 置信度三档（`low` 永不写入正式 Finding，含全部专项域）。 -/
inductive Confidence where
  | high
  | medium
  | low
  deriving DecidableEq, Repr

/-- 报告口径开关（Web 域默认 `ch_only`；四大专项域官方四档均可报）。 -/
inductive ReportPolicy where
  | chOnly       -- 仅 critical / high 可写正式 Finding
  | programTable -- 目标项目表允许四档 critical / high / medium / low
  deriving DecidableEq, Repr

/-- DeepSonar-Skills 五大专项域。 -/
inductive Domain where
  | web
  | openharmony
  | chrome
  | database
  | mobile
  deriving DecidableEq, Repr

/-- 环境调整档位（`ADJ-E1` 至 `ADJ-E3`）。 -/
inductive EnvironmentTier where
  | prod
  | preprodIsomorphic -- ADJ-E1：与生产同构
  | preprodMocked     -- ADJ-E2：mock 数据或鉴权不同，降一档
  | localDevOnly      -- ADJ-E3：仅本地开发无公网可达，不报
  deriving DecidableEq, Repr

/-- 按 `ADJ-E2` 降一档；`ADJ-E3` 直接归 `none`。 -/
def adjustSeverityByEnv (sev : Severity) (env : EnvironmentTier) : Severity :=
  match env with
  | .prod | .preprodIsomorphic => sev
  | .preprodMocked =>
    match sev with
    | .critical => .high
    | .high => .medium
    | .medium => .low
    | .low => .none
    | .none => .none
  | .localDevOnly => .none

/-- 报告策略输入。 -/
structure PolicyEvidence where
  domain : Domain
  severity : Severity
  confidence : Confidence
  policy : ReportPolicy
  deriving DecidableEq, Repr

/-- 严重等级在给定域和策略下是否落入可报告档。 -/
def severityAllowed (d : Domain) (p : ReportPolicy) (s : Severity) : Bool :=
  match s with
  | .none => false
  | .critical | .high => true
  | .medium | .low =>
    match d with
    | .web =>
      match p with
      | .chOnly => false
      | .programTable => true
    | .openharmony | .chrome | .database | .mobile => true

/-- 置信度是否合格（禁止 `low`）。 -/
def confidenceAllowed (c : Confidence) : Bool :=
  match c with
  | .high | .medium => true
  | .low => false

/-- 全局报告准入命题。 -/
def ReportableByPolicy (e : PolicyEvidence) : Prop :=
  severityAllowed e.domain e.policy e.severity = true ∧
  confidenceAllowed e.confidence = true

def checkPolicy (e : PolicyEvidence) : Bool :=
  severityAllowed e.domain e.policy e.severity && confidenceAllowed e.confidence

theorem checkPolicy_sound (e : PolicyEvidence) :
    checkPolicy e = true ↔ ReportableByPolicy e := by
  simp [checkPolicy, ReportableByPolicy, Bool.and_eq_true]

instance : DecidableClaim PolicyEvidence ReportableByPolicy where
  eval := checkPolicy
  complete := checkPolicy_sound

/-- 铁律 1：`confidence = low` 在任何域、任何策略下均不得写入正式 Finding。 -/
theorem low_confidence_never_reportable (e : PolicyEvidence)
    (hLow : e.confidence = .low) : ¬ ReportableByPolicy e := by
  intro hRep
  have hc := hRep.2
  rw [hLow] at hc
  simp [confidenceAllowed] at hc

/-- 铁律 2：`severity = none` 在任何域、任何策略下均不得写入正式 Finding。 -/
theorem none_severity_never_reportable (e : PolicyEvidence)
    (hNone : e.severity = .none) : ¬ ReportableByPolicy e := by
  intro hRep
  have hs := hRep.1
  rw [hNone] at hs
  simp [severityAllowed] at hs

/-- 铁律 3：Web 域默认 `ch_only` 策略下，`medium` 与 `low` 永远不得写入正式 Finding。 -/
theorem web_chOnly_rejects_medium_low (e : PolicyEvidence)
    (hDom : e.domain = .web) (hPol : e.policy = .chOnly)
    (hSev : e.severity = .medium ∨ e.severity = .low) : ¬ ReportableByPolicy e := by
  intro hRep
  have hs := hRep.1
  rw [hDom, hPol] at hs
  rcases hSev with hm | hl
  · rw [hm] at hs; simp [severityAllowed] at hs
  · rw [hl] at hs; simp [severityAllowed] at hs

/-- 铁律 4（冲突取严）：域资产、G1–G5、域门禁、机理原语与报告策略任意一项不成立，整体即不可报告。 -/
theorem strictest_conflict_wins {Asset Claim DomGate Mech Pol : Prop}
    (hAll : Asset ∧ Claim ∧ DomGate ∧ Mech ∧ Pol → False) :
    ¬ (Asset ∧ Claim ∧ DomGate ∧ Mech ∧ Pol) :=
  hAll

/-- 诊断报告策略失败项。 -/
def diagnosePolicyFailures (e : PolicyEvidence) : List String := Id.run do
  let mut out : List String := []
  if !confidenceAllowed e.confidence then
    out := out ++ ["Policy.confidence_low_forbidden"]
  if e.severity == .none then
    out := out ++ ["Policy.severity_none_forbidden"]
  else if !severityAllowed e.domain e.policy e.severity then
    out := out ++ ["Policy.web_ch_only_rejects_medium_low"]
  return out

end DeepSonarVulnology.Domains

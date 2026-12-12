/-
  DeepSonar-Skills `severity-levels.md` §7 数据规模 × 字段敏感度矩阵
  与 §8 调整条款（ADJ-E1–E3 / ADJ-B1 / ADJ-B2 / ADJ-C1 / ADJ-C2）形式化模型。
-/
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Domains.Policy

namespace DeepSonarVulnology.Domains.SeverityMatrix

open DeepSonarVulnology.Core
open DeepSonarVulnology.Domains

/-- 数据规模（对齐 `shared/finding-schema.md`）。 -/
inductive DataScale where
  | none
  | single
  | enumerable
  | fullDump
  deriving DecidableEq, Repr

/-- 字段敏感度（对齐 `shared/finding-schema.md`）。 -/
inductive DataSensitivity where
  | low
  | medium
  | high
  deriving DecidableEq, Repr

/-- 严重度数值序（`none < low < medium < high < critical`）。 -/
def severityRank : Severity → Nat
  | .none => 0
  | .low => 1
  | .medium => 2
  | .high => 3
  | .critical => 4

def severityLe (a b : Severity) : Bool :=
  severityRank a <= severityRank b

def maxSeverity (a b : Severity) : Severity :=
  if severityRank a >= severityRank b then a else b

/-- §7 数据规模 × 字段敏感度矩阵上限计算。
    前置铁律：设计上公开的数据（`designedPublic = true`）永远返回 `none`，不因规模抬档。 -/
def matrixMaxSeverity
    (designedPublic : Bool) (scale : DataScale) (sens : DataSensitivity)
    (lowFullDumpExtraImpact : Bool) : Severity :=
  if designedPublic then
    .none
  else
    match scale, sens with
    | .none, _ => .none
    | .single, .low => .none
    | .single, .medium => .medium
    | .single, .high => .high
    | .enumerable, .low => .medium
    | .enumerable, .medium => .high
    | .enumerable, .high => .high
    | .fullDump, .low => if lowFullDumpExtraImpact then .high else .medium
    | .fullDump, .medium => .high
    | .fullDump, .high => .critical

/-- 铁律定理：设计上公开的数据无论规模多大（含 `fullDump`），矩阵结果恒为 `none`。 -/
theorem designedPublic_always_none (sc : DataScale) (se : DataSensitivity) (ex : Bool) :
    matrixMaxSeverity true sc se ex = .none := rfl

/-- 铁律定理：非公开全量高敏数据（`fullDump + high`）落入 `critical`。 -/
theorem fullDump_high_is_critical (ex : Bool) :
    matrixMaxSeverity false .fullDump .high ex = .critical := rfl

/-- 铁律定理：非公开低敏数据若无规模额外关联影响，最高不超过 `medium`。 -/
theorem low_without_extraImpact_at_most_medium (sc : DataScale) :
    severityRank (matrixMaxSeverity false sc .low false) <= severityRank .medium := by
  cases sc <;> decide

/-- §8 调整后允许的最高严重度计算（综合数据矩阵、ADJ-C1 链路终态、ADJ-E 环境降档、ADJ-B1/B2）。 -/
structure SeverityClaimEvidence where
  claimedSeverity : Severity
  designedPublic : Bool
  unauthorizedAccessEstablished : Bool
  scale : DataScale
  sensitivity : DataSensitivity
  lowFullDumpExtraImpact : Bool
  env : EnvironmentTier
  -- ADJ-C1: 链路终态
  chainTerminalSeverity : Option Severity
  chainTerminalProven : Bool
  -- ADJ-B1 & ADJ-B2: 修复绕过与重复
  isRegressionBypass : Bool
  regressionReRatedByActualImpact : Bool
  isExactDuplicate : Bool
  deriving DecidableEq, Repr

/-- 计算给定证据下规则允许的最高有效严重度。 -/
def allowedMaxSeverity (e : SeverityClaimEvidence) : Severity :=
  if !e.unauthorizedAccessEstablished || e.isExactDuplicate then
    .none
  else if e.isRegressionBypass && !e.regressionReRatedByActualImpact then
    .none
  else
    let base := matrixMaxSeverity e.designedPublic e.scale e.sensitivity e.lowFullDumpExtraImpact
    let withChain :=
      match e.chainTerminalSeverity with
      | some term =>
        if e.chainTerminalProven then maxSeverity base term
        else maxSeverity base (if severityRank term >= severityRank .high then .high else term)
      | none => base
    adjustSeverityByEnv withChain e.env

/-- 严重度声明合规命题：声明档位不得超过规则允许上限，且不得为 `none`（对正式 Finding）。 -/
def SeverityClaimValid (e : SeverityClaimEvidence) : Prop :=
  e.claimedSeverity ≠ .none ∧
  severityRank e.claimedSeverity ≤ severityRank (allowedMaxSeverity e)

def checkSeverityClaim (e : SeverityClaimEvidence) : Bool :=
  (e.claimedSeverity != .none) && severityLe e.claimedSeverity (allowedMaxSeverity e)

theorem checkSeverityClaim_sound (e : SeverityClaimEvidence) :
    checkSeverityClaim e = true ↔ SeverityClaimValid e := by
  unfold checkSeverityClaim SeverityClaimValid severityLe
  cases h : e.claimedSeverity <;> simp

instance : DecidableClaim SeverityClaimEvidence SeverityClaimValid where
  eval := checkSeverityClaim
  complete := checkSeverityClaim_sound

/-- ADJ-B2 铁律：完全重复的复报永远不得作为独立 Finding 通过严重度门禁。 -/
theorem exactDuplicate_blocks_severityClaim (e : SeverityClaimEvidence)
    (hDup : e.isExactDuplicate = true) : ¬ SeverityClaimValid e := by
  intro h
  have hLe := h.2
  have hMax : allowedMaxSeverity e = .none := by
    simp [allowedMaxSeverity, hDup]
  rw [hMax] at hLe
  cases hc : e.claimedSeverity with
  | none => exact h.1 hc
  | low => rw [hc] at hLe; simp [severityRank] at hLe
  | medium => rw [hc] at hLe; simp [severityRank] at hLe
  | high => rw [hc] at hLe; simp [severityRank] at hLe
  | critical => rw [hc] at hLe; simp [severityRank] at hLe

/-- ADJ-B1 铁律：修复绕过未按绕过后实际影响重评档位时，不得通过严重度门禁。 -/
theorem unreratedRegression_blocks_severityClaim (e : SeverityClaimEvidence)
    (hReg : e.isRegressionBypass = true)
    (hNoRe : e.regressionReRatedByActualImpact = false) : ¬ SeverityClaimValid e := by
  intro h
  have hLe := h.2
  have hMax : allowedMaxSeverity e = .none := by
    unfold allowedMaxSeverity
    by_cases h1 : (!e.unauthorizedAccessEstablished || e.isExactDuplicate) = true
    · simp [h1]
    · simp [h1, hReg, hNoRe]
  rw [hMax] at hLe
  cases hc : e.claimedSeverity with
  | none => exact h.1 hc
  | low => rw [hc] at hLe; simp [severityRank] at hLe
  | medium => rw [hc] at hLe; simp [severityRank] at hLe
  | high => rw [hc] at hLe; simp [severityRank] at hLe
  | critical => rw [hc] at hLe; simp [severityRank] at hLe

/-- 诊断严重度矩阵与调整条款失败原因。 -/
def diagnoseSeverityFailures (e : SeverityClaimEvidence) : List String := Id.run do
  let mut out : List String := []
  if !e.unauthorizedAccessEstablished then
    out := out ++ ["SeverityMatrix.unauthorized_access_not_established"]
  if e.designedPublic then
    out := out ++ ["SeverityMatrix.designed_public_data_is_none"]
  if e.isExactDuplicate then
    out := out ++ ["ADJ_B2.exact_duplicate_must_merge"]
  if e.isRegressionBypass && !e.regressionReRatedByActualImpact then
    out := out ++ ["ADJ_B1.regression_must_rerate_by_actual_impact"]
  if e.env == .localDevOnly then
    out := out ++ ["ADJ_E3.local_dev_only_is_none"]
  if e.claimedSeverity == .none then
    out := out ++ ["SeverityMatrix.claimed_none_not_reportable"]
  else if !severityLe e.claimedSeverity (allowedMaxSeverity e) then
    out := out ++ ["SeverityMatrix.overclaimed_severity_exceeds_matrix_and_adj_cap"]
  return out

end DeepSonarVulnology.Domains.SeverityMatrix

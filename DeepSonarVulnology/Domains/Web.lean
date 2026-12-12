/-
  Web 领域门禁（Gate T / S / E / C / R）。
  对齐 `DeepSonar-Skills/vuln-definitions/references/web-gates.md`。
-/
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Domains.Policy

namespace DeepSonarVulnology.Domains.Web

open DeepSonarVulnology.Core
open DeepSonarVulnology.Domains

/-- Web 资产范围状态。 -/
inductive WebScope where
  | inScope
  | inScopeWithConditions
  | outOfScope
  | unlisted
  deriving DecidableEq, Repr

/-- Web 域专项门禁证据。 -/
structure WebGateEvidence where
  -- Gate T: 威胁模型
  validThreatRole : Bool
  impactExceedsExistingCapability : Bool
  notSelfHarm : Bool
  notThirdPartyOwned : Bool
  -- Gate S: 资产范围
  scope : WebScope
  unlistedJustified : Bool
  -- Gate E: 环境合格性（ADJ-E1–E3）
  env : EnvironmentTier
  -- Gate C: 安全实害
  hasObservableSecurityImpact : Bool
  notExcludedCategory : Bool
  deriving DecidableEq, Repr

def WebScopeAccepted (s : WebScope) (unlistedJustified : Bool) : Prop :=
  match s with
  | .inScope | .inScopeWithConditions => True
  | .outOfScope => False
  | .unlisted => unlistedJustified = true

def checkWebScope (s : WebScope) (unlistedJustified : Bool) : Bool :=
  match s with
  | .inScope | .inScopeWithConditions => true
  | .outOfScope => false
  | .unlisted => unlistedJustified

theorem checkWebScope_sound (s : WebScope) (u : Bool) :
    checkWebScope s u = true ↔ WebScopeAccepted s u := by
  cases s <;> simp [checkWebScope, WebScopeAccepted]

def WebGateHolds (e : WebGateEvidence) : Prop :=
  e.validThreatRole = true ∧
  e.impactExceedsExistingCapability = true ∧
  e.notSelfHarm = true ∧
  e.notThirdPartyOwned = true ∧
  WebScopeAccepted e.scope e.unlistedJustified ∧
  e.env ≠ .localDevOnly ∧
  e.hasObservableSecurityImpact = true ∧
  e.notExcludedCategory = true

def checkWebGate (e : WebGateEvidence) : Bool :=
  e.validThreatRole && e.impactExceedsExistingCapability &&
  e.notSelfHarm && e.notThirdPartyOwned &&
  checkWebScope e.scope e.unlistedJustified &&
  (e.env != .localDevOnly) &&
  e.hasObservableSecurityImpact && e.notExcludedCategory

theorem checkWebGate_sound (e : WebGateEvidence) :
    checkWebGate e = true ↔ WebGateHolds e := by
  cases e with
  | mk role cap sh tp sc uj env imp ex =>
    cases env <;>
      simp [checkWebGate, WebGateHolds, checkWebScope_sound, Bool.and_eq_true, and_assoc]

instance : DecidableClaim WebGateEvidence WebGateHolds where
  eval := checkWebGate
  complete := checkWebGate_sound

/-- 仅本地开发环境（ADJ-E3）永远不得通过 Web 门禁。 -/
theorem localDevOnly_blocks_web (e : WebGateEvidence)
    (hEnv : e.env = .localDevOnly) : ¬ WebGateHolds e := by
  intro h
  exact h.2.2.2.2.2.1 hEnv

def diagnoseWebFailures (e : WebGateEvidence) : List String := Id.run do
  let mut out : List String := []
  if !e.validThreatRole then out := out ++ ["Web.GateT.invalid_role"]
  if !e.impactExceedsExistingCapability then out := out ++ ["Web.GateT.privilege_equivalent"]
  if !e.notSelfHarm then out := out ++ ["Web.GateT.self_harm"]
  if !e.notThirdPartyOwned then out := out ++ ["Web.GateS.third_party_boundary"]
  if !checkWebScope e.scope e.unlistedJustified then out := out ++ ["Web.GateS.out_of_scope_or_unjustified"]
  if e.env == .localDevOnly then out := out ++ ["Web.GateE.ADJ_E3_local_dev_only"]
  if !e.hasObservableSecurityImpact then out := out ++ ["Web.GateC.no_observable_impact"]
  if !e.notExcludedCategory then out := out ++ ["Web.GateC.excluded_category"]
  return out

end DeepSonarVulnology.Domains.Web

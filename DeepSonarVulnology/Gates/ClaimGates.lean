/-
  跨域证成门禁（G1–G5），严格对齐 DeepSonar-Skills `vuln-definitions/references/claim-gates.md`
  与 DeepSonar `apps/scheduler/src/vuln-proof-contract.ts`。

  本模块仅回答「缺陷是否成立」，并证明三态结论互斥：
  1. `established`（成立，可进入定级）
  2. `informationalFact`（信息性只读公开事实，只记 Fact，不得写 Finding）
  3. `insufficientEvidence`（证据不足，待核，不得冒充 None 也不得写 Finding）
-/
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Theories.Arithmetic

namespace DeepSonarVulnology.Gates

open DeepSonarVulnology.Core
open DeepSonarVulnology.Theories.Arithmetic

/-- G1 入口可达证据。 -/
structure G1Evidence where
  attackerInThreatModel : Bool
  noExtraHighPrivilege : Bool
  noNonDefaultSwitch : Bool
  noUnprovenSecondBug : Bool
  presentInShippingChannel : Bool
  deriving DecidableEq, Repr

/-- G2 攻击输入存在证据（含可选算术区间与变换方向校验）。 -/
structure G2Evidence where
  attackerControlledInput : Bool
  everyHopReachable : Bool
  arithmeticTrigger : Option IntInterval
  arithmeticImplBound : Option IntInterval
  transformDirection : Option TransformDirection
  deriving DecidableEq, Repr

/-- G3 五类封堵点全部显式枚举并排除。 -/
structure G3Evidence where
  calleeCheckRuledOut : Bool
  platformMechanismRuledOut : Bool
  callerWhitelistRuledOut : Bool
  victimSecondaryCheckRuledOut : Bool
  upstreamFixRuledOut : Bool
  deriving DecidableEq, Repr

/-- G4 受害面成立证据（严格拦截弱信号与自伤）。 -/
structure G4Evidence where
  concreteVictim : Bool
  defaultConfigHit : Bool
  realObservedOutcome : Bool
  weakSignalOnly : Bool
  selfHarmOnly : Bool
  deriving DecidableEq, Repr

/-- G5 分支与基线钉扎证据。 -/
structure G5Evidence where
  revisionPinned : Bool
  sourceBindingVerified : Bool
  targetBranchVerified : Bool
  deriving DecidableEq, Repr

/-- 完整跨域证成证据。 -/
structure ClaimEvidence where
  g1 : G1Evidence
  g2 : G2Evidence
  g3 : G3Evidence
  g4 : G4Evidence
  g5 : G5Evidence
  /-- 信息性三要件（仅在同时满足时可落入 `informationalFact`）。 -/
  confirmedReadOnly : Bool
  confirmedPublicContent : Bool
  confirmedNoSecurityImpact : Bool
  deriving DecidableEq, Repr

/-- G1 命题。 -/
def G1Holds (e : G1Evidence) : Prop :=
  e.attackerInThreatModel = true ∧
  e.noExtraHighPrivilege = true ∧
  e.noNonDefaultSwitch = true ∧
  e.noUnprovenSecondBug = true ∧
  e.presentInShippingChannel = true

def checkG1 (e : G1Evidence) : Bool :=
  e.attackerInThreatModel && e.noExtraHighPrivilege && e.noNonDefaultSwitch &&
  e.noUnprovenSecondBug && e.presentInShippingChannel

theorem checkG1_sound (e : G1Evidence) : checkG1 e = true ↔ G1Holds e := by
  cases e
  simp [checkG1, G1Holds, Bool.and_eq_true, and_assoc]

/-- G2 算术区间相容性：若提供了任一端区间，两端都必须提供且存在公共整数触发点。 -/
def G2ArithmeticHolds (e : G2Evidence) : Prop :=
  match e.arithmeticTrigger, e.arithmeticImplBound with
  | none, none => True
  | some trig, some bound => trig.overlaps bound
  | _, _ => False

def checkG2Arithmetic (e : G2Evidence) : Bool :=
  match e.arithmeticTrigger, e.arithmeticImplBound with
  | none, none => true
  | some trig, some bound => trig.overlapsBool bound
  | _, _ => false

theorem checkG2Arithmetic_sound (e : G2Evidence) :
    checkG2Arithmetic e = true ↔ G2ArithmeticHolds e := by
  cases e with
  | mk ctrl hop trig bound dir =>
    cases trig <;> cases bound <;>
      simp [checkG2Arithmetic, G2ArithmeticHolds, IntInterval.overlapsBool_iff]

/-- G2 变换方向相容性：若为变换类缺陷，不得只变小或只变安全。 -/
def G2TransformHolds (e : G2Evidence) : Prop :=
  match e.transformDirection with
  | none => True
  | some d => d.canBecomeUnsafe

def checkG2Transform (e : G2Evidence) : Bool :=
  match e.transformDirection with
  | none => true
  | some d => d.canBecomeUnsafeBool

theorem checkG2Transform_sound (e : G2Evidence) :
    checkG2Transform e = true ↔ G2TransformHolds e := by
  cases e with
  | mk ctrl hop trig bound dir =>
    cases dir <;> simp [checkG2Transform, G2TransformHolds, TransformDirection.canBecomeUnsafeBool_iff]

/-- G2 完整命题。 -/
def G2Holds (e : G2Evidence) : Prop :=
  e.attackerControlledInput = true ∧
  e.everyHopReachable = true ∧
  G2ArithmeticHolds e ∧
  G2TransformHolds e

def checkG2 (e : G2Evidence) : Bool :=
  e.attackerControlledInput && e.everyHopReachable && checkG2Arithmetic e && checkG2Transform e

theorem checkG2_sound (e : G2Evidence) : checkG2 e = true ↔ G2Holds e := by
  simp [checkG2, G2Holds, checkG2Arithmetic_sound, checkG2Transform_sound,
        Bool.and_eq_true, and_assoc]

/-- G3 命题。 -/
def G3Holds (e : G3Evidence) : Prop :=
  e.calleeCheckRuledOut = true ∧
  e.platformMechanismRuledOut = true ∧
  e.callerWhitelistRuledOut = true ∧
  e.victimSecondaryCheckRuledOut = true ∧
  e.upstreamFixRuledOut = true

def checkG3 (e : G3Evidence) : Bool :=
  e.calleeCheckRuledOut && e.platformMechanismRuledOut && e.callerWhitelistRuledOut &&
  e.victimSecondaryCheckRuledOut && e.upstreamFixRuledOut

theorem checkG3_sound (e : G3Evidence) : checkG3 e = true ↔ G3Holds e := by
  cases e
  simp [checkG3, G3Holds, Bool.and_eq_true, and_assoc]

/-- G4 命题：弱信号单独出现或自伤永远无法通过 G4。 -/
def G4Holds (e : G4Evidence) : Prop :=
  e.concreteVictim = true ∧
  e.defaultConfigHit = true ∧
  e.realObservedOutcome = true ∧
  e.weakSignalOnly = false ∧
  e.selfHarmOnly = false

def checkG4 (e : G4Evidence) : Bool :=
  e.concreteVictim && e.defaultConfigHit && e.realObservedOutcome &&
  (!e.weakSignalOnly) && (!e.selfHarmOnly)

theorem checkG4_sound (e : G4Evidence) : checkG4 e = true ↔ G4Holds e := by
  cases e
  simp [checkG4, G4Holds, Bool.and_eq_true, and_assoc]

/-- G5 命题。 -/
def G5Holds (e : G5Evidence) : Prop :=
  e.revisionPinned = true ∧
  e.sourceBindingVerified = true ∧
  e.targetBranchVerified = true

def checkG5 (e : G5Evidence) : Bool :=
  e.revisionPinned && e.sourceBindingVerified && e.targetBranchVerified

theorem checkG5_sound (e : G5Evidence) : checkG5 e = true ↔ G5Holds e := by
  cases e
  simp [checkG5, G5Holds, Bool.and_eq_true, and_assoc]

/-- G1–G5 全部成立（且未归为「确认无安全影响」的信息性事实）。 -/
def ClaimEstablished (e : ClaimEvidence) : Prop :=
  G1Holds e.g1 ∧ G2Holds e.g2 ∧ G3Holds e.g3 ∧ G4Holds e.g4 ∧ G5Holds e.g5 ∧
  e.confirmedNoSecurityImpact = false

def checkClaimEstablished (e : ClaimEvidence) : Bool :=
  checkG1 e.g1 && checkG2 e.g2 && checkG3 e.g3 && checkG4 e.g4 && checkG5 e.g5 &&
  (!e.confirmedNoSecurityImpact)

theorem checkClaimEstablished_sound (e : ClaimEvidence) :
    checkClaimEstablished e = true ↔ ClaimEstablished e := by
  simp [checkClaimEstablished, ClaimEstablished, checkG1_sound, checkG2_sound,
        checkG3_sound, checkG4_sound, checkG5_sound, Bool.and_eq_true, and_assoc]

instance : DecidableClaim ClaimEvidence ClaimEstablished where
  eval := checkClaimEstablished
  complete := checkClaimEstablished_sound

/-- 信息性 Fact 命题：已确认只读、内容可公开、无已证实安全影响，且未成立为缺陷。 -/
def InformationalFact (e : ClaimEvidence) : Prop :=
  ¬ ClaimEstablished e ∧
  e.confirmedReadOnly = true ∧
  e.confirmedPublicContent = true ∧
  e.confirmedNoSecurityImpact = true

/-- 证据不足（待核）命题：既不成立，也不是确认三要件齐全的信息性 Fact。 -/
def InsufficientEvidence (e : ClaimEvidence) : Prop :=
  ¬ ClaimEstablished e ∧ ¬ InformationalFact e

/-- 三态结论枚举。 -/
inductive ClaimState where
  | established
  | informationalFact
  | insufficientEvidence
  deriving DecidableEq, Repr

/-- 计算三态结论。 -/
def classifyClaim (e : ClaimEvidence) : ClaimState :=
  if checkClaimEstablished e then
    .established
  else if e.confirmedReadOnly && e.confirmedPublicContent && e.confirmedNoSecurityImpact then
    .informationalFact
  else
    .insufficientEvidence

/-- 三态互斥与完备定理 1：成立与信息性 Fact 互斥。 -/
theorem established_disjoint_informational (e : ClaimEvidence) :
    ¬ (ClaimEstablished e ∧ InformationalFact e) := by
  rintro ⟨hEst, hInfo⟩
  exact hInfo.1 hEst

/-- 三态互斥与完备定理 2：成立与证据不足互斥。 -/
theorem established_disjoint_insufficient (e : ClaimEvidence) :
    ¬ (ClaimEstablished e ∧ InsufficientEvidence e) := by
  rintro ⟨hEst, hIns⟩
  exact hIns.1 hEst

/-- 三态互斥与完备定理 3：信息性 Fact 与证据不足互斥。 -/
theorem informational_disjoint_insufficient (e : ClaimEvidence) :
    ¬ (InformationalFact e ∧ InsufficientEvidence e) := by
  rintro ⟨hInfo, hIns⟩
  exact hIns.2 hInfo

/-- 弱信号单独出现时永远无法通过证成门禁。 -/
theorem weakSignalOnly_blocks_established (e : ClaimEvidence)
    (hWeak : e.g4.weakSignalOnly = true) : ¬ ClaimEstablished e := by
  intro hEst
  have hFalse := hEst.2.2.2.1.2.2.2.1
  rw [hWeak] at hFalse
  exact Bool.noConfusion hFalse

/-- G2 算术区间不相交时永远无法通过证成门禁。 -/
theorem disjoint_arithmetic_blocks_established (e : ClaimEvidence)
    {trig bound : IntInterval}
    (hT : e.g2.arithmeticTrigger = some trig)
    (hB : e.g2.arithmeticImplBound = some bound)
    (hDisj : ¬ trig.overlaps bound) : ¬ ClaimEstablished e := by
  intro hEst
  have hArith := hEst.2.1.2.2.1
  unfold G2ArithmeticHolds at hArith
  rw [hT, hB] at hArith
  exact hDisj hArith

/-- 精确诊断失败门禁列表（供 DeepSonar 调度器向 Agent 返回可修正报错）。 -/
def diagnoseClaimFailures (e : ClaimEvidence) : List String := Id.run do
  let mut out : List String := []
  if !e.g1.attackerInThreatModel then out := out ++ ["G1.attacker_not_in_threat_model"]
  if !e.g1.noExtraHighPrivilege then out := out ++ ["G1.requires_extra_high_privilege"]
  if !e.g1.noNonDefaultSwitch then out := out ++ ["G1.requires_non_default_switch"]
  if !e.g1.noUnprovenSecondBug then out := out ++ ["G1.depends_on_unproven_second_bug"]
  if !e.g1.presentInShippingChannel then out := out ++ ["G1.not_in_shipping_channel"]
  if !e.g2.attackerControlledInput then out := out ++ ["G2.no_attacker_controlled_input"]
  if !e.g2.everyHopReachable then out := out ++ ["G2.unreachable_hop"]
  if !checkG2Arithmetic e.g2 then out := out ++ ["G2.arithmetic_interval_disjoint_or_incomplete"]
  if !checkG2Transform e.g2 then out := out ++ ["G2.transform_direction_only_safer"]
  if !e.g3.calleeCheckRuledOut then out := out ++ ["G3.callee_check_not_ruled_out"]
  if !e.g3.platformMechanismRuledOut then out := out ++ ["G3.platform_mechanism_not_ruled_out"]
  if !e.g3.callerWhitelistRuledOut then out := out ++ ["G3.caller_whitelist_not_ruled_out"]
  if !e.g3.victimSecondaryCheckRuledOut then out := out ++ ["G3.victim_secondary_check_not_ruled_out"]
  if !e.g3.upstreamFixRuledOut then out := out ++ ["G3.upstream_fix_not_ruled_out"]
  if !e.g4.concreteVictim then out := out ++ ["G4.missing_concrete_victim"]
  if !e.g4.defaultConfigHit then out := out ++ ["G4.not_hit_under_default_config"]
  if !e.g4.realObservedOutcome then out := out ++ ["G4.missing_real_observed_outcome"]
  if e.g4.weakSignalOnly then out := out ++ ["G4.weak_signal_only"]
  if e.g4.selfHarmOnly then out := out ++ ["G4.self_harm_only"]
  if !e.g5.revisionPinned then out := out ++ ["G5.revision_not_pinned"]
  if !e.g5.sourceBindingVerified then out := out ++ ["G5.source_binding_unverified"]
  if !e.g5.targetBranchVerified then out := out ++ ["G5.target_branch_unverified"]
  if e.confirmedNoSecurityImpact then out := out ++ ["G4.confirmed_no_security_impact"]
  return out

end DeepSonarVulnology.Gates

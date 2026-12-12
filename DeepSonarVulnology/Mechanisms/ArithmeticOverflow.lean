/-
  整数算术溢出 / 截断 / 符号转换机理（CWE-190 / CWE-191 / CWE-681 → CWE-682）。
  严格对齐 DeepSonar-Skills `claim-gates.md` G2 要求：
  触发取值区间与实现上界区间必须存在公共整数解，且变换方向不得只变安全。
-/
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Theories.Arithmetic

namespace DeepSonarVulnology.Mechanisms.ArithmeticOverflow

open DeepSonarVulnology.Core
open DeepSonarVulnology.Theories.Arithmetic

structure ArithmeticEvidence where
  inScope : Bool
  triggerRange : IntInterval
  implBound : IntInterval
  direction : TransformDirection
  reachesSecuritySink : Bool
  deriving DecidableEq, Repr

/-- CWE-190/191/681：可触发的整数算术计算缺陷。 -/
def ReachableArithmeticFlaw (e : ArithmeticEvidence) : Prop :=
  e.inScope = true ∧
  e.triggerRange.overlaps e.implBound ∧
  e.direction.canBecomeUnsafe ∧
  e.reachesSecuritySink = true

def checkArithmeticFlaw (e : ArithmeticEvidence) : Bool :=
  e.inScope &&
  e.triggerRange.overlapsBool e.implBound &&
  e.direction.canBecomeUnsafeBool &&
  e.reachesSecuritySink

theorem checkArithmeticFlaw_sound (e : ArithmeticEvidence) :
    checkArithmeticFlaw e = true ↔ ReachableArithmeticFlaw e := by
  simp [checkArithmeticFlaw, ReachableArithmeticFlaw,
        IntInterval.overlapsBool_iff, TransformDirection.canBecomeUnsafeBool_iff,
        Bool.and_eq_true, and_assoc]

instance : DecidableClaim ArithmeticEvidence ReachableArithmeticFlaw where
  eval := checkArithmeticFlaw
  complete := checkArithmeticFlaw_sound

/-- CWE-682：不正确的计算（父级弱点）。 -/
def IncorrectCalculation (e : ArithmeticEvidence) : Prop :=
  e.inScope = true ∧ e.triggerRange.overlaps e.implBound ∧ e.direction.canBecomeUnsafe

/-- 父级提升定理：算术溢出/截断缺陷 → CWE-682。 -/
theorem lift_arith_to_682 {e : ArithmeticEvidence} (h : ReachableArithmeticFlaw e) :
    IncorrectCalculation e :=
  ⟨h.1, h.2.1, h.2.2.1⟩

end DeepSonarVulnology.Mechanisms.ArithmeticOverflow

/-
  内存缓冲区越界读写机理（CWE-125 / CWE-787 → CWE-119）。
  由整数边界不等式 `offset < 0 ∨ extent ≤ offset` 在 Lean 4 内核中直接完成数学证明。
-/
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Theories.Arithmetic

namespace DeepSonarVulnology.Mechanisms.MemoryBounds

open DeepSonarVulnology.Core
open DeepSonarVulnology.Theories.Arithmetic

inductive AccessOp where
  | read
  | write
  deriving DecidableEq, Repr

structure BufferEvidence where
  inScope : Bool
  extent : Nat
  offset : Int
  op : AccessOp
  deriving DecidableEq, Repr

/-- CWE-125：越界读。 -/
def OutOfBoundsRead (e : BufferEvidence) : Prop :=
  e.inScope = true ∧ e.op = .read ∧ ¬ BufferOffsetValid e.extent e.offset

def checkOOBRead (e : BufferEvidence) : Bool :=
  e.inScope && (e.op == .read) && isOutOfBounds e.extent e.offset

theorem checkOOBRead_sound (e : BufferEvidence) :
    checkOOBRead e = true ↔ OutOfBoundsRead e := by
  cases e with
  | mk sc ext off op =>
    cases sc <;> cases op <;>
      simp [checkOOBRead, OutOfBoundsRead, isOutOfBounds_iff]

instance : DecidableClaim BufferEvidence OutOfBoundsRead where
  eval := checkOOBRead
  complete := checkOOBRead_sound

/-- CWE-787：越界写。 -/
def OutOfBoundsWrite (e : BufferEvidence) : Prop :=
  e.inScope = true ∧ e.op = .write ∧ ¬ BufferOffsetValid e.extent e.offset

def checkOOBWrite (e : BufferEvidence) : Bool :=
  e.inScope && (e.op == .write) && isOutOfBounds e.extent e.offset

theorem checkOOBWrite_sound (e : BufferEvidence) :
    checkOOBWrite e = true ↔ OutOfBoundsWrite e := by
  cases e with
  | mk sc ext off op =>
    cases sc <;> cases op <;>
      simp [checkOOBWrite, OutOfBoundsWrite, isOutOfBounds_iff]

instance : DecidableClaim BufferEvidence OutOfBoundsWrite where
  eval := checkOOBWrite
  complete := checkOOBWrite_sound

/-- CWE-119：缓冲区边界操作限制不当（父级弱点）。 -/
def ImproperBufferBounds (e : BufferEvidence) : Prop :=
  e.inScope = true ∧ ¬ BufferOffsetValid e.extent e.offset

def checkImproperBufferBounds (e : BufferEvidence) : Bool :=
  e.inScope && isOutOfBounds e.extent e.offset

theorem checkImproperBufferBounds_sound (e : BufferEvidence) :
    checkImproperBufferBounds e = true ↔ ImproperBufferBounds e := by
  cases e with
  | mk sc ext off op =>
    cases sc <;> simp [checkImproperBufferBounds, ImproperBufferBounds, isOutOfBounds_iff]

/-- 父级提升定理：CWE-125 → CWE-119。 -/
theorem lift_125_to_119 {e : BufferEvidence} (h : OutOfBoundsRead e) :
    ImproperBufferBounds e :=
  ⟨h.1, h.2.2⟩

/-- 父级提升定理：CWE-787 → CWE-119。 -/
theorem lift_787_to_119 {e : BufferEvidence} (h : OutOfBoundsWrite e) :
    ImproperBufferBounds e :=
  ⟨h.1, h.2.2⟩

end DeepSonarVulnology.Mechanisms.MemoryBounds

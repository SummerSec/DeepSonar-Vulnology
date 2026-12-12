/-
  算术区间、整数变换方向与缓冲区边界理论。
  直接支撑 DeepSonar-Skills `claim-gates.md` 的 G2 算术/变换核验
  与内存越界读写（CWE-125 / CWE-787 / CWE-119）数学证明。
-/
namespace DeepSonarVulnology.Theories.Arithmetic

/-- 闭整数区间 `[lo, hi]`。 -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- 闭区间非空。 -/
def IntInterval.nonEmpty (iv : IntInterval) : Prop :=
  iv.lo ≤ iv.hi

/-- 整数 `x` 落入闭区间 `iv`。 -/
def IntInterval.contains (iv : IntInterval) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- 两区间存在公共整数点（触发区间与实现上界区间相交）。 -/
def IntInterval.overlaps (a b : IntInterval) : Prop :=
  ∃ x : Int, a.contains x ∧ b.contains x

/-- 可计算相交判定。 -/
def IntInterval.overlapsBool (a b : IntInterval) : Bool :=
  decide (a.lo ≤ a.hi ∧ b.lo ≤ b.hi ∧ a.lo ≤ b.hi ∧ b.lo ≤ a.hi)

/-- 区间相交判定与存在公共整数点完全等价。 -/
theorem IntInterval.overlapsBool_iff (a b : IntInterval) :
    a.overlapsBool b = true ↔ a.overlaps b := by
  unfold overlapsBool overlaps contains
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨ha, hb, hab, hba⟩
    refine ⟨max a.lo b.lo, ?_, ?_⟩
    · constructor
      · exact Int.le_max_left a.lo b.lo
      · exact Int.max_le.mpr ⟨ha, hba⟩
    · constructor
      · exact Int.le_max_right a.lo b.lo
      · exact Int.max_le.mpr ⟨hab, hb⟩
  · rintro ⟨x, ⟨hal, hah⟩, ⟨hbl, hbh⟩⟩
    exact ⟨Int.le_trans hal hah, Int.le_trans hbl hbh,
           Int.le_trans hal hbh, Int.le_trans hbl hah⟩

/-- G2 变换类方向模型：截断、窄化、符号扩展、溢出后相对真实值的变化方向。 -/
inductive TransformDirection where
  | larger        -- 变换后可能变大（例如负数转无符号或乘法回绕导致越界访问）
  | indeterminate -- 方向不定（存在变危险分支）
  | smallerOrSafe -- 仅可能变小或保持更安全（例如 `n mod 2^32 ≤ n` 且仅收紧读取量）
  deriving DecidableEq, Repr

/-- 变换方向是否可能造成不安全偏离（`smallerOrSafe` 禁止继续推进）。 -/
def TransformDirection.canBecomeUnsafe (d : TransformDirection) : Prop :=
  d ≠ .smallerOrSafe

def TransformDirection.canBecomeUnsafeBool (d : TransformDirection) : Bool :=
  match d with
  | .smallerOrSafe => false
  | .larger | .indeterminate => true

theorem TransformDirection.canBecomeUnsafeBool_iff (d : TransformDirection) :
    d.canBecomeUnsafeBool = true ↔ d.canBecomeUnsafe := by
  cases d <;> simp [canBecomeUnsafeBool, canBecomeUnsafe]

/-- 合法缓冲区下标：非负且严格小于缓冲区容量 `extent`。 -/
def BufferOffsetValid (extent : Nat) (offset : Int) : Prop :=
  0 ≤ offset ∧ offset < (extent : Int)

/-- 越界判定函数。 -/
def isOutOfBounds (extent : Nat) (offset : Int) : Bool :=
  decide (offset < 0 ∨ (extent : Int) ≤ offset)

/-- 越界布尔判定与合法下标否定完全等价。 -/
theorem isOutOfBounds_iff (extent : Nat) (offset : Int) :
    isOutOfBounds extent offset = true ↔ ¬ BufferOffsetValid extent offset := by
  unfold isOutOfBounds BufferOffsetValid
  rw [decide_eq_true_iff]
  constructor
  · intro h hValid
    rcases h with hNeg | hHigh
    · exact Int.not_le.mpr hNeg hValid.1
    · exact Int.not_lt.mpr hHigh hValid.2
  · intro hNot
    by_cases h0 : offset < 0
    · exact Or.inl h0
    · right
      have hge : 0 ≤ offset := Int.not_lt.mp h0
      by_cases hlt : offset < (extent : Int)
      · exact False.elim (hNot ⟨hge, hlt⟩)
      · exact Int.not_lt.mp hlt

end DeepSonarVulnology.Theories.Arithmetic

/-
  基于 `Transition.Trace` 的执行轨迹见证机理：
  1. 并发竞态 / TOCTOU（CWE-362 / CWE-367）
  2. 内存生命周期 Use-After-Free（CWE-416）与 Double-Free（CWE-415）

  所有轨迹见证模型均采用单向可靠性（`mode = .witness`）：
  存在触发轨迹可证漏洞成立，单条未触发轨迹绝不能证明系统安全。
-/
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Theories.TransitionSystem

namespace DeepSonarVulnology.Mechanisms.TraceLifecycle

open DeepSonarVulnology.Core
open DeepSonarVulnology.Theories.Transition

/-! ### 1. 并发竞态 / TOCTOU（CWE-362 / CWE-367） -/

inductive RaceEvent where
  | enterExclusive (actor : Nat)
  | exitExclusive (actor : Nat)
  | modify (actor : Nat)
  deriving DecidableEq, Repr

structure RaceState where
  owner : Option Nat
  violated : Bool
  deriving DecidableEq, Repr

def raceInit : RaceState := { owner := none, violated := false }

def raceNext (s : RaceState) (ev : RaceEvent) : RaceState :=
  match ev with
  | .enterExclusive a =>
    match s.owner with
    | none => { s with owner := some a }
    | some _ => s
  | .exitExclusive a =>
    match s.owner with
    | some cur => if cur == a then { s with owner := none } else s
    | none => s
  | .modify a =>
    match s.owner with
    | some cur => if cur != a then { s with violated := true } else s
    | none => s

def raceStep (s : RaceState) (ev : RaceEvent) (t : RaceState) : Prop :=
  t = raceNext s ev

def raceSafe (s : RaceState) : Prop :=
  s.violated = false

structure RaceEvidence where
  inScope : Bool
  sharedResource : Bool
  requiresExclusiveWindow : Bool
  events : List RaceEvent
  deriving DecidableEq, Repr

/-- CWE-362 / CWE-367：存在有限事件轨迹在独占窗口内被另一执行主体并发修改。 -/
def RaceVulnerable (e : RaceEvidence) : Prop :=
  e.inScope = true ∧
  e.sharedResource = true ∧
  e.requiresExclusiveWindow = true ∧
  ReachableViolation raceStep raceSafe raceInit

private def runRace (s : RaceState) : List RaceEvent → RaceState
  | [] => s
  | ev :: rest => runRace (raceNext s ev) rest

private theorem runRace_trace (s : RaceState) (evs : List RaceEvent) :
    Trace raceStep s evs (runRace s evs) := by
  induction evs generalizing s with
  | nil => exact .empty s
  | cons ev rest ih => exact .extend rfl (ih (raceNext s ev))

def checkRaceWitness (e : RaceEvidence) : Bool :=
  e.inScope && e.sharedResource && e.requiresExclusiveWindow &&
  (runRace raceInit e.events).violated

/-- 单向可靠定理：有效竞态轨迹见证 → 存在可达安全违规。 -/
theorem checkRaceWitness_sound (e : RaceEvidence) :
    checkRaceWitness e = true → RaceVulnerable e := by
  intro h
  simp [checkRaceWitness, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hSc, hSh⟩, hEx⟩, hViol⟩
  refine ⟨hSc, hSh, hEx, e.events, runRace raceInit e.events, runRace_trace raceInit e.events, ?_⟩
  unfold raceSafe
  rw [hViol]
  intro hEq
  exact Bool.noConfusion hEq

/-! ### 2. 内存生命周期：Use-After-Free（CWE-416）与 Double-Free（CWE-415） -/

inductive MemEvent where
  | alloc
  | useObj
  | freeObj
  deriving DecidableEq, Repr

inductive MemState where
  | unallocated
  | live
  | freed
  | uafFault
  | doubleFreeFault
  deriving DecidableEq, Repr

def memNext (s : MemState) (ev : MemEvent) : MemState :=
  match s, ev with
  | .unallocated, .alloc => .live
  | .live, .useObj => .live
  | .live, .freeObj => .freed
  | .freed, .useObj => .uafFault
  | .freed, .freeObj => .doubleFreeFault
  | .freed, .alloc => .live
  | .uafFault, _ => .uafFault
  | .doubleFreeFault, _ => .doubleFreeFault
  | _, _ => s

def memStep (s : MemState) (ev : MemEvent) (t : MemState) : Prop :=
  t = memNext s ev

def uafSafe (s : MemState) : Prop := s ≠ .uafFault
def doubleFreeSafe (s : MemState) : Prop := s ≠ .doubleFreeFault

structure MemLifecycleEvidence where
  inScope : Bool
  events : List MemEvent
  deriving DecidableEq, Repr

private def runMem (s : MemState) : List MemEvent → MemState
  | [] => s
  | ev :: rest => runMem (memNext s ev) rest

private theorem runMem_trace (s : MemState) (evs : List MemEvent) :
    Trace memStep s evs (runMem s evs) := by
  induction evs generalizing s with
  | nil => exact .empty s
  | cons ev rest ih => exact .extend rfl (ih (memNext s ev))

/-- CWE-416：存在有限内存操作轨迹进入 Use-After-Free 状态。 -/
def UafVulnerable (e : MemLifecycleEvidence) : Prop :=
  e.inScope = true ∧ ReachableViolation memStep uafSafe .unallocated

def checkUafWitness (e : MemLifecycleEvidence) : Bool :=
  e.inScope && (runMem .unallocated e.events == .uafFault)

theorem checkUafWitness_sound (e : MemLifecycleEvidence) :
    checkUafWitness e = true → UafVulnerable e := by
  intro h
  simp [checkUafWitness, Bool.and_eq_true] at h
  rcases h with ⟨hSc, hFault⟩
  refine ⟨hSc, e.events, runMem .unallocated e.events, runMem_trace .unallocated e.events, ?_⟩
  unfold uafSafe
  intro hNe
  exact hNe hFault

/-- CWE-415：存在有限内存操作轨迹进入 Double-Free 状态。 -/
def DoubleFreeVulnerable (e : MemLifecycleEvidence) : Prop :=
  e.inScope = true ∧ ReachableViolation memStep doubleFreeSafe .unallocated

def checkDoubleFreeWitness (e : MemLifecycleEvidence) : Bool :=
  e.inScope && (runMem .unallocated e.events == .doubleFreeFault)

theorem checkDoubleFreeWitness_sound (e : MemLifecycleEvidence) :
    checkDoubleFreeWitness e = true → DoubleFreeVulnerable e := by
  intro h
  simp [checkDoubleFreeWitness, Bool.and_eq_true] at h
  rcases h with ⟨hSc, hFault⟩
  refine ⟨hSc, e.events, runMem .unallocated e.events, runMem_trace .unallocated e.events, ?_⟩
  unfold doubleFreeSafe
  intro hNe
  exact hNe hFault

/-- CWE-416 / CWE-415 父级弱点：内存生命周期违反（CWE-404 / CWE-119 家族）。 -/
def MemoryLifecycleCorrupted (e : MemLifecycleEvidence) : Prop :=
  UafVulnerable e ∨ DoubleFreeVulnerable e

theorem lift_uaf_to_memLifecycle {e : MemLifecycleEvidence} (h : UafVulnerable e) :
    MemoryLifecycleCorrupted e := Or.inl h

theorem lift_df_to_memLifecycle {e : MemLifecycleEvidence} (h : DoubleFreeVulnerable e) :
    MemoryLifecycleCorrupted e := Or.inr h

end DeepSonarVulnology.Mechanisms.TraceLifecycle

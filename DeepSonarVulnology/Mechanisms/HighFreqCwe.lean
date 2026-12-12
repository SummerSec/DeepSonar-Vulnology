/-
  高频 CWE 净室补充模块：
  - CWE-306（关键功能缺少认证）→ CWE-287（认证不当）
  - CWE-352（CSRF，严格对齐 `classification.md §4`：仅资金/权限/接管级状态变更成立）
  - CWE-23（相对路径穿越）与 CWE-36（绝对路径穿越）→ CWE-22（路径穿越）
  - CWE-78（OS 命令注入）→ CWE-77（命令注入）→ CWE-74（下游注入）
-/
import DeepSonarVulnology.Core.Verify

namespace DeepSonarVulnology.Mechanisms.HighFreqCwe

open DeepSonarVulnology.Core

/-! ### 1. 认证缺陷：CWE-306 → CWE-287 -/

structure AuthEvidence where
  inScope : Bool
  criticalFunction : Bool
  authRequired : Bool
  authChecked : Bool
  authBypassedOrForged : Bool
  grantsProtectedAccess : Bool
  deriving DecidableEq, Repr

/-- CWE-306：关键功能完全缺少认证检查。 -/
def MissingCriticalAuth (e : AuthEvidence) : Prop :=
  e.inScope = true ∧ e.criticalFunction = true ∧ e.authRequired = true ∧
  e.authChecked = false ∧ e.grantsProtectedAccess = true

def checkMissingCriticalAuth (e : AuthEvidence) : Bool :=
  e.inScope && e.criticalFunction && e.authRequired &&
  (!e.authChecked) && e.grantsProtectedAccess

theorem checkMissingCriticalAuth_sound (e : AuthEvidence) :
    checkMissingCriticalAuth e = true ↔ MissingCriticalAuth e := by
  cases e; simp [checkMissingCriticalAuth, MissingCriticalAuth, Bool.and_eq_true, and_assoc]

/-- CWE-287：认证不当（缺失关键认证，或认证存在但可绕过/伪造）。 -/
def ImproperAuthentication (e : AuthEvidence) : Prop :=
  MissingCriticalAuth e ∨
  (e.inScope = true ∧ e.authRequired = true ∧ e.authChecked = true ∧
   e.authBypassedOrForged = true ∧ e.grantsProtectedAccess = true)

def checkImproperAuth (e : AuthEvidence) : Bool :=
  checkMissingCriticalAuth e ||
  (e.inScope && e.authRequired && e.authChecked &&
   e.authBypassedOrForged && e.grantsProtectedAccess)

theorem checkImproperAuth_sound (e : AuthEvidence) :
    checkImproperAuth e = true ↔ ImproperAuthentication e := by
  simp [checkImproperAuth, ImproperAuthentication, checkMissingCriticalAuth_sound,
        Bool.or_eq_true, Bool.and_eq_true, and_assoc]

theorem lift_306_to_287 {e : AuthEvidence} (h : MissingCriticalAuth e) :
    ImproperAuthentication e := Or.inl h

/-! ### 2. CSRF：CWE-352（对齐 `classification.md §4`） -/

structure CsrfEvidence where
  inScope : Bool
  stateChangingAction : Bool
  ambientCredentialUsed : Bool
  antiCsrfMissingOrBypassed : Bool
  causesFundsPrivilegeOrTakeoverImpact : Bool -- 非敏感操作仅缺 token 归 M4，不成立高危 CSRF
  deriving DecidableEq, Repr

def CsrfHolds (e : CsrfEvidence) : Prop :=
  e.inScope = true ∧ e.stateChangingAction = true ∧
  e.ambientCredentialUsed = true ∧ e.antiCsrfMissingOrBypassed = true ∧
  e.causesFundsPrivilegeOrTakeoverImpact = true

def checkCsrf (e : CsrfEvidence) : Bool :=
  e.inScope && e.stateChangingAction && e.ambientCredentialUsed &&
  e.antiCsrfMissingOrBypassed && e.causesFundsPrivilegeOrTakeoverImpact

theorem checkCsrf_sound (e : CsrfEvidence) : checkCsrf e = true ↔ CsrfHolds e := by
  cases e; simp [checkCsrf, CsrfHolds, Bool.and_eq_true, and_assoc]

/-- 非敏感操作仅缺少 CSRF token 时，不得成立为资金/权限/接管级 CSRF。 -/
theorem nonsensitive_csrf_blocked (e : CsrfEvidence)
    (hNonSens : e.causesFundsPrivilegeOrTakeoverImpact = false) : ¬ CsrfHolds e := by
  intro h
  have hi := h.2.2.2.2
  rw [hNonSens] at hi
  exact Bool.noConfusion hi

/-! ### 3. 路径穿越细分：CWE-23 / CWE-36 → CWE-22 -/

structure PathTraversalEvidence where
  inScope : Bool
  attackerControlsPath : Bool
  usesRelativeDotDot : Bool
  usesAbsolutePath : Bool
  escapesIntendedRoot : Bool
  normalizationMissingOrBypassed : Bool
  reachesFileOp : Bool
  deriving DecidableEq, Repr

/-- CWE-22：路径穿越父级弱点。 -/
def PathTraversalParent (e : PathTraversalEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlsPath = true ∧
  e.escapesIntendedRoot = true ∧ e.normalizationMissingOrBypassed = true ∧
  e.reachesFileOp = true

/-- CWE-23：相对路径穿越（`../`）。 -/
def RelativePathTraversal (e : PathTraversalEvidence) : Prop :=
  PathTraversalParent e ∧ e.usesRelativeDotDot = true

def checkRelativePathTraversal (e : PathTraversalEvidence) : Bool :=
  e.inScope && e.attackerControlsPath && e.escapesIntendedRoot &&
  e.normalizationMissingOrBypassed && e.reachesFileOp && e.usesRelativeDotDot

theorem checkRelativePathTraversal_sound (e : PathTraversalEvidence) :
    checkRelativePathTraversal e = true ↔ RelativePathTraversal e := by
  cases e
  simp [checkRelativePathTraversal, RelativePathTraversal, PathTraversalParent,
        Bool.and_eq_true, and_assoc]

/-- CWE-36：绝对路径穿越（`/etc/passwd` 等）。 -/
def AbsolutePathTraversal (e : PathTraversalEvidence) : Prop :=
  PathTraversalParent e ∧ e.usesAbsolutePath = true

def checkAbsolutePathTraversal (e : PathTraversalEvidence) : Bool :=
  e.inScope && e.attackerControlsPath && e.escapesIntendedRoot &&
  e.normalizationMissingOrBypassed && e.reachesFileOp && e.usesAbsolutePath

theorem checkAbsolutePathTraversal_sound (e : PathTraversalEvidence) :
    checkAbsolutePathTraversal e = true ↔ AbsolutePathTraversal e := by
  cases e
  simp [checkAbsolutePathTraversal, AbsolutePathTraversal, PathTraversalParent,
        Bool.and_eq_true, and_assoc]

theorem lift_23_to_22 {e : PathTraversalEvidence} (h : RelativePathTraversal e) :
    PathTraversalParent e := h.1

theorem lift_36_to_22 {e : PathTraversalEvidence} (h : AbsolutePathTraversal e) :
    PathTraversalParent e := h.1

/-! ### 4. 命令注入提升链：CWE-78 → CWE-77 → CWE-74 -/

structure CommandInjectionEvidence where
  inScope : Bool
  attackerControlled : Bool
  isOsShellCommand : Bool
  reachesCommandSink : Bool
  breaksCommandStructure : Bool
  neutralizationMissingOrBypassed : Bool
  deriving DecidableEq, Repr

/-- CWE-74：下游注入父级。 -/
def CommandDownstreamInjection (e : CommandInjectionEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlled = true ∧ e.breaksCommandStructure = true

/-- CWE-77：通用命令注入。 -/
def CommandInjection (e : CommandInjectionEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlled = true ∧
  e.reachesCommandSink = true ∧ e.breaksCommandStructure = true ∧
  e.neutralizationMissingOrBypassed = true

def checkCommandInjection (e : CommandInjectionEvidence) : Bool :=
  e.inScope && e.attackerControlled && e.reachesCommandSink &&
  e.breaksCommandStructure && e.neutralizationMissingOrBypassed

theorem checkCommandInjection_sound (e : CommandInjectionEvidence) :
    checkCommandInjection e = true ↔ CommandInjection e := by
  cases e; simp [checkCommandInjection, CommandInjection, Bool.and_eq_true, and_assoc]

/-- CWE-78：OS 命令注入。 -/
def OsCommandInjection (e : CommandInjectionEvidence) : Prop :=
  CommandInjection e ∧ e.isOsShellCommand = true

def checkOsCommandInjection (e : CommandInjectionEvidence) : Bool :=
  checkCommandInjection e && e.isOsShellCommand

theorem checkOsCommandInjection_sound (e : CommandInjectionEvidence) :
    checkOsCommandInjection e = true ↔ OsCommandInjection e := by
  simp [checkOsCommandInjection, OsCommandInjection, checkCommandInjection_sound, Bool.and_eq_true]

theorem lift_78_to_77 {e : CommandInjectionEvidence} (h : OsCommandInjection e) :
    CommandInjection e := h.1

theorem lift_77_to_74 {e : CommandInjectionEvidence} (h : CommandInjection e) :
    CommandDownstreamInjection e := ⟨h.1, h.2.1, h.2.2.2.1⟩

end DeepSonarVulnology.Mechanisms.HighFreqCwe

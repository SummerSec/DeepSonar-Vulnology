/-
  Chrome / Chromium 领域门禁（Gate T / S / P / D / C / R）。
  对齐 `DeepSonar-Skills/vuln-definitions-chrome/references/gates.md`。
-/
import DeepSonarVulnology.Core.Verify

namespace DeepSonarVulnology.Domains.Chrome

open DeepSonarVulnology.Core

/-- Chrome 落点进程类别。 -/
inductive ChromeProcess where
  | browser
  | renderer
  | gpu
  | network
  | utility
  | kernel
  | other
  deriving DecidableEq, Repr

/-- Chrome 门禁证据。 -/
structure ChromeGateEvidence where
  -- Gate T & S
  inChromeScope : Bool
  notPureAiJailbreak : Bool -- 拒绝 INV19（纯越狱/幻觉/系统提示词）
  -- Gate P: 进程与沙箱认知
  targetProcess : ChromeProcess
  sandboxClassifiedByWeakestPlatform : Bool
  notMisclassifiedSiteIsolationAsOsEscape : Bool
  -- Gate D: 出货与可达
  shippingChannelReachable : Bool
  noUnsafeOrSingleProcessFlag : Bool
  -- Gate C & R: 安全实害与 MiraclePtr / 复现
  notMiraclePtrProtected : Bool -- MiraclePtr PROTECTED 必须停
  notCrashOnly : Bool           -- 纯崩溃 / CHECK 不是安全实害
  impactExceedsExistingCapability : Bool
  reproMeetsOfficialHarness : Bool
  deriving DecidableEq, Repr

def ChromeGateHolds (e : ChromeGateEvidence) : Prop :=
  e.inChromeScope = true ∧
  e.notPureAiJailbreak = true ∧
  e.sandboxClassifiedByWeakestPlatform = true ∧
  e.notMisclassifiedSiteIsolationAsOsEscape = true ∧
  e.shippingChannelReachable = true ∧
  e.noUnsafeOrSingleProcessFlag = true ∧
  e.notMiraclePtrProtected = true ∧
  e.notCrashOnly = true ∧
  e.impactExceedsExistingCapability = true ∧
  e.reproMeetsOfficialHarness = true

def checkChromeGate (e : ChromeGateEvidence) : Bool :=
  e.inChromeScope && e.notPureAiJailbreak &&
  e.sandboxClassifiedByWeakestPlatform && e.notMisclassifiedSiteIsolationAsOsEscape &&
  e.shippingChannelReachable && e.noUnsafeOrSingleProcessFlag &&
  e.notMiraclePtrProtected && e.notCrashOnly &&
  e.impactExceedsExistingCapability && e.reproMeetsOfficialHarness

theorem checkChromeGate_sound (e : ChromeGateEvidence) :
    checkChromeGate e = true ↔ ChromeGateHolds e := by
  cases e
  simp [checkChromeGate, ChromeGateHolds, Bool.and_eq_true, and_assoc]

instance : DecidableClaim ChromeGateEvidence ChromeGateHolds where
  eval := checkChromeGate
  complete := checkChromeGate_sound

/-- `MiraclePtr PROTECTED` 永远不得通过 Chrome 门禁。 -/
theorem miraclePtrProtected_blocks_chrome (e : ChromeGateEvidence)
    (hProt : e.notMiraclePtrProtected = false) : ¬ ChromeGateHolds e := by
  intro h
  have hp := h.2.2.2.2.2.2.1
  rw [hProt] at hp
  exact Bool.false_ne_true hp

/-- 将 Site Isolation 误判为 OS 沙箱逃逸永远不得通过 Chrome 门禁。 -/
theorem siteIsolationMisclassification_blocks_chrome (e : ChromeGateEvidence)
    (hBad : e.notMisclassifiedSiteIsolationAsOsEscape = false) : ¬ ChromeGateHolds e := by
  intro h
  have hm := h.2.2.2.1
  rw [hBad] at hm
  exact Bool.false_ne_true hm

def diagnoseChromeFailures (e : ChromeGateEvidence) : List String := Id.run do
  let mut out : List String := []
  if !e.inChromeScope then out := out ++ ["Chrome.GateS.out_of_scope"]
  if !e.notPureAiJailbreak then out := out ++ ["Chrome.GateS.INV19_ai_jailbreak_excluded"]
  if !e.sandboxClassifiedByWeakestPlatform then out := out ++ ["Chrome.GateP.sandbox_not_classified"]
  if !e.notMisclassifiedSiteIsolationAsOsEscape then out := out ++ ["Chrome.GateP.site_isolation_is_not_os_escape"]
  if !e.shippingChannelReachable then out := out ++ ["Chrome.GateD.not_in_shipping_channel"]
  if !e.noUnsafeOrSingleProcessFlag then out := out ++ ["Chrome.GateD.requires_unsafe_or_single_process"]
  if !e.notMiraclePtrProtected then out := out ++ ["Chrome.GateC.MiraclePtr_PROTECTED"]
  if !e.notCrashOnly then out := out ++ ["Chrome.GateC.crash_only_not_security_impact"]
  if !e.impactExceedsExistingCapability then out := out ++ ["Chrome.GateC.privilege_equivalent"]
  if !e.reproMeetsOfficialHarness then out := out ++ ["Chrome.GateR.non_official_harness"]
  return out

end DeepSonarVulnology.Domains.Chrome

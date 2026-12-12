/-
  编译期定理证明、公理审计与过度声明拒绝测试。
-/
import DeepSonarVulnology.Core.Audit
import DeepSonarVulnology.Gates.ClaimGates
import DeepSonarVulnology.Domains.Policy
import DeepSonarVulnology.Domains.Web
import DeepSonarVulnology.Domains.OpenHarmony
import DeepSonarVulnology.Domains.Chrome
import DeepSonarVulnology.Domains.Database
import DeepSonarVulnology.Domains.Mobile
import DeepSonarVulnology.Domains.SeverityMatrix
import DeepSonarVulnology.Mechanisms.MemoryBounds
import DeepSonarVulnology.Mechanisms.ArithmeticOverflow
import DeepSonarVulnology.Mechanisms.TraceLifecycle
import DeepSonarVulnology.Mechanisms.CoreEight
import DeepSonarVulnology.Mechanisms.WebExtensions
import DeepSonarVulnology.Mechanisms.HighFreqCwe
import DeepSonarVulnology.Mechanisms.UnifiedFinding
import DeepSonarVulnologyTests.Assert

namespace DeepSonarVulnologyTests.Proofs

open DeepSonarVulnology.Core
open DeepSonarVulnology.Theories.Arithmetic
open DeepSonarVulnology.Gates
open DeepSonarVulnology.Domains
open DeepSonarVulnology.Domains.Web
open DeepSonarVulnology.Domains.OpenHarmony
open DeepSonarVulnology.Domains.Chrome
open DeepSonarVulnology.Domains.Database
open DeepSonarVulnology.Domains.Mobile
open DeepSonarVulnology.Domains.SeverityMatrix
open DeepSonarVulnology.Mechanisms.MemoryBounds
open DeepSonarVulnology.Mechanisms.ArithmeticOverflow
open DeepSonarVulnology.Mechanisms.TraceLifecycle
open DeepSonarVulnology.Mechanisms.CoreEight
open DeepSonarVulnology.Mechanisms.WebExtensions
open DeepSonarVulnology.Mechanisms.HighFreqCwe
open DeepSonarVulnology.Mechanisms.UnifiedFinding

/-! ### 1. 公理审计（必须全部仅依赖标准公理） -/

#check_clean_axioms checkClaimEstablished_sound
#check_clean_axioms weakSignalOnly_blocks_established
#check_clean_axioms disjoint_arithmetic_blocks_established
#check_clean_axioms checkPolicy_sound
#check_clean_axioms low_confidence_never_reportable
#check_clean_axioms none_severity_never_reportable
#check_clean_axioms web_chOnly_rejects_medium_low
#check_clean_axioms checkWebGate_sound
#check_clean_axioms checkOhGate_sound
#check_clean_axioms checkChromeGate_sound
#check_clean_axioms checkDbGate_sound
#check_clean_axioms checkMobileGate_sound
#check_clean_axioms checkOOBRead_sound
#check_clean_axioms checkOOBWrite_sound
#check_clean_axioms checkArithmeticFlaw_sound
#check_clean_axioms checkRaceWitness_sound
#check_clean_axioms checkUafWitness_sound
#check_clean_axioms checkDoubleFreeWitness_sound
#check_clean_axioms checkRce_sound
#check_clean_axioms checkAuthz_sound
#check_clean_axioms unabusable_credential_never_secrets
#check_clean_axioms checkFormalFinding_sound
#check_clean_axioms checkClientSide_sound
#check_clean_axioms openRedirect_no_exfil_blocks_clientSide
#check_clean_axioms checkLogicFlaw_sound
#check_clean_axioms checkLogicReplayWitness_sound
#check_clean_axioms checkAiAgent_sound
#check_clean_axioms aiAgent_execSink_routes_to_rce
#check_clean_axioms checkComponent_sound
#check_clean_axioms sbom_or_versionOnly_blocks_component
#check_clean_axioms checkCloudNative_sound
#check_clean_axioms checkCrypto_sound
#check_clean_axioms unaccepted_forgery_blocks_crypto
#check_clean_axioms checkSeverityClaim_sound
#check_clean_axioms exactDuplicate_blocks_severityClaim
#check_clean_axioms unreratedRegression_blocks_severityClaim
#check_clean_axioms checkMissingCriticalAuth_sound
#check_clean_axioms checkImproperAuth_sound
#check_clean_axioms checkCsrf_sound
#check_clean_axioms nonsensitive_csrf_blocked
#check_clean_axioms checkRelativePathTraversal_sound
#check_clean_axioms checkAbsolutePathTraversal_sound
#check_clean_axioms checkOsCommandInjection_sound
#check_clean_axioms checkCommandInjection_sound

/-! ### 2. 正例证明测试 -/

private def sampleValidClaim : ClaimEvidence := {
  g1 := {
    attackerInThreatModel := true
    noExtraHighPrivilege := true
    noNonDefaultSwitch := true
    noUnprovenSecondBug := true
    presentInShippingChannel := true
  }
  g2 := {
    attackerControlledInput := true
    everyHopReachable := true
    arithmeticTrigger := some { lo := 128, hi := 512 }
    arithmeticImplBound := some { lo := 0, hi := 256 }
    transformDirection := some .larger
  }
  g3 := {
    calleeCheckRuledOut := true
    platformMechanismRuledOut := true
    callerWhitelistRuledOut := true
    victimSecondaryCheckRuledOut := true
    upstreamFixRuledOut := true
  }
  g4 := {
    concreteVictim := true
    defaultConfigHit := true
    realObservedOutcome := true
    weakSignalOnly := false
    selfHarmOnly := false
  }
  g5 := {
    revisionPinned := true
    sourceBindingVerified := true
    targetBranchVerified := true
  }
  confirmedReadOnly := false
  confirmedPublicContent := false
  confirmedNoSecurityImpact := false
}

theorem sample_claim_proved : ClaimEstablished sampleValidClaim :=
  fromCheckTrue checkClaimEstablished_sound sampleValidClaim rfl

theorem sample_oob_read_and_lift :
    ImproperBufferBounds { inScope := true, extent := 16, offset := 16, op := .read } := by
  have h125 : OutOfBoundsRead { inScope := true, extent := 16, offset := 16, op := .read } :=
    fromCheckTrue checkOOBRead_sound _ rfl
  exact lift_125_to_119 h125

theorem sample_uaf_trace_proved :
    MemoryLifecycleCorrupted { inScope := true, events := [.alloc, .freeObj, .useObj] } := by
  have h416 : UafVulnerable { inScope := true, events := [.alloc, .freeObj, .useObj] } :=
    fromWitnessTrue checkUafWitness_sound _ rfl
  exact lift_uaf_to_memLifecycle h416

theorem sample_race_trace_proved :
    RaceVulnerable {
      inScope := true
      sharedResource := true
      requiresExclusiveWindow := true
      events := [.enterExclusive 1, .modify 2, .exitExclusive 1]
    } :=
  fromWitnessTrue checkRaceWitness_sound _ rfl

#check_clean_axioms sample_claim_proved
#check_clean_axioms sample_oob_read_and_lift
#check_clean_axioms sample_uaf_trace_proved
#check_clean_axioms sample_race_trace_proved

/-! ### 3. 编译期过度声明拒绝测试（`expect_proof_error`） -/

-- 弱信号单独出现不得通过 G1–G5
expect_proof_error
  theorem overclaim_weak_signal :
      ClaimEstablished { sampleValidClaim with
        g4 := { sampleValidClaim.g4 with weakSignalOnly := true } } :=
    fromCheckTrue checkClaimEstablished_sound _ rfl

-- G2 算术区间不相交不得通过
expect_proof_error
  theorem overclaim_disjoint_arithmetic :
      ClaimEstablished { sampleValidClaim with
        g2 := { sampleValidClaim.g2 with
          arithmeticTrigger := some { lo := 1000, hi := 2000 }
          arithmeticImplBound := some { lo := 0, hi := 256 } } } :=
    fromCheckTrue checkClaimEstablished_sound _ rfl

-- Chrome MiraclePtr PROTECTED 不得通过
expect_proof_error
  theorem overclaim_chrome_miracleptr :
      ChromeGateHolds {
        inChromeScope := true
        notPureAiJailbreak := true
        targetProcess := .renderer
        sandboxClassifiedByWeakestPlatform := true
        notMisclassifiedSiteIsolationAsOsEscape := true
        shippingChannelReachable := true
        noUnsafeOrSingleProcessFlag := true
        notMiraclePtrProtected := false
        notCrashOnly := true
        impactExceedsExistingCapability := true
        reproMeetsOfficialHarness := true
      } :=
    fromCheckTrue checkChromeGate_sound _ rfl

-- Web ch_only 策略下 medium 不得写入正式 Finding
expect_proof_error
  theorem overclaim_web_ch_only_medium :
      ReportableByPolicy {
        domain := .web
        severity := .medium
        confidence := .high
        policy := .chOnly
      } :=
    fromCheckTrue checkPolicy_sound _ rfl

-- confidence = low 在任何域均不得写入正式 Finding
expect_proof_error
  theorem overclaim_oh_low_confidence :
      ReportableByPolicy {
        domain := .openharmony
        severity := .critical
        confidence := .low
        policy := .programTable
      } :=
    fromCheckTrue checkPolicy_sound _ rfl

-- 经中继但无旁证的 RCE 不得成立
expect_proof_error
  theorem overclaim_rce_uncorroborated_relay :
      RceHolds {
        inScope := true
        attackerControlled := true
        reachesExecSink := true
        viaRelay := true
        relayCorroborated := false
        executesAttackerPayload := true
      } :=
    fromCheckTrue checkRce_sound _ rfl

-- 未触发 UAF 的正常生命周期轨迹不得通过见证证明
expect_proof_error
  theorem overclaim_non_triggering_uaf :
      UafVulnerable { inScope := true, events := [.alloc, .useObj, .freeObj] } :=
    fromWitnessTrue checkUafWitness_sound _ rfl

-- 开放重定向凭据未离开原域不得通过 client-side 高危外带
expect_proof_error
  theorem overclaim_open_redirect_no_exfil :
      ClientSideHolds {
        inScope := true
        kind := .openRedirect
        attackerControlledContext := true
        reachesOtherUserSession := true
        stealsCredOrCrossOriginExecOrSensitiveAction := true
        credentialLeftOrigin := false
        chainsToScriptExec := false
        droveSensitiveAction := false
      } :=
    fromCheckTrue checkClientSide_sound _ rfl

-- A7 到达服务端执行 sink 不得归入 ai-agent（必须路由至 rce）
expect_proof_error
  theorem overclaim_ai_agent_exec_sink_wrong_class :
      AiAgentHolds {
        inScope := true
        controlsContextOrToolChannel := true
        boundaryCheckMissing := true
        gainsUnauthorizedDataCredOrAction := true
        textEchoOnly := false
        selfSessionJailbreakOnly := false
        reachesServerExecSink := true
      } :=
    fromCheckTrue checkAiAgent_sound _ rfl

-- 仅版本号/SBOM 清单不得成立为 component 漏洞
expect_proof_error
  theorem overclaim_component_sbom_only :
      ComponentHolds {
        inScope := true
        reachableInDeployment := true
        realisticPreconditions := true
        targetUnpatched := true
        notSbomOrVersionOnly := false
        isSupplyChainPkg := false
        supplyChainCodeExecuted := false
      } :=
    fromCheckTrue checkComponent_sound _ rfl

-- 设计公开数据即使全量导出（fullDump）也不得声明高危
expect_proof_error
  theorem overclaim_designed_public_full_dump :
      SeverityClaimValid {
        claimedSeverity := .high
        designedPublic := true
        unauthorizedAccessEstablished := true
        scale := .fullDump
        sensitivity := .high
        lowFullDumpExtraImpact := false
        env := .prod
        chainTerminalSeverity := none
        chainTerminalProven := false
        isRegressionBypass := false
        regressionReRatedByActualImpact := true
        isExactDuplicate := false
      } :=
    fromCheckTrue checkSeverityClaim_sound _ rfl

-- ADJ-B2 完全重复不得作为独立 Finding 通过严重度门禁
expect_proof_error
  theorem overclaim_exact_duplicate_severity :
      SeverityClaimValid {
        claimedSeverity := .critical
        designedPublic := false
        unauthorizedAccessEstablished := true
        scale := .fullDump
        sensitivity := .high
        lowFullDumpExtraImpact := false
        env := .prod
        chainTerminalSeverity := none
        chainTerminalProven := false
        isRegressionBypass := false
        regressionReRatedByActualImpact := true
        isExactDuplicate := true
      } :=
    fromCheckTrue checkSeverityClaim_sound _ rfl

-- 业务配额重放见证正例
theorem sample_logic_replay_proved :
    LogicReplayVulnerable {
      inScope := true
      initialQuota := 100
      events := [.consume 60, .consume 60]
    } :=
  fromWitnessTrue checkLogicReplayWitness_sound _ rfl

-- 非敏感操作缺 CSRF token 不得通过 CWE-352 高危门禁
expect_proof_error
  theorem overclaim_nonsensitive_csrf :
      CsrfHolds {
        inScope := true
        stateChangingAction := true
        ambientCredentialUsed := true
        antiCsrfMissingOrBypassed := true
        causesFundsPrivilegeOrTakeoverImpact := false
      } :=
    fromCheckTrue checkCsrf_sound _ rfl

#check_clean_axioms sample_logic_replay_proved

end DeepSonarVulnologyTests.Proofs

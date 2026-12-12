/-
  DeepSonar-Skills 六类 Web 领域扩展机理（补齐全部 14 类 `vuln_type`）：
  9.  client-side（XSS / UXSS / postMessage / CORS / 开放重定向 / 点击劫持）
  10. logic-flaw（业务规则绕过 + 基于 Transition.Trace 的重复消费/配额逃逸轨迹见证）
  11. ai-agent（提示词注入 / MCP 越权 / 跨租户记忆 / 沙箱逃逸 + A7 路由至 rce 边界定理）
  12. component（三段可达性判定：部署可达 ∧ 攻击前提 ∧ 未修补，拦截仅版本号/SBOM）
  13. cloud-native（云资源/编排/容器隔离，拦截设计公开资产与已是云管）
  14. crypto（签名/MAC/密文完整性/证书校验绕过，必须被系统实际接受）
-/
import DeepSonarVulnology.Core.Verify
import DeepSonarVulnology.Theories.TransitionSystem

namespace DeepSonarVulnology.Mechanisms.WebExtensions

open DeepSonarVulnology.Core
open DeepSonarVulnology.Theories.Transition

/-! ### 9. Client-Side（CWE-79 / CWE-346 / CWE-942 / CWE-601 / CWE-1021） -/

inductive ClientSideKind where
  | xssOrUxss
  | messageChannel
  | cors
  | openRedirect
  | clickjacking
  deriving DecidableEq, Repr

structure ClientSideEvidence where
  inScope : Bool
  kind : ClientSideKind
  attackerControlledContext : Bool
  reachesOtherUserSession : Bool   -- 拒绝 self-XSS
  stealsCredOrCrossOriginExecOrSensitiveAction : Bool
  credentialLeftOrigin : Bool      -- 开放重定向：凭据必须离开原域，否则止步 M2
  chainsToScriptExec : Bool        -- 开放重定向替代条件：链到脚本执行
  droveSensitiveAction : Bool      -- 点击劫持：必须驱动敏感操作，仅缺 frame 头不成立
  deriving DecidableEq, Repr

def ClientSideKindExtraHolds (e : ClientSideEvidence) : Prop :=
  match e.kind with
  | .openRedirect => e.credentialLeftOrigin = true ∨ e.chainsToScriptExec = true
  | .clickjacking => e.droveSensitiveAction = true
  | .xssOrUxss | .messageChannel | .cors => True

def checkClientSideKindExtra (e : ClientSideEvidence) : Bool :=
  match e.kind with
  | .openRedirect => e.credentialLeftOrigin || e.chainsToScriptExec
  | .clickjacking => e.droveSensitiveAction
  | .xssOrUxss | .messageChannel | .cors => true

theorem checkClientSideKindExtra_sound (e : ClientSideEvidence) :
    checkClientSideKindExtra e = true ↔ ClientSideKindExtraHolds e := by
  cases e with
  | mk sc k ctrl oth steal left chain drove =>
    cases k <;> simp [checkClientSideKindExtra, ClientSideKindExtraHolds, Bool.or_eq_true]

def ClientSideHolds (e : ClientSideEvidence) : Prop :=
  e.inScope = true ∧
  e.attackerControlledContext = true ∧
  e.reachesOtherUserSession = true ∧
  e.stealsCredOrCrossOriginExecOrSensitiveAction = true ∧
  ClientSideKindExtraHolds e

def checkClientSide (e : ClientSideEvidence) : Bool :=
  e.inScope && e.attackerControlledContext && e.reachesOtherUserSession &&
  e.stealsCredOrCrossOriginExecOrSensitiveAction && checkClientSideKindExtra e

theorem checkClientSide_sound (e : ClientSideEvidence) :
    checkClientSide e = true ↔ ClientSideHolds e := by
  simp [checkClientSide, ClientSideHolds, checkClientSideKindExtra_sound,
        Bool.and_eq_true, and_assoc]

/-- 开放重定向若凭据未离开原域且未链到脚本执行，不得成立为高危客户端外带。 -/
theorem openRedirect_no_exfil_blocks_clientSide (e : ClientSideEvidence)
    (hK : e.kind = .openRedirect)
    (hNoLeft : e.credentialLeftOrigin = false)
    (hNoChain : e.chainsToScriptExec = false) : ¬ ClientSideHolds e := by
  intro h
  have hk := h.2.2.2.2
  unfold ClientSideKindExtraHolds at hk
  rw [hK, hNoLeft, hNoChain] at hk
  rcases hk with h1 | h2
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h2

/-! ### 10. Logic Flaw（CWE-840）含可判定规则绕过与状态机重放/超发轨迹见证 -/

structure LogicFlawEvidence where
  inScope : Bool
  serverRuleBypassed : Bool
  independentOfMissingAuthz : Bool -- 去掉缺鉴权后规则绕过仍成立
  grantsUnauthorizedValueOrState : Bool
  reproducibleOutcome : Bool
  deriving DecidableEq, Repr

def LogicFlawHolds (e : LogicFlawEvidence) : Prop :=
  e.inScope = true ∧ e.serverRuleBypassed = true ∧
  e.independentOfMissingAuthz = true ∧
  e.grantsUnauthorizedValueOrState = true ∧ e.reproducibleOutcome = true

def checkLogicFlaw (e : LogicFlawEvidence) : Bool :=
  e.inScope && e.serverRuleBypassed && e.independentOfMissingAuthz &&
  e.grantsUnauthorizedValueOrState && e.reproducibleOutcome

theorem checkLogicFlaw_sound (e : LogicFlawEvidence) :
    checkLogicFlaw e = true ↔ LogicFlawHolds e := by
  cases e; simp [checkLogicFlaw, LogicFlawHolds, Bool.and_eq_true, and_assoc]

/-- 业务逻辑配额/一次券重放状态机（`mode = .witness`）。 -/
inductive QuotaEvent where
  | checkQuota (need : Nat)
  | consume (amount : Nat)
  | redeemOnce (tokenId : Nat)
  deriving DecidableEq, Repr

structure QuotaState where
  remaining : Int
  redeemed : List Nat
  violated : Bool
  deriving DecidableEq, Repr

def quotaInit (initialQuota : Nat) : QuotaState :=
  { remaining := (initialQuota : Int), redeemed := [], violated := false }

def quotaNext (s : QuotaState) (ev : QuotaEvent) : QuotaState :=
  match ev with
  | .checkQuota _ => s
  | .consume amt =>
    let nextRem := s.remaining - (amt : Int)
    { s with remaining := nextRem, violated := s.violated || decide (nextRem < 0) }
  | .redeemOnce tid =>
    if s.redeemed.contains tid then
      { s with violated := true }
    else
      { s with redeemed := tid :: s.redeemed }

def quotaStep (s : QuotaState) (ev : QuotaEvent) (t : QuotaState) : Prop :=
  t = quotaNext s ev

def quotaSafe (s : QuotaState) : Prop :=
  s.violated = false

structure LogicReplayEvidence where
  inScope : Bool
  initialQuota : Nat
  events : List QuotaEvent
  deriving DecidableEq, Repr

private def runQuota (s : QuotaState) : List QuotaEvent → QuotaState
  | [] => s
  | ev :: rest => runQuota (quotaNext s ev) rest

private theorem runQuota_trace (s : QuotaState) (evs : List QuotaEvent) :
    Trace quotaStep s evs (runQuota s evs) := by
  induction evs generalizing s with
  | nil => exact .empty s
  | cons ev rest ih => exact .extend rfl (ih (quotaNext s ev))

/-- 存在有限操作轨迹造成余额/配额超扣或一次性凭证重复消费。 -/
def LogicReplayVulnerable (e : LogicReplayEvidence) : Prop :=
  e.inScope = true ∧ ReachableViolation quotaStep quotaSafe (quotaInit e.initialQuota)

def checkLogicReplayWitness (e : LogicReplayEvidence) : Bool :=
  e.inScope && (runQuota (quotaInit e.initialQuota) e.events).violated

theorem checkLogicReplayWitness_sound (e : LogicReplayEvidence) :
    checkLogicReplayWitness e = true → LogicReplayVulnerable e := by
  intro h
  simp [checkLogicReplayWitness, Bool.and_eq_true] at h
  rcases h with ⟨hSc, hViol⟩
  refine ⟨hSc, e.events, runQuota (quotaInit e.initialQuota) e.events,
          runQuota_trace (quotaInit e.initialQuota) e.events, ?_⟩
  unfold quotaSafe
  rw [hViol]
  intro hEq
  exact Bool.noConfusion hEq

/-! ### 11. AI / Agent（CWE-1427 / CWE-653）含 A7 归类路由定理 -/

structure AiAgentEvidence where
  inScope : Bool
  controlsContextOrToolChannel : Bool
  boundaryCheckMissing : Bool
  gainsUnauthorizedDataCredOrAction : Bool
  textEchoOnly : Bool              -- 纯文本回显归 none
  selfSessionJailbreakOnly : Bool  -- 仅影响自身会话越狱归 N2
  reachesServerExecSink : Bool     -- A7：到达服务端执行 sink 必须归 rce，不归 ai-agent
  deriving DecidableEq, Repr

def AiAgentHolds (e : AiAgentEvidence) : Prop :=
  e.inScope = true ∧
  e.controlsContextOrToolChannel = true ∧
  e.boundaryCheckMissing = true ∧
  e.gainsUnauthorizedDataCredOrAction = true ∧
  e.textEchoOnly = false ∧
  e.selfSessionJailbreakOnly = false ∧
  e.reachesServerExecSink = false

def checkAiAgent (e : AiAgentEvidence) : Bool :=
  e.inScope && e.controlsContextOrToolChannel && e.boundaryCheckMissing &&
  e.gainsUnauthorizedDataCredOrAction && (!e.textEchoOnly) &&
  (!e.selfSessionJailbreakOnly) && (!e.reachesServerExecSink)

theorem checkAiAgent_sound (e : AiAgentEvidence) :
    checkAiAgent e = true ↔ AiAgentHolds e := by
  cases e; simp [checkAiAgent, AiAgentHolds, Bool.and_eq_true, and_assoc]

/-- 归类边界枚举：A7 到达执行 sink 必须归 `rce`，否则无执行 sink 才落回 `ai-agent`。 -/
inductive AiAgentPrimaryClass where
  | routeToRce
  | aiAgent
  | notVulnerable
  deriving DecidableEq, Repr

def classifyAiAgentPrimary (e : AiAgentEvidence) : AiAgentPrimaryClass :=
  if e.inScope && e.controlsContextOrToolChannel && e.boundaryCheckMissing &&
     e.gainsUnauthorizedDataCredOrAction && (!e.textEchoOnly) && (!e.selfSessionJailbreakOnly) then
    if e.reachesServerExecSink then .routeToRce else .aiAgent
  else
    .notVulnerable

/-- A7 边界定理：到达服务端执行 sink 时，不得落入 `AiAgentHolds`，必须路由至 `rce`。 -/
theorem aiAgent_execSink_routes_to_rce (e : AiAgentEvidence)
    (hExec : e.reachesServerExecSink = true) : ¬ AiAgentHolds e := by
  intro h
  have hFalse := h.2.2.2.2.2.2
  rw [hExec] at hFalse
  exact Bool.noConfusion hFalse

/-! ### 12. Component（CWE-1395 / CWE-1188）三段可达性判定 -/

structure ComponentEvidence where
  inScope : Bool
  reachableInDeployment : Bool    -- 段 1：组件与入口在部署中实际启用且网络可达
  realisticPreconditions : Bool   -- 段 2：不要求已是管理员或持有等价权限
  targetUnpatched : Bool          -- 段 3：目标版本尚未修补
  notSbomOrVersionOnly : Bool     -- 拦截 N1/N2/N4（仅版本号/依赖清单/错误页指纹）
  isSupplyChainPkg : Bool
  supplyChainCodeExecuted : Bool  -- 供应链包名仅出现在清单未执行不成立
  deriving DecidableEq, Repr

def ComponentHolds (e : ComponentEvidence) : Prop :=
  e.inScope = true ∧ e.reachableInDeployment = true ∧
  e.realisticPreconditions = true ∧ e.targetUnpatched = true ∧
  e.notSbomOrVersionOnly = true ∧
  (e.isSupplyChainPkg = true → e.supplyChainCodeExecuted = true)

def checkComponent (e : ComponentEvidence) : Bool :=
  e.inScope && e.reachableInDeployment && e.realisticPreconditions &&
  e.targetUnpatched && e.notSbomOrVersionOnly &&
  ((!e.isSupplyChainPkg) || e.supplyChainCodeExecuted)

theorem checkComponent_sound (e : ComponentEvidence) :
    checkComponent e = true ↔ ComponentHolds e := by
  cases e with
  | mk sc reach pre unp nsbom sup exec =>
    cases sc <;> cases reach <;> cases pre <;> cases unp <;>
      cases nsbom <;> cases sup <;> cases exec <;>
      simp [checkComponent, ComponentHolds]

/-- 仅凭版本号落后或 SBOM 清单出现，永远不得成立为组件漏洞。 -/
theorem sbom_or_versionOnly_blocks_component (e : ComponentEvidence)
    (hOnly : e.notSbomOrVersionOnly = false) : ¬ ComponentHolds e := by
  intro h
  have hn := h.2.2.2.2.1
  rw [hOnly] at hn
  exact Bool.noConfusion hn

/-! ### 13. Cloud-Native（CWE-653 / CWE-732） -/

structure CloudNativeEvidence where
  inScope : Bool
  notDesignedPublic : Bool      -- 拒绝设计上公开的桶或元数据
  notAlreadyCloudAdmin : Bool   -- 攻击者不是已有集群/云账号管理员
  isolationOrPolicyBroken : Bool
  gainsCrossBoundaryAccessOrExec : Bool
  notHealthOrVersionOnly : Bool -- 拒绝仅健康检查/版本号接口
  deriving DecidableEq, Repr

def CloudNativeHolds (e : CloudNativeEvidence) : Prop :=
  e.inScope = true ∧ e.notDesignedPublic = true ∧ e.notAlreadyCloudAdmin = true ∧
  e.isolationOrPolicyBroken = true ∧ e.gainsCrossBoundaryAccessOrExec = true ∧
  e.notHealthOrVersionOnly = true

def checkCloudNative (e : CloudNativeEvidence) : Bool :=
  e.inScope && e.notDesignedPublic && e.notAlreadyCloudAdmin &&
  e.isolationOrPolicyBroken && e.gainsCrossBoundaryAccessOrExec && e.notHealthOrVersionOnly

theorem checkCloudNative_sound (e : CloudNativeEvidence) :
    checkCloudNative e = true ↔ CloudNativeHolds e := by
  cases e; simp [checkCloudNative, CloudNativeHolds, Bool.and_eq_true, and_assoc]

/-! ### 14. Crypto（CWE-347 / CWE-353 / CWE-345 / CWE-295） -/

structure CryptoEvidence where
  inScope : Bool
  trustedAuthenticityOrIntegrityCheck : Bool
  checkMissingBypassableOrMalleable : Bool
  forgedDataAcceptedBySystem : Bool -- 必须已被系统实际接受，未接受为待核
  realisticAttackerModel : Bool     -- 不依赖已知私钥或本地管理员
  notWeakAlgoTheoryOnly : Bool      -- 仅算法弱而无现实可利用路径归 M1/none
  deriving DecidableEq, Repr

def CryptoHolds (e : CryptoEvidence) : Prop :=
  e.inScope = true ∧ e.trustedAuthenticityOrIntegrityCheck = true ∧
  e.checkMissingBypassableOrMalleable = true ∧
  e.forgedDataAcceptedBySystem = true ∧
  e.realisticAttackerModel = true ∧
  e.notWeakAlgoTheoryOnly = true

def checkCrypto (e : CryptoEvidence) : Bool :=
  e.inScope && e.trustedAuthenticityOrIntegrityCheck &&
  e.checkMissingBypassableOrMalleable && e.forgedDataAcceptedBySystem &&
  e.realisticAttackerModel && e.notWeakAlgoTheoryOnly

theorem checkCrypto_sound (e : CryptoEvidence) :
    checkCrypto e = true ↔ CryptoHolds e := by
  cases e; simp [checkCrypto, CryptoHolds, Bool.and_eq_true, and_assoc]

/-- 伪造断言或签名未被系统实际接受时，密码学缺陷不成立（必须停在待核）。 -/
theorem unaccepted_forgery_blocks_crypto (e : CryptoEvidence)
    (hNoAcc : e.forgedDataAcceptedBySystem = false) : ¬ CryptoHolds e := by
  intro h
  have ha := h.2.2.2.1
  rw [hNoAcc] at ha
  exact Bool.noConfusion ha

end DeepSonarVulnology.Mechanisms.WebExtensions

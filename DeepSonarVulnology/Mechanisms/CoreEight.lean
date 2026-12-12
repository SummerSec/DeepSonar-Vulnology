/-
  DeepSonar-Skills 八类核心通用机理（对齐全部 `wb-*` 与 `bb-*` 执行插件）：
  1. injection（SQL / Command / NoSQL / LDAP 注入）
  2. rce（代码/命令执行，含中继污点通路旁证门禁）
  3. ssrf（服务端请求伪造）
  4. authz（认证绕过、提权、IDOR，含受限管理角色越界检查与 CWE 提升）
  5. deserialization（反序列化到危险 gadget 链）
  6. file-access（路径边界穿越 / 任意文件读写上传执行）
  7. xxe（外部实体解析导致读文件/SSRF）
  8. secrets（有效且可滥用的凭据，独立于缺鉴权）

  同时形式化 `classification.md §2.1`：`secrets` 与 `authz` 的四步消歧与拆条定理。
-/
import DeepSonarVulnology.Core.Verify

namespace DeepSonarVulnology.Mechanisms.CoreEight

open DeepSonarVulnology.Core

/-! ### 1. Injection（CWE-89 / CWE-78 → CWE-74） -/

inductive InjectionKind where
  | sql | osCommand | nosql | ldap
  deriving DecidableEq, Repr

structure InjectionEvidence where
  inScope : Bool
  kind : InjectionKind
  attackerControlled : Bool
  reachesInterpreterSink : Bool
  breaksIntendedStructure : Bool
  neutralizationMissingOrBypassed : Bool
  deriving DecidableEq, Repr

def InjectionHolds (e : InjectionEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlled = true ∧
  e.reachesInterpreterSink = true ∧ e.breaksIntendedStructure = true ∧
  e.neutralizationMissingOrBypassed = true

def checkInjection (e : InjectionEvidence) : Bool :=
  e.inScope && e.attackerControlled && e.reachesInterpreterSink &&
  e.breaksIntendedStructure && e.neutralizationMissingOrBypassed

theorem checkInjection_sound (e : InjectionEvidence) :
    checkInjection e = true ↔ InjectionHolds e := by
  cases e; simp [checkInjection, InjectionHolds, Bool.and_eq_true, and_assoc]

/-- 父级提升：任意具体注入 → CWE-74（Downstream Injection）。 -/
def DownstreamInjection (e : InjectionEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlled = true ∧ e.breaksIntendedStructure = true

theorem lift_injection_to_74 {e : InjectionEvidence} (h : InjectionHolds e) :
    DownstreamInjection e := ⟨h.1, h.2.1, h.2.2.2.1⟩

/-! ### 2. RCE（含中继污点通路旁证门禁，对齐 `web-gates.md` Gate C） -/

structure RceEvidence where
  inScope : Bool
  attackerControlled : Bool
  reachesExecSink : Bool
  viaRelay : Bool          -- 是否经模型回显/持久化配置/队列/函数中继
  relayCorroborated : Bool -- 若经中继，必须附白盒数据流/执行输出/OOB/状态变化/时延旁证
  executesAttackerPayload : Bool
  deriving DecidableEq, Repr

def RceHolds (e : RceEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlled = true ∧
  e.reachesExecSink = true ∧
  (e.viaRelay = true → e.relayCorroborated = true) ∧
  e.executesAttackerPayload = true

def checkRce (e : RceEvidence) : Bool :=
  e.inScope && e.attackerControlled && e.reachesExecSink &&
  ((!e.viaRelay) || e.relayCorroborated) && e.executesAttackerPayload

theorem checkRce_sound (e : RceEvidence) : checkRce e = true ↔ RceHolds e := by
  cases e with
  | mk sc ctrl sink relay corr exec =>
    cases sc <;> cases ctrl <;> cases sink <;> cases relay <;> cases corr <;> cases exec <;>
      simp [checkRce, RceHolds]

/-- 经中继但无任何可归因旁证时，RCE 永不成立。 -/
theorem uncorroborated_relay_blocks_rce (e : RceEvidence)
    (hRelay : e.viaRelay = true) (hNoCorr : e.relayCorroborated = false) :
    ¬ RceHolds e := by
  intro h
  have hc := h.2.2.2.1 hRelay
  rw [hNoCorr] at hc
  exact Bool.false_ne_true hc

/-! ### 3. SSRF（CWE-918） -/

structure SsrfEvidence where
  inScope : Bool
  attackerControlsTarget : Bool
  serverIssuesOutboundRequest : Bool
  crossesInternalOrMetadataBoundary : Bool
  hasObservableImpactOrSensitiveRead : Bool -- 拒绝仅存活探测
  deriving DecidableEq, Repr

def SsrfHolds (e : SsrfEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlsTarget = true ∧
  e.serverIssuesOutboundRequest = true ∧
  e.crossesInternalOrMetadataBoundary = true ∧
  e.hasObservableImpactOrSensitiveRead = true

def checkSsrf (e : SsrfEvidence) : Bool :=
  e.inScope && e.attackerControlsTarget && e.serverIssuesOutboundRequest &&
  e.crossesInternalOrMetadataBoundary && e.hasObservableImpactOrSensitiveRead

theorem checkSsrf_sound (e : SsrfEvidence) : checkSsrf e = true ↔ SsrfHolds e := by
  cases e; simp [checkSsrf, SsrfHolds, Bool.and_eq_true, and_assoc]

/-! ### 4. Authz（CWE-862 / CWE-863 → CWE-285 → CWE-284） -/

structure AuthzEvidence where
  inScope : Bool
  authorizationRequired : Bool
  intendedAuthorized : Bool
  checkPerformed : Option Bool -- none 表示缺失鉴权（CWE-862）；some true 且 intended=false 表示错误鉴权（CWE-863）
  exceedsAssignedRole : Bool   -- 对齐 T1b：受限管理角色必须取得角色外能力
  effectiveActionOccurred : Bool
  deriving DecidableEq, Repr

/-- CWE-862：缺失授权检查。 -/
def MissingAuthorization (e : AuthzEvidence) : Prop :=
  e.inScope = true ∧ e.authorizationRequired = true ∧
  e.intendedAuthorized = false ∧ e.checkPerformed = none ∧
  e.exceedsAssignedRole = true ∧ e.effectiveActionOccurred = true

def checkMissingAuthz (e : AuthzEvidence) : Bool :=
  e.inScope && e.authorizationRequired && (!e.intendedAuthorized) &&
  e.checkPerformed.isNone && e.exceedsAssignedRole && e.effectiveActionOccurred

theorem checkMissingAuthz_sound (e : AuthzEvidence) :
    checkMissingAuthz e = true ↔ MissingAuthorization e := by
  cases e with
  | mk sc req intd chk ex eff =>
    cases sc <;> cases req <;> cases intd <;> cases chk <;> cases ex <;> cases eff <;>
      simp [checkMissingAuthz, MissingAuthorization]

/-- CWE-863：授权检查逻辑错误（允许了未预期操作）。 -/
def IncorrectAuthorization (e : AuthzEvidence) : Prop :=
  e.inScope = true ∧ e.authorizationRequired = true ∧
  e.intendedAuthorized = false ∧ e.checkPerformed = some true ∧
  e.exceedsAssignedRole = true ∧ e.effectiveActionOccurred = true

def checkIncorrectAuthz (e : AuthzEvidence) : Bool :=
  e.inScope && e.authorizationRequired && (!e.intendedAuthorized) &&
  (e.checkPerformed == some true) && e.exceedsAssignedRole && e.effectiveActionOccurred

theorem checkIncorrectAuthz_sound (e : AuthzEvidence) :
    checkIncorrectAuthz e = true ↔ IncorrectAuthorization e := by
  cases e with
  | mk sc req intd chk ex eff =>
    cases sc <;> cases req <;> cases intd <;> cases chk with
    | none => simp [checkIncorrectAuthz, IncorrectAuthorization]
    | some b => cases b <;> cases ex <;> cases eff <;> simp [checkIncorrectAuthz, IncorrectAuthorization]

/-- CWE-285：不当授权（父级）。 -/
def ImproperAuthorization (e : AuthzEvidence) : Prop :=
  MissingAuthorization e ∨ IncorrectAuthorization e

def checkAuthz (e : AuthzEvidence) : Bool :=
  checkMissingAuthz e || checkIncorrectAuthz e

theorem checkAuthz_sound (e : AuthzEvidence) :
    checkAuthz e = true ↔ ImproperAuthorization e := by
  simp [checkAuthz, ImproperAuthorization, checkMissingAuthz_sound, checkIncorrectAuthz_sound]

/-- CWE-284：不当访问控制（祖父级）。 -/
def ImproperAccessControl (e : AuthzEvidence) : Prop :=
  e.inScope = true ∧ e.intendedAuthorized = false ∧ e.effectiveActionOccurred = true

theorem lift_862_to_285 {e : AuthzEvidence} (h : MissingAuthorization e) :
    ImproperAuthorization e := Or.inl h

theorem lift_863_to_285 {e : AuthzEvidence} (h : IncorrectAuthorization e) :
    ImproperAuthorization e := Or.inr h

theorem lift_285_to_284 {e : AuthzEvidence} (h : ImproperAuthorization e) :
    ImproperAccessControl e := by
  rcases h with hm | hi
  · exact ⟨hm.1, hm.2.2.1, hm.2.2.2.2.2⟩
  · exact ⟨hi.1, hi.2.2.1, hi.2.2.2.2.2⟩

/-! ### 5. Deserialization（CWE-502） -/

structure DeserializationEvidence where
  inScope : Bool
  untrustedInput : Bool
  reachesDeserializer : Bool
  gadgetChainReachable : Bool
  noEffectiveTypeAllowlist : Bool
  deriving DecidableEq, Repr

def DeserializationHolds (e : DeserializationEvidence) : Prop :=
  e.inScope = true ∧ e.untrustedInput = true ∧ e.reachesDeserializer = true ∧
  e.gadgetChainReachable = true ∧ e.noEffectiveTypeAllowlist = true

def checkDeserialization (e : DeserializationEvidence) : Bool :=
  e.inScope && e.untrustedInput && e.reachesDeserializer &&
  e.gadgetChainReachable && e.noEffectiveTypeAllowlist

theorem checkDeserialization_sound (e : DeserializationEvidence) :
    checkDeserialization e = true ↔ DeserializationHolds e := by
  cases e; simp [checkDeserialization, DeserializationHolds, Bool.and_eq_true, and_assoc]

/-! ### 6. File Access（CWE-22 / CWE-434） -/

structure FileAccessEvidence where
  inScope : Bool
  attackerControlsPathOrFile : Bool
  escapesIntendedRootOrWritesExec : Bool
  normalizationCheckMissingOrBypassed : Bool
  readsSensitiveOrExecutes : Bool
  deriving DecidableEq, Repr

def FileAccessHolds (e : FileAccessEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlsPathOrFile = true ∧
  e.escapesIntendedRootOrWritesExec = true ∧
  e.normalizationCheckMissingOrBypassed = true ∧
  e.readsSensitiveOrExecutes = true

def checkFileAccess (e : FileAccessEvidence) : Bool :=
  e.inScope && e.attackerControlsPathOrFile && e.escapesIntendedRootOrWritesExec &&
  e.normalizationCheckMissingOrBypassed && e.readsSensitiveOrExecutes

theorem checkFileAccess_sound (e : FileAccessEvidence) :
    checkFileAccess e = true ↔ FileAccessHolds e := by
  cases e; simp [checkFileAccess, FileAccessHolds, Bool.and_eq_true, and_assoc]

/-! ### 7. XXE（CWE-611） -/

structure XxeEvidence where
  inScope : Bool
  attackerControlsXml : Bool
  externalEntitiesEnabled : Bool
  readsFileOrTriggersSsrf : Bool
  deriving DecidableEq, Repr

def XxeHolds (e : XxeEvidence) : Prop :=
  e.inScope = true ∧ e.attackerControlsXml = true ∧
  e.externalEntitiesEnabled = true ∧ e.readsFileOrTriggersSsrf = true

def checkXxe (e : XxeEvidence) : Bool :=
  e.inScope && e.attackerControlsXml && e.externalEntitiesEnabled && e.readsFileOrTriggersSsrf

theorem checkXxe_sound (e : XxeEvidence) : checkXxe e = true ↔ XxeHolds e := by
  cases e; simp [checkXxe, XxeHolds, Bool.and_eq_true, and_assoc]

/-! ### 8. Secrets（CWE-798）与 `secrets` ↔ `authz` 消歧定理（`classification.md §2.1`） -/

structure SecretsEvidence where
  inScope : Bool
  credentialExposed : Bool
  credentialValidAndAbusable : Bool -- 拒绝假密钥 / test / dummy / 已失效密钥
  holdsWithoutMissingAuthz : Bool   -- 去掉「接口缺授权」后缺陷仍成立
  deriving DecidableEq, Repr

def SecretsHolds (e : SecretsEvidence) : Prop :=
  e.inScope = true ∧ e.credentialExposed = true ∧
  e.credentialValidAndAbusable = true ∧ e.holdsWithoutMissingAuthz = true

def checkSecrets (e : SecretsEvidence) : Bool :=
  e.inScope && e.credentialExposed && e.credentialValidAndAbusable && e.holdsWithoutMissingAuthz

theorem checkSecrets_sound (e : SecretsEvidence) : checkSecrets e = true ↔ SecretsHolds e := by
  cases e; simp [checkSecrets, SecretsHolds, Bool.and_eq_true, and_assoc]

/-- `classification.md §2.1` 四步消歧输出。 -/
inductive DisambiguationOutcome where
  | noneReportable
  | secretsOnly
  | authzOnly
  | splitSecretsAndAuthz
  deriving DecidableEq, Repr

/-- 按 `classification.md §2.1` 四问严格消歧，不按类型序号拍脑袋。 -/
def disambiguateSecretsAuthz
    (credAbusable holdsWithoutAuthz hasIndependentAuthzFlaw : Bool) :
    DisambiguationOutcome :=
  let secretsValid := credAbusable && holdsWithoutAuthz
  match secretsValid, hasIndependentAuthzFlaw with
  | true, true => .splitSecretsAndAuthz
  | true, false => .secretsOnly
  | false, true => .authzOnly
  | false, false => .noneReportable

/-- 消歧定理：若凭据本身不可滥用，绝不归类为 `secrets` 或拆分出 `secrets`。 -/
theorem unabusable_credential_never_secrets (hNoAuthz hIndep : Bool) :
    disambiguateSecretsAuthz false hNoAuthz hIndep ≠ .secretsOnly ∧
    disambiguateSecretsAuthz false hNoAuthz hIndep ≠ .splitSecretsAndAuthz := by
  cases hIndep <;> simp [disambiguateSecretsAuthz]

/-- 消歧定理：凭据独立成立且存在独立缺鉴权时，必须拆为两条独立 Finding。 -/
theorem both_root_causes_must_split :
    disambiguateSecretsAuthz true true true = .splitSecretsAndAuthz := rfl

end DeepSonarVulnology.Mechanisms.CoreEight

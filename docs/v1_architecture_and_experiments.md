# G-ACG v1.0 精简方法论架构、改进方案与受控实验规划

> **文档定位**：本文档在复盘 G-ACG v0.1 端到端实跑（跳棋可解树 #11，全自动产出 412 行零 `sorry` 模块 [BipartiteLeafBound.lean](PegSolitaire/BipartiteLeafBound.lean)）与 2024–2026 相关工作痛点的基础上，对方法论做了一次**坚决的奥卡姆剃刀瘦身**：将系统清晰切分为 **4 块不可替代的方法论核心（Core）**、**按需挂载的领域/搜索插件（Plugins）** 与 **工程护栏（Guardrails）**，并据此重构了干净可解释的 **4 组核心消融实验矩阵**。
>
> **日期**：2026-12-15

---

## 一、为什么必须做“方法论瘦身”？

在首轮实现与实跑后，我们发现两个必须立刻纠正的架构漂移风险：
1. **领域特化代码渗入核心**：多项式工具 `PolyUtils`（分圆分解、$\Phi_2$-商）与 Weak Bruhat PR #2 专用的 Kronecker $2^B$ 谷底回放模板曾被放进 `core/`，一旦切到图论或组合设计领域即成死代码，削弱通用方法论说服力。
2. **过度工程化与“大杂烩”稀释主线**：在线 UCB1 Bandit（单次任务仅十余次调用，样本量远不足以收敛）、Lean 4.35 版本速查表、反目标泄漏检查等工程补丁若与核心方法论并列宣称，会让审稿人抓不住主线并导致消融组合爆炸。

因此，v1.0 正式确立 **三层边界纪律**：

| 层级 | 职责定位 | 目录 | 是否属于方法论核心创新 |
| :--- | :--- | :--- | :---: |
| **Layer 1: Core Methodology** | 跨领域普遍成立的 4 项发现原语（零领域代码、零版本补丁） | `g_acg/core/` | **是（主文核心）** |
| **Layer 2: Domain & Search Plugins** | 针对特定对象形态或问题原型的可选扩展（多项式、Kronecker 回放、程序构造） | `g_acg/plugins/` | 否（按需插槽） |
| **Layer 3: Engineering Guardrails** | 保障可复现性、零信任合规与算力成本的工程卫生设施 | `g_acg/guardrails/` | 否（实现细节） |

---

## 二、Layer 1：4 块不可替代的方法论核心（Core）

```mermaid
flowchart LR
    P1["1. 活理论库与广义缺口 Δ_t<br/>(Living Theory & Dynamic Peeling)"] --> P2["2. 连续裕量搜索 + 双重经验证伪<br/>(Margin Search + Holdout & Stage 3.5)"]
    P2 --> P3["3. LLM 概念归纳与猜想合成<br/>(Inductive Concept Synthesis)"]
    P3 --> P4["4. 形式化即传感器<br/>(Formal Verification as a Sensor)"]
    P4 -->|"认证通过 → 动态热回写收缩 Δ_{t+1}"| P1
    P4 -->|"证明卡死 → 抽子目标并行证伪/修正"| P2
```

1. **原语 1 · 活理论库与动态残差剥离（`core/theory_base.py`, `core/engine.py`）**
   - 维护三栏状态账本（已证 / 猜想 / No-Go 反例）与跨轮单调收缩的广义缺口 $\Delta_t$（Type I 集合残差、Type II 参数谱洞、Type III 极值界隙）。
   - **P0 闭环修复**：每轮新认证的充分/必要命题自动热加载为下一轮过滤器（`active_verified_filters`），使 $\Delta_{t+1}$ 真实收缩（已在跳棋树测试中实测将留出阶必要间隙从 `7 -> 4` 实时压降）。

2. **原语 2 · 连续裕量搜索 + 跨阶/代码双重经验证伪（`core/margin_hunter.py`, `core/cegar_miner.py`, `core/verifier_sandbox.py`）**
   - **反路灯效应**：领域无关 `MAPElitesMarginHunter` 在全空间与对称切片上最小化连续违背度 $\mu(x)$（$\mu < 0$ 即严格反例），摆脱人工预设子空间依赖。
   - **反小阶海市蜃楼 + 反口头虚报**：`HoldoutGate` 在未见高阶规模零容忍淘汰小阶巧合；**Stage 3.5 `ConjectureVerifierSandbox`** 在安全 AST 沙盒中对 LLM 提出的猜想直接跑全量训练/留出实测，彻底根治 v0.1 实跑中 `CONJ-0001` 式口头虚报覆盖率的问题。

3. **原语 3 · LLM 概念归纳与结构抽象（`orchestrator/prompts.py`, `workflow_runner.py`）**
   - 结合残差样本与归因显著信号（`AttributionProbe`），由前沿推理模型（Gemini 4 Neon）提出人类尚未命名的新组合不变量与普适猜想（例如 v0.1 实跑自主发明的 `bipartite_leaf_excess`），并支持显式战略放弃（`ABSTAIN`）。

4. **原语 4 · 形式化即传感器（`workflow_runner.py` Stage 5B/5C）**
   - 形式化验证不是终点质检，而是发现回路的反馈传感器：
     - **证明成功**：严格通过零 `sorry` / 零 `native_decide` / 仅标准三公理审计后，写回活理论库并剥离下一轮残差；
     - **证明失败（`unsolved_goals`）**：自动触发 **Prove-or-Disprove 分流**，并行检查卡点子目标是否“写得过强”并尝试构造反例，第一时间将错误中间引理转化为新边界信息回喂下一轮。

---

## 三、Layer 2 & Layer 3：显式下沉的插件与工程护栏

- **可选插件（`g_acg/plugins/`）**
  - `polynomial.py`：`PolyUtils`、`PolyMarginFunctions` 与分圆/$\Phi_2$-商/素数-次数障碍原语，仅通过 `DomainAdapter.extra_cegar_primitives()` 由多项式类适配器（如 `weak_bruhat_type_d.py`）挂载。
  - `kronecker_replay.py`：Track 2 Kronecker 位压缩与零 `native_decide` Lean 4 回放生成器（面向大规模精确阈值与反例见证）。
  - `program_evolver.py`：面向 Type II/III 存在谱与极值构造的 Python 构造程序进化档案库（含 AST 结构指纹去重）。
- **工程护栏（`g_acg/guardrails/`）**
  - `model_router.py`（`StaticTierRouter`）：**用确定性静态两档路由取代在线 UCB1 Bandit**——筛选/查重/机械修编译报错固定走 `flash`，概念归纳与主证明固定走 `inherit`（Gemini 4 Neon），零超参、可复现，并精确核算相对全强模型基线的加权成本节省率。
  - `lean_auditor.py`：`lake --wfail` 编译、禁用构造扫描、`#print axioms` 审计、warning/stuck-goal 解析及 `aesop`/`omega` 反平凡快检。
  - `grounding.py`：本地 Mathlib v4.35 声明检索（`MathlibSearcher`）与本地语料查重定级（`LocalCorpusSearcher`，防止重复发明 `Tier D` 经典结论）。
  - `experiment_report.py`：跨运行目录自动生成审稿人级 Markdown 实验对比表。
  - 其他轻量卫生护栏：`AttributionProbe` 互信息反目标泄漏审计、Prompt 中独立标注的 Lean 4.35 工具链避坑提示。

---

## 四、审稿人级受控实验设计（收敛版 4 支柱）

所有实验严格区分**形成性案例**（`WeakBruhat` Type $A_n/B_n$ 与 `FlagMajor`，透明说明人机协同边界）与**冻结代码全自动评测**（冻结 `g_acg/` v1.0 代码零人工干预运行）。

### 支柱 1：跨领域、跨原型基准套件

| 基准 | 原型 | 领域 | 验证目标 |
| :--- | :---: | :--- | :--- |
| **B1. Coxeter Type $D_n$** (`weak_bruhat_type_d`) | Type I | 代数组合（挂载 `polynomial` 插件） | 探测 $D_4 \dots D_8$ 的 26(a)(b)(c) 包含链与单峰/秩对称单峰阈值，检验 $B_8$ 对合反例是否为短根效应 |
| **B2. 图上跳棋可解树** (`peg_solitaire_tree`, #11) | Type I | 纯图论（零多项式插件） | 多轮动态热回写实测：Round 1 认证 `VER-0011` 后，Round 2–3 在收缩后的残差核心上挖掘新障碍/充分构造 |
| **B3. 三钩位近 Skolem 序列** (`near_skolem`, #29) | Type II | 组合设计（挂载 `program_evolver` 插件） | 检验存在谱参数洞收缩与 $m \equiv 0,1,3 \pmod 4$ 新显式构造方法发现 |
| **B4. 树独立多项式 / 低差异拉丁方** (#28 / Alavi–Erdős) | Type III | 极值组合 | 检验连续裕量搜索与构造程序进化在极值界隙问题上的泛化能力 |

### 支柱 2：4 组公平基线对照（同预算、同 Lean 4 零信任审计）
1. **Naive Frontier LLM**：直接给 Gemini 4 Neon 题目与工具自由探索（无活理论库、无留出、无裕量搜索、无传感器闭环）；
2. **Syntax Self-Play（类 CPL / SGS）**：仅在 Lean 4 语法层自博弈提出并证明命题（无 Python 经验摸底与残差剥离）；
3. **Pure Evolutionary Hunter（类 PatternBoost / OpenEvolve）**：仅跑启发式/程序搜索（无活理论库与概念抽象）；
4. **RP-ACG 1.0**：关闭 Stage 3.5、MAP-Elites、归因抽象与 Prove-or-Disprove 分流。

### 支柱 3：4 组核心消融 + 1 组工程成本消融（直接对应 `configs/ablations.json`）
不再堆砌零碎开关，直接一一对应 **4 大方法论原语**：
1. `no_peeling`：关闭原语 1（无残差剥离与已证定理动态热回写）；
2. `no_falsification`（及细粒度 `no_holdout`）：关闭原语 2 的经验过滤/留出闸刀；
3. `no_margin_search`：关闭原语 2 的连续违背度裕量与 MAP-Elites 搜索；
4. `no_sensor_feedback`：关闭原语 4 的形式化失败回喂与 Prove-or-Disprove 分流；
5. `all_strong_model`（工程成本对照）：关闭静态两档路由，全部角色均跑 `inherit`（Gemini 4 Neon），量化两档路由在同等发现率下的省算力比例。

### 支柱 4：正交可审计定量指标
1. **广义缺口收缩曲线 $\Delta_t$**（Round $1 \to T$）；
2. **分层认证定理产出（Certified Discovery Yield）**：零 `sorry` / 零 `native_decide` / 仅标准三公理，严格按 `Tier A / B / C` 计分，`Tier D` 单列不计入新发现；
3. **三正交抗幻觉指标**：`holdout_cegar_kill_rate`、`verifier_guide_reject_rate`、`lean_first_pass_rate` / `lean_audit_pass_rate`；
4. **加权档位成本与壁钟效率（Weighted Cost per Certified Theorem）**。

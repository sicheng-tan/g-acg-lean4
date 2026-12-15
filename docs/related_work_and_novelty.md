# 自动数学猜想与 AI 数学发现：相关工作调研、G-ACG 创新性评估与方法论改进方案

> **文档定位**：本文系统调研截至 **2026 年底**的自动数学猜想、进化式数学发现、形式化理论探索与自主数学研究 Agent 领域的代表性学术论文与开源代码项目，并以此为参照系，对我们提出的 **[G-ACG（RP-ACG 2.0）通用方法论](通用自动猜想与数学发现方法论_G-ACG_20261214.md)** 进行审稿人视角的严格评估：明确其**真实创新性与生态位**、逐项检验**是否切实解决了既有痛点**，并从前沿文献中汲取精华提出 **6 项具体可落地的方法论改进建议**。
>
> **日期**：2026-12-15

---

## 一、相关学术工作与开源代码项目全景调研

当前 AI for Mathematics（AI4Math）中与“自动猜想与数学发现”直接相关的工作，按技术范式可清晰划分为 **五大研究脉络**。

### 脉络 1：经典与现代启发式自动猜想 / 符号发现系统
聚焦从有限数学对象数据集上自动归纳不等式、恒等式或符号规律。

| 代表工作 / 项目 | 年份与出处 | 核心机制 | 开源代码仓库 | 核心局限 / 痛点 |
| :--- | :--- | :--- | :--- | :--- |
| **Graffiti & TxGraffiti / TxGraffiti2**（Fajtlowicz; Davila） | 1988–2025（arXiv / PyPI `txgraffiti`） | Dalmatian / Grinvin 启发式：在有限图/整数/矩阵不变量表上自动筛选紧不等式猜想（如线性规划/边界触碰筛选） | [`RandyRDavila/TxGraffiti2`](https://github.com/RandyRDavila/TxGraffiti2)<br>[`RandyRDavila/Automated-conjecturing-in-mathematics-with-TxGraffiti`](https://github.com/RandyRDavila/Automated-conjecturing-in-mathematics-with-TxGraffiti) | 停留在固定小规模数据集，**缺少迭代残差剥离**、**缺少跨阶留出与高阶对抗证伪**，且**未接入形式化证明内核**，容易产生小阶海市蜃楼或已知定理的平凡变形。 |
| **AutoGraphiX**（Caporossi & Hansen） / **Conjecturing**（Van Cleemput） | 2000–2020（*Discrete Math.* / SageMath） | AutoGraphiX 用**变邻域搜索（VNS）**优化图不变量组合以寻找极值图与反例；Conjecturing 集成于 SageMath，继承 Dalmatian 启发式 | SageMath `conjecturing` 插件 | 强耦合于图论/预设不变量表达树；产出多为孤立不等式，无法自发组织成带无限族与结构分解的理论体系。 |
| **HR**（Colton） | 2002（*Automated Theory Formation*） | 基于产生式规则自动“发明新数学概念”并形成概念-猜想-解释循环 | 早期学术原型 | 组合规则空间在复杂领域迅速爆炸，难以在现代前沿组合/代数问题上扩展。 |
| **Ramanujan Machine**（Raayoni et al.） | *Nature* 2021 | Meet-in-the-middle 与梯度优化自动发现基本数学常数的连分数恒等式猜想 | [`RamanujanMachine/RamanujanMachine`](https://github.com/RamanujanMachine/RamanujanMachine) | 高度特化于常数与连分数，不含自动证明或一般离散结构刻画能力。 |
| **Davies et al.**（DeepMind + Williamson 等） | *Nature* 2021 | 用监督神经网络预测数学不变量关系，再通过**梯度显著性归因（Saliency Attribution）**提示人类数学家发现新特征（纽结签名公式、KL 组合不变性超立方体分解） | DeepMind 公开实验 Notebook | 证明了“ML 归因可辅助概念跃迁”，但仍是高度依赖人类专家的半手工工作流，未形成自动发现-证伪-形式化闭环。 |
| **LLM-SR & LLM-SRBench** | ICLR 2025 Oral / ICML 2025 | 将方程视作带科学先验的“程序骨架”，用 LLM 进化骨架 + 数值优化拟合参数 | [`deep-symbolic-mathematics/LLM-SR`](https://github.com/deep-symbolic-mathematics/LLM-SR)<br>[`deep-symbolic-mathematics/llm-srbench`](https://github.com/deep-symbolic-mathematics/llm-srbench) | 面向连续物理/科学方程回归，不处理离散组合结构证明、必要障碍挖掘与形式化认证。 |

---

### 脉络 2：进化式与神经引导的数学构造 / 反例猎手
聚焦在巨大组合或函数空间中优化标量目标，寻找破纪录构造或击破旧猜想的极端反例。

| 代表工作 / 项目 | 年份与出处 | 核心机制 | 开源代码仓库 | 核心局限 / 痛点 |
| :--- | :--- | :--- | :--- | :--- |
| **Wagner (2021)** | arXiv:2104.14516 | 用强化学习（深度交叉熵法）直接构造图，成功击破多个图论谱猜想 | 公开教学/实验代码 | 直接搜索对象在大规模下扩展性受限；只产出孤立反例点。 |
| **FunSearch**（Romera-Paredes et al.） | *Nature* 2024 | 不直接搜数学对象，而是用 LLM + 岛屿进化**搜索“生成对象的启发式程序”**（如 Cap Set 问题、在线装箱） | [`google-deepmind/funsearch`](https://github.com/google-deepmind/funsearch) | 需要高样本评估预算；产出的是启发式代码片段，缺乏严格数学定理提炼与形式化认证。 |
| **PatternBoost**（Charton, Ellenberg, Wagner, Williamson） | 2024（arXiv:2411.00566） | **局部启发式搜索（Local） + Transformer 全局模式生成（Global）**交替循环，在极值组合与树单峰性等领域刷新多个反例与下界 | [`zawagner22/transformers_math_experiments`](https://github.com/zawagner22/transformers_math_experiments)<br>社区扩展：[`ericgramos/TreeUnimodalityPatternBoost`](https://github.com/ericgramos/TreeUnimodalityPatternBoost) | 擅长极值与孤立反例搜索，但**不构建结构定理、必要条件体系或形式化证明**；难以把反例上升为精确阈值与一般理论。 |
| **AlphaEvolve**（Google DeepMind） | 2025（DeepMind Tech Report） | 大规模 LLM 进化编程智能体 + 自动化评估器 + 岛屿演化，在矩阵乘法、接吻数与 67 个开放数学问题上刷新界限 | [`google-deepmind/alphaevolve`](https://github.com/google-deepmind/alphaevolve)<br>[`google-deepmind/alphaevolve_repository_of_problems`](https://github.com/google-deepmind/alphaevolve_repository_of_problems) | 定位为“算法与极值构造优化器”，核心输出是更优常数或单个构造，而非面向开放刻画型问题的完备理论库与零信任形式化证明。 |
| **OpenEvolve** & **ShinkaEvolve**（Sakana AI） | 2025 / ICLR 2026 | AlphaEvolve 的开源演进：OpenEvolve 完整实现 **MAP-Elites 质量-多样性 + 岛屿迁移**；ShinkaEvolve 引入**平衡父代采样 + 代码新颖性拒绝采样（Novelty Rejection Sampling）+ Bandit (UCB1) 动态模型路由**，将圆堆积等任务样本效率提升一个量级 | [`algorithmicsuperintelligence/openevolve`](https://github.com/algorithmicsuperintelligence/openevolve)<br>[`SakanaAI/ShinkaEvolve`](https://github.com/SakanaAI/ShinkaEvolve) | 同属标量目标程序进化范式；但其中的 **MAP-Elites、新颖性拒绝采样与 Bandit 模型路由** 极具借鉴价值。 |

---

### 脉络 3：形式化理论探索与 Lean 4 自博弈猜想-证明闭环
聚焦在证明助手（Isabelle / Haskell / Lean 4）内部自动生成候选命题并尝试形式化证明。

| 代表工作 / 项目 | 年份与出处 | 核心机制 | 开源代码仓库 | 核心局限 / 痛点 |
| :--- | :--- | :--- | :--- | :--- |
| **QuickSpec / HipSpec / IsaCoSy / IsaHipster**（Claessen, Johansson et al.） | 2010–2017（CADE / JAR / ITP） | 形式化**理论探索（Theory Exploration）**先驱：通过随机测试（QuickCheck）快筛候选等式 + 项重写/同余闭包去重 + 归纳证明器自动证成引理 | [`nick8325/quickspec`](https://github.com/nick8325/quickspec)<br>[`danr/hipspec`](https://github.com/danr/hipspec)<br>[`moajohansson/IsaHipster`](https://github.com/moajohansson/IsaHipster) | 局限于小型代数数据类型与等式逻辑，无法处理高阶组合枚举、复杂多参数 $q$-恒等式或跨学科表示跃迁。 |
| **STP: Self-Play LLM Theorem Provers**（Dong & Ma） | 2025（arXiv:2502.00212） | Conjecturer 与 Prover 双角色自博弈：奖励 Conjecturer 生成对当前 Prover **“勉强可证（barely provable）”** 的 Lean/Isabelle 命题，构建自动难度课程 | 论文配套实现 | 核心目标是“给 Prover 造训练数据”，而非攻克真实开放研究问题；后期研究指出其易陷入 **Reward Hacking**（生成人为绕口、无数学意义的退化命题）。 |
| **LeanConjecturer**（Onda et al.） | 2025（arXiv:2506.22005） | 基于 Mathlib 种子文件的规则上下文抽取 + LLM 生成猜想 + 用 `aesop` 剔除平凡命题 + GRPO 强化学习 | [`auto-res/LeanConjecturer`](https://github.com/auto-res/LeanConjecturer) | 仍是**语法/库驱动（Syntax-Driven）**的命题变异，缺少经验计算摸底、残差剥离与反例证伪环节。 |
| **CPL: Conjecturing-Proving Loop**（Kasaura et al.） | 2025/2026（arXiv:2509.14274） | 无参数上下文内证明学习（In-Context Proof Learning）：把已证 Lean 定理与证明循环喂回上下文，推动 LLM 生成更难新定理 | [`auto-res/ConjecturingProvingLoop`](https://github.com/auto-res/ConjecturingProvingLoop) | 同属纯符号上下文外推，没有“经验数据 $\leftrightarrow$ 理论缺口”的双向校准机制，无法系统刻画一个开放对象族。 |
| **SGS: Scaling Self-Play with Self-Guidance**（Bailey et al., Stanford） | 2026（arXiv:2604.20209） | 针对 STP 的 Reward Hacking 痛点，引入第三角色 **Guide（向导）**，对合成命题的**干净度、自然性与对目标未解问题的相关性**打分，7B 模型在 Lean 4 上超越 671B 基线 | [`LukeBailey181/sgs`](https://github.com/LukeBailey181/sgs) | 解决了自博弈“生成垃圾题”的问题，但仍聚焦于给定目标的课程合成与证明器强化，不具备大规模经验搜索、CEGAR 障碍合成或计算回放阈值认证。 |
| **Lean Disprove** | ICML 2026 | 专攻 Lean 4 内核级反例搜索与证伪项（refutation terms）合成 | [`jancio/l4s-disprove-benchmark`](https://github.com/jancio/l4s-disprove-benchmark) | 专注单命题证伪评测基准，而非与正定理构建、无穷族抬升联动的完整发现闭环。 |

---

### 脉络 4：前沿神经定理证明器与自主数学研究 Agent（2025–2026）

| 代表工作 / 项目 | 年份与机构 | 核心机制 | 核心局限 / 痛点 |
| :--- | :--- | :--- | :--- |
| **AlphaProof**（DeepMind） / **Aristotle**（Harmonic） / **Gauss**（Math Inc.） | 2024–2026 | 强化学习树搜索 / 前沿推理模型深度耦合 Lean 4 内核，攻克 IMO 金牌题及部分开放 Erdős 问题 | 擅长**给定已知陈述的证明或证伪**，不是为“在命题未知的开放刻画/分类空间中持续发现并整理成完整理论体系”而设计。 |
| **DeepSeek-Prover-V2** / **Goedel-Prover-V2** / **Seed-Prover** | 2025–2026（DeepSeek / Princeton / ByteDance） | 递归子目标分解（DeepSeek-Prover-V2）、**`extract_goal` 失败子目标脚手架合成 + 编译器自纠错**（Goedel-Prover-V2）、Mathlib 检索 + Python 执行 + 增量引理验证（Seed-Prover） | 强项在**证明工程与子目标拆解**，其工具与反馈技巧极适合直接嵌入 G-ACG 的 Stage 5（Formalizer）。 |
| **Aletheia**（Google DeepMind） | Feb 2026（arXiv:2602.10177, arXiv:2602.21201） | 基于 Gemini Deep Think 的自主科研 Agent：自然语言“生成-验证-修订”循环 + 推理期扩展律 + **Web 学术文献检索防幻觉** + **战略性承认失败（Admit Failure）**；在 FirstProof 10 题解出 6 题并产出全自主科研论文 | 依赖自然语言验证器，**缺乏全链路 Lean 4 零信任内核认证**；且仍偏向单题攻关，缺乏系统化的经验残差剥离与 CEGAR 障碍合成引擎。 |

---

### 脉络 5：开放数学评测基准（2025–2026）
- **`google-deepmind/formal-conjectures`**：零污染 Lean 4 开放猜想库（覆盖 Erdős 问题、OEIS、论文公开猜想），为形式化发现提供标准试金石；
- **FrontierMath**（Epoch AI）与 **ConjectureBench**（Bespoke Labs，约 1.5 万条开放命题映射）：推动 AI4Math 从竞赛题全面转向真实研究前沿。

---

## 二、核心定位对比：G-ACG 的真实创新性在哪里？

把上述五大脉络放到一张**「经验发现力 × 理论沉淀与形式化闭环」**的二维版图上，可以非常清楚地看到 G-ACG（RP-ACG 2.0）所占据的**独特空白生态位**：

| 维度 | 经典猜想<br>(TxGraffiti / AutoGraphiX) | 进化构造猎手<br>(PatternBoost / AlphaEvolve / ShinkaEvolve) | 语法自博弈猜想器<br>(STP / LeanConjecturer / CPL / SGS) | 自主科研 / 证明器<br>(Aletheia / Goedel-V2 / AlphaProof) | **G-ACG (RP-ACG 2.0)** |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **面向“命题未知”的开放刻画/分类** | 部分支持 | 仅单点极值 | 仅语法外推 | 弱（偏给定命题） | **核心主场（四类原型路由）** |
| **广义缺口/残差剥离驱动（防重复）** | 无 | 无 | 弱（靠难度/Guide） | 无 | **硬核状态机驱动** |
| **跨阶留出闸刀（防小 $n$ 海市蜃楼）** | 无 | 无 | 无 | 无 | **强制硬门控** |
| **全空间连续违背度反例搜索** | VNS 局部有 | **强**（单标量） | 无 | 弱 | **强（增量递推 + 裕量搜索）** |
| **从漏网间隙自动升级新必要障碍** | 无 | 无 | 无 | 临时人工/隐式 | **CEGAR 差分障碍合成** |
| **双轨零信任 Lean 4 认证（含内核回放）** | 无 | 无 | 仅概念证明轨 | 概念轨或仅自然语言 | **概念轨 + 位压缩内核回放轨** |
| **沉淀结构化活理论库（正/负/阈值/引擎）** | 无 | 无（孤立程序） | 弱（孤立引理） | 单篇论文 | **完整机器认证理论库** |

### 总结 G-ACG 的 4 项不可替代的差异化创新
1. **“经验计算驱动”而非“纯语法自博弈驱动”的 Lean 4 理论构建范式**：
   STP / LeanConjecturer / CPL / SGS 全部从 Mathlib 符号语法出发向外扩散，根本无法触及需要 $n=8$ 留出斩杀、$n=12$ 紧凑反例或 $B_8$ 对合谷底才能暴露的深层组合相变。G-ACG 把**无偏高阶经验计算、广义缺口剥离与 Lean 4 内核闭环**打通为统一状态机。
2. **用“广义理论缺口 $\Delta_t$”替代“标量目标”或“难度奖励”，从根源免疫 Reward Hacking**：
   进化系统只优化单一标量，容易停在孤立极值；自博弈系统优化“勉强可证”，容易塌缩为退化难题。G-ACG 的每一步产出都必须真实收缩 $\Delta_t$（剥离残差原子、关闭未决参数、收窄界隙或固化 No-Go 边界）。
3. **CEGAR 式漏网间隙障碍升级 + 主动不变量细化**：
   把“数学家看到反例后反推更强必要障碍（如 $P(-1)\ge 0 \to \Phi_2$-商/素数-次数障碍；覆盖边 $\to$ 秩-1 上覆度轮廓）”与“加切片/等变参数诱发自动裂项”显式工程化为领域无关算子。
4. **“概念证明轨 + 非信任求解/位压缩内核回放轨”的双轨零信任认证**：
   在严格零 `sorry`、零 `native_decide`、仅标准三公理的信任边界内，既能产出面向任意 $n$ 的无穷族结构定理（如 `GenSpiralFamily`、`FlagMajor` 代数化 Kähler 上同调），又能产出 64.5 万级全空间精确阈值认证（如 $B_5/B_7$）。

---

## 三、审稿人视角硬核检验：G-ACG 到底解决了哪些痛点，还有哪些没解决？

为了避免自说自话，我们对前人工作与 RP-ACG 1.0 暴露出的 **10 大核心痛点** 做逐项诚实核查：

| # | 行业 / 前代核心痛点 | G-ACG 2.0 现状评级 | 审稿人视角的诚实分析 |
| :-: | :--- | :---: | :--- |
| 1 | **小阶巧合 / 海市蜃楼伪猜想**（TxGraffiti 痛点） | **已解决** | 严格跨阶留出闸刀 $\mathcal{D}_{\text{hold}}$ + 增量递推扩容，已在 $n=8$ 实战验证瞬间拦截 135 例伪等价猜想。 |
| 2 | **手工子空间坍缩导致的“路灯效应”**（RP-ACG 1.0 痛点） | **已解决** | 增量递推 + 全空间连续违背度裕量搜索 $\mu(x)$ 理论上可直接命中 $B_6$ 与 $B_8$ 对合反例，不再依赖人工猜中移位杨格。 |
| 3 | **孤立散点反例/极值无法沉淀为理论体系**（PatternBoost/AlphaEvolve 痛点） | **已解决** | 活理论库 $\mathcal{T}_t$ + 局部纤维剥离 + 符号升维 + 通用引擎沉淀，已在 `weak-bruhat-lean4`（39k 行）形成完整正/负/阈值体系。 |
| 4 | **自然语言科研幻觉 & 计算验证信任膨胀**（Aletheia / `native_decide` 痛点） | **已解决** | 双轨 Lean 4 内核认证 + 全库 `Lean.collectAxioms` 审计，零信任边界经过 9,864 条声明实测。 |
| 5 | **强领域耦合、难以跨问题原型迁移**（RP-ACG 1.0 痛点） | **架构已解决，待外部实证** | 4 接口 Domain Adapter + 四类原型路由在设计上已解耦，但**目前只有 Type A/B 与 FlagMajor 实战，尚未在非排列基准（图论/设计/多胞形）上跑出冻结代码消融数据**——这是论文最大实证缺口。 |
| 6 | **单目标裕量搜索易陷入同质局部最优** | **仅部分缓解** | Stage 4 目前只设计了单目标模拟退火/禁忌搜索；对比 **OpenEvolve / ShinkaEvolve（MAP-Elites + 新颖性拒绝采样）** 与 **PatternBoost（局部搜索+全局学习）**，缺少多样性维持与“进化构造程序”能力。 |
| 7 | **重复造轮子 / 不慎把已有经典定理当新发现** | **尚未机制化** | 目前靠人工在文档里写 Tier A–D 声明，系统架构内**还没有强制性的文献检索 + Mathlib 查重门控**（落后于 Aletheia 与 Seed-Prover）。 |
| 8 | **证明死胡同算力浪费 & 细粒度子目标反馈不足** | **仅部分缓解** | 虽然提出了“证明失败反哺”，但缺乏 **Aletheia 的显式战略放弃（Admit Failure）** 与 **Goedel-Prover-V2 的 `extract_goal` 失败子目标自动抽离 + 双向证伪**。 |
| 9 | **重模型单点调用成本过高** | **未优化** | 若所有阶段都调最重的推理模型（如 Gemini 4 Neon High），在大规模消融与多课题跑测时性价比偏低，缺少 **ShinkaEvolve 式的 Bandit 多档位模型路由**。 |
| 10 | **从零发明全新数学概念 / 原创表示** | **开放前沿（未解决）** | Stage 3-C 的停滞触发表示跃迁擅长“检索并桥接已有数学表示”，但对文献从未出现过的全新概念/不变量发明，仍缺少数据归因到符号定义的桥梁。 |

---

## 四、吸收 2025–2026 前沿精华：G-ACG 的 6 项高价值方法论改进方案

针对上面第 6–10 项“未完全解决的痛点”，吸收 **ShinkaEvolve、PatternBoost、SGS、Aletheia、Goedel-Prover-V2、Lean Disprove、Davies et al.** 的最强模块，提出 **6 项直接可落进原型系统的具体升级**：

### 改进 1：将 Stage 4 裕量猎手升级为「MAP-Elites 质量-多样性 + 双层进化（对象 + 构造程序）」
- **借鉴来源**：OpenEvolve / ShinkaEvolve（MAP-Elites + 新颖性拒绝采样）、PatternBoost、FunSearch / AlphaEvolve。
- **具体改法**：
  1. **质量-多样性档案库（MAP-Elites）**：不再只保留全局最优的 1 个 $\min \mu(x)$，而是按 2–3 个结构行为特征（如规模、对称类、不可约性/密度）划格保存每格最优样本，防止搜索反复掉进同一类平凡变体；
  2. **双层进化切换**：
     - 对 Type I（刻画/反例）：直接对对象做裕量搜索 + 轻量全局模型学习高违背度结构模式（PatternBoost 风格）；
     - 对 Type II/III（大尺度存在构造 / 极值下界，如 $n=100$ 的低差异拉丁方或 Skolem 序列）：切换为**进化“生成对象的 Python 构造程序”**（FunSearch / AlphaEvolve 风格），并引入**代码/结构新颖性拒绝采样**避免重复试错。

### 改进 2：新增强制「文献与 Mathlib 查重定级门控（Novelty & Grounding Gate）」
- **借鉴来源**：Aletheia（Web 文献检索核验）、Seed-Prover（Mathlib 检索）。
- **具体改法**：
  - 在 Stage 1 摸底与 Stage 3 产出候选猜想/定理时，自动执行两项检索：
    1. **Mathlib 检索**：检查是否已有等价定义/引理可直接复用（省掉大量重复形式化）；
    2. **文献查重与四级自动标定**：结合 Web/语料检索自动给每条产出打标 `Tier A（新结构/新阈值）`、`Tier B（No-Go）`、`Tier C（改进见证）`、`Tier D（已知基线复现）`——把此前人工维护的学术严谨性机制化，彻底杜绝 AI“重新发明已知定理”。

### 改进 3：引入「Guide 价值评分器 + 显式战略放弃（Strategic Abstention）」
- **借鉴来源**：SGS（Stanford 2026，三角色 Guide 防退化）、LeanConjecturer（`aesop` 过滤平凡题）、Aletheia（战略性承认失败）。
- **具体改法**：
  - 在 Inducer 输出候选命题进入 Formalizer 之前，插入轻量 **Guide 评分门控**：
    1. **反平凡快检**：在 Lean 中先跑 3 秒 `aesop / simp / decide / omega`，被秒解的平凡推论直接降级或丢弃；
    2. **描述长度与相关性评分**：优先挑选**表述简洁（低 MDL）、能推动核心未解目标**的命题，拒绝人为拼接的复杂噪音；
  - 赋予 Formalizer 与 Representation Scout 显式的 **`ABSTAIN(reason, blocking_lemma)`** 退出动作：当检测到当前路线超预算无进展时，主动优雅终止并提交阻塞诊断，而不是消耗数十轮无效重试。

### 改进 4：深化 Stage 5 失败反哺——接入「`extract_goal` 失败子目标 + 双向证伪（Prove-or-Disprove Split）」
- **借鉴来源**：Goedel-Prover-V2（`extract_goal` 脚手架）、Lean Disprove（ICML 2026）。
- **具体改法**：
  - 当 Formalizer 证明主定理 $T$ 失败时，不再只把整段报错丢回上下文，而是用 Lean 4 的 **`extract_goal` 自动抽出最内层的未闭环子目标引理 $L_{\text{stuck}}$**；
  - 将 $L_{\text{stuck}}$ **并行分发给两条支线**：
    - 支线 1（子目标强攻）：专门攻克或分解 $L_{\text{stuck}}$；
    - 支线 2（局部红队证伪）：直接对 $L_{\text{stuck}}$ 跑小阶枚举 / 裕量搜索 / Lean Disprove——在数学发现实战中，大量证明卡壳本质是因为**中间引理写得过强而本身为假**，双向证伪可在几秒内纠偏！

### 改进 5：利用「多档位模型路由（Tiered / Bandit Model Routing）」重构性价比
- **借鉴来源**：ShinkaEvolve（UCB1 Bandit 模型路由）+ Antigravity 多 tier 原生支持（`flash_lite` / `flash` / `pro` / `inherit`）。
- **具体改法**：
  - 在 `run_workflow` 与 SDK 编排器中按认知负荷分级调度模型：
    - **轻量层（`flash` / `flash_lite`）**：脚本报错修复、样本表格式化、平凡引理清洗、Lean 语法/linter 修正；
    - **重思考层（`inherit` = Gemini 4 Neon High）**：最小不可约核结构剖析、不变量切片设计、CEGAR 差分机理提炼、停滞期跨界表示跃迁、困难主定理证明架构设计；
  - 长期运行中用 Bandit 统计各角色不同档位的“单位预算缺口收缩效率”，自动把算力集中在真正产生数学突破的节点。

### 改进 6：面向“概念发明瓶颈”的「归因引导特征发现（Attribution-Guided Feature Synthesis）」
- **借鉴来源**：Davies et al.（*Nature* 2021，显著性归因发现新不变量）。
- **具体改法**：
  - 当 Stage 3-B 的预设 CEGAR 基元库无法切分漏网间隙 $\mathcal{G}_t$ 与目标 $\mathcal{P}$ 时，启动一层**数据归因探针**：
    1. 将对象编码为高维原始结构张量（如逆序矩阵、邻接矩阵、局部 $k$-邻域子图谱、Hasse 图局部 motif 计数）；
    2. 训练轻量可解释模型（L1 稀疏逻辑回归 / 浅层决策树 / GBDT + SHAP 归因）区分 $\mathcal{G}_t$ 与 $\mathcal{P}$；
    3. 将 Top-$k$ 高归因原始局部模式直接可视化并交给 Gemini 4 Neon（Inducer），让其把统计显著的原始模式**提炼为人类可读、可形式化的新组合定义**，再写回 CEGAR 基元库——这是打通“从数据异常到原创数学概念”最现实的工程阶梯。

---

## 五、总结：升级后的 G-ACG 2.5 完整能力闭环与论文叙事建议

融合上述 6 项改进后，G-ACG 形成了一套在 2026 年 AI4Math 版图中**既有极高理论辨识度、又具备强工程落地性**的方法论：

1. **学术叙事定位（清晰区别于 2025–2026 全部热门工作）**：
   - 相比 **AlphaEvolve / PatternBoost / ShinkaEvolve**：我们不止寻找孤立极值构造，而是构建**可认证、无冗余、包含正定理/必要条件/No-Go/精确阈值的完整数学理论库**；
   - 相比 **STP / LeanConjecturer / CPL / SGS**：我们不止做纯语法自博弈，而是将**经验计算摸底、广义缺口剥离、全空间裕量反例搜索、CEGAR 障碍升级**与 Lean 4 双轨认证深度融合；
   - 相比 **Aletheia**：我们提供**零 `sorry`、零 `native_decide`、全库公理可审计的强形式化保证**，并专门攻克多层次开放刻画问题。
2. **当下最紧迫的实证补缺**：
   - 如第三节审稿人检验第 5 条指出，方法论本身已非常扎实，当前**最值钱的一步不是继续堆砌概念名词，而是用冻结的 `Frontier/g_acg/` 路径 A 原型，在至少 2–3 个非排列/跨原型独立留出问题（如 Type $D_n$ + 跳棋可解树 #11 + 近 Skolem #29）上跑出端到端定量数据与 6 组消融曲线**——一旦这组跨领域受控实验跑出来，整套方法论无论作为长期科研引擎还是顶会方法论论文，都将具备极强的说服力。

# 独立审查报告：Pauli 坐标、式 (3.2) 与平方伴随

审查日期：2026-11-07。状态：最终版本独立审查完成；本批限定范围内无未修复的已确认错误。整个第三章尚未完成，一项额外消费者检查因定义展开超时未完成，详见下文。

## 版本与独立性

审查者未参与写作，使用隔离上下文开展审查，没有递归委派；未读取作者对话、其他 agent 对话、工作笔记或自评。审查材料为原始/最终源码、原始论文、固定依赖、项目规则、指定交付文档和原始验收记录。最终 `PLAN.md`、`FORMALIZATION.md`、`STATUS.md` 作为待审交付文档阅读，其中的作者结论不作为验证依据。

- 原始项目：`/private/tmp/char2theta-pauli-coordinates-20261107/original`。
- 最终项目：`/Users/zheli/科研/AI4MATH/Char2Theta`。
- 原始 `Heisenberg.lean` SHA-256：`f1bbd5505b4518a4a00218f6177080fc8e6de225395650657e4b30558ec867f4`。
- 初审数学文件 SHA-256：`ff6ecb5fed9f9b013af7adaf1b6752d5cd90726cd0949164b22f79dbc206999a`。
- 最终数学文件 SHA-256：`9c1237118ccd10d9336df1584bd9534035ce87d6ef06119197b6c64c2b977f8b`。
- 最终 `README.md` SHA-256：`8d57652dc3086d448c8111c252897a31dbafcd22594b5ce10ae3b502b7303e35`。
- 最终 `docs/tasks/pauli-coordinates/VERIFICATION.json` SHA-256：`a76db550be42464d1e8121e9ff39770d5b2b954f2234a03b6d6b8f665ab35d25`。
- Lean：`v4.32.0`；mathlib：`81a5d257c8e410db227a6665ed08f64fea08e997`。

同时审查 `README.md`、`harness/tasks.json`、`harness/tasks/pauli-coordinates.json` 和 `docs/tasks/pauli-coordinates/{PLAN,FORMALIZATION,STATUS,VERIFICATION}`。逐项重算了 `VERIFICATION.json` 所列七个交付文件的 SHA-256，全部匹配；上述数学文件和修正后的 README 也与最终外部快照中的原始副本逐字节相同。

## 范围与总体结论

审查了 `Char2Theta/Section3/Heisenberg.lean` 新增的 45 个 theorem 和 27 个定义，以及它们依赖的原商群、原字符、原格表示、标准 Pauli 表示、实际 `tauL`、积分 metaplectic 投影、下长根算子和相关 mathlib 接口。45 个 theorem 与任务清单的 45 个 target、45 个可编辑证明项完全对应。

原始论文以 `docs/Char2Theta.pdf` 第 6–9 页为依据，重点为 §3.1、式 (3.2)、引理 3.1 及其后长根算子段落；后续各节用于界定完成范围。第 6–9 页均进行了图像核对，第 6 页由原 PDF 独立渲染，文本抽取仅用于交叉核查。

在本批实现范围内，未发现数学错误、错误标量或符号、替换实际群/算子、循环论证或偷加实质假设。最终定义和证明适用于一般有限 dyadic 扩张，没有把分歧时非约化的 `R=𝒪/(2)` 当成剩余域。新增内容沿用原记号和注释风格；mathlib 的对偶、对偶基、群商、理想商及 DVR 赋值复用适当。

这一结论不表示整个第三章完成。实际完成的是标准 Pauli 同构、式 (3.2)、原格作用相容性、实际 Weil 协变/正规化、模二标签作用、实际像上的满射和以实际 level-two 像描述的核，以及引理 3.1 和对应长根公式。`P_J` 的完整识别、奇偶标量、中心、群阶/核秩及后续限制分解仍待证明；最终文档和任务清单已明确说明。

## 实质数学核对

1. **原字符和二元配对**（`Heisenberg.lean:755` 起）。`binaryCharacter` 由原 `characterModTwo` 构造；其符号等于 `ψ(2a)`。非退化性来自原导子条件，未另行假设。`binaryLattice_finrank` 给出 `dn` 个二元坐标，未混淆剩余次数 `f` 与总次数 `d`。
2. **Pauli 同构和中心修正**（`:874`、`:1036`）。原标签 `(u,v)` 对应标准平移/调制标签 `(v,u)` 的原基/对偶基坐标，中心相位为 `ψ(t+u·v)`。这把交替群法转成现有 Pauli cocycle `2u·v′`，并与原作用 `ψ(t+2u·y−u·v)φ(y−v)` 相容。映射依次通过原来的两个实际商，保留字面的四次单位根，双射性来自核分析和已有阶数定理。
3. **式 (3.2) 及原表示**（`:1040`、`:1122`、`:1176`）。有限平移保留减法约定，调制保留原字符符号。交换关系、有限函数重编号和 `latticePauliEquiv_intertwines` 将新坐标连接到原格空间、原 Schrödinger 表示和现有标准 Pauli 矩阵表示，不只给出抽象群同构。
4. **实际 Weil 作用与像**（`:1266`、`:1302`、`:1320`、`:1370`、`:1422`）。辛作用由原作用通过两个实际商下降。协变使用原 `tauL`；标签作用是原积分辛投影模二约化。表示核检测借助原 Pauli 作用的忠实性，使投影下降到实际算子像。满射性复用完整积分辛约化和实际 metaplectic 投影的满射性。
5. **平方伴随与原文引理 3.1**（`:1497` 起，主结论 `:1613`）。平方是 Frobenius 的二元线性映射，伴随为 `B⁻¹ ∘ (Frob₂)ᵛ ∘ B`，其中 `B(a)(x)=λ(ax)`。规格恰为 `λ(T(a)x)=λ(ax²)`。其像等于平方核的正交补由 mathlib 对偶映射像定理给出；理想层始终是原整数环极大理想幂在实际商环中的像。
6. **边界条件**（`:1551`、`:1575`、`:1595`）。理想层成员公式和正交公式显式要求 `s≤e`，避免自然数减法截断错误。平方零理想指数为 `⌈e/2⌉`，伴随像指数为 `⌊e/2⌋`；赋值 `⊤` 的零元情形单独处理。Pauli/坐标结论不需要 `n>0`。
7. **上下长根的标量和符号**（`:1632`、`:1660`、`:1701`）。上长根参数 `2a` 给出 `Z_{T(a)}`。下长根先沿原傅里叶约定得到参数 `−2a` 的 `X_{T(a)}`，最终新增推论通过 `a↦−a` 和特征二得到字面参数 `2a`，没有遗漏附加标量。

## 发现、修复与剩余范围

### 已确认问题：已修复

**D1（低严重性，文档引用错误，已关闭）**

- 位置：最终 `README.md:49` 的模块覆盖表。
- 初始证据：该行把引理 3.1 归入 §3.2；原 PDF 第 7 页的引理及根算子说明位于 §3.2 标题之前，仍属 §3.1。
- 影响：误导读者定位原文及判断覆盖范围。
- 建议与实际修正：改为“第三章 §3.1（含引理 3.1）及 §3.2 的部分像结构”。已重新核对该行、`:173–177` 的覆盖说明、文件哈希及最终冻结副本，修正准确。

没有其他已确认且未修复的数学或文档错误；没有需要列出的高/中严重性发现。

### 可选改善：已落实

- 初审的未用有限维 section 参数和未用 `Pi.single_apply` 清理已落实。最终 `:1245`、`:1264`、`:1300` 局部省略无用参数，`:1694`、`:1698` 删除未用 simp 项；这没有弱化数学结论。最终构建记录没有该文件的新 linter 警告。
- 模块导读 `:6–24` 已补充坐标、协变、像投影、平方伴随入口和未完成范围，保持原叙述风格。

### 已确认的范围限制

`Heisenberg.lean:1447–1462` 中的 `latticeWeilLevelTwoImage` 是原约化核在原 `tauL` 下的实际像；`latticeWeilReduction_exact` 识别它为下降映射的核。尚无它等于原文显式 `P_J` 的定理。

因此原文 Theorem 3.2 的完整 `P_J`/标量/阶数、Theorem 3.3 的具体核及中心、Corollary 3.4、Theorem 3.5 和 §3.3 后续结论不在本批已完成范围。`README.md:177`、`STATUS.md:7` 及任务 `chapter3-level-two-image` 已如实标记。若最终目标是整个第三章，这些仍是待办；不能以当前正合性替代它们。

### 未验证疑虑

没有新发现的未验证数学反例或可疑假设。下述额外消费者检查未完成属于验证限制，不据此断言候选代码错误，也不将该项计为通过。

## 独立执行的检查

以下操作由 reviewer 亲自执行，未修改实际项目或 `.lake`，未提交或推送。

1. **差异和原内容保持**：原始 `set_option autoImplicit` 至 `end FullPauliAction` 的整个既有声明区域与最终文件逐字节相同。`Audit.lean`、工具链、依赖锁、项目规则、`scripts/check.sh`、`scripts/harness.py`、`harness/Inspect.lean` 与原始版本一致。最终数学源码未发现 `sorry`、`admit`、自定义 `axiom` 或 `unsafe`。
2. **初审源码直接编译**：在初审候选根目录运行 `lake env lean Char2Theta/Section3/Heisenberg.lean`，退出码 0；当时有四条已于最终版本清理的 linter 警告。未把初版结果冒充最终源码直接重编译结果。
3. **最终消费者**：在最终实际项目根目录运行 `/Users/zheli/.elan/bin/lake env lean /private/tmp/char2theta-pauli-coordinates-20261107/ReviewConsumer.lean`，退出码 0，日志为空。六项消费者分别验证零秩同构可用、平方伴随规格的唯一性、`e=1` 时伴随满射、偶数分歧的像指数、奇数分歧的平方核指数，以及使用原 `tauL` 的协变接口。只在外部测试中修正 noncomputable 设置、定向 ext 和理想 `1=⊤` 简化，没有调整交付源码或假设。
4. **最终传递公理检查**：同样在实际项目根目录运行 `lake env lean /private/tmp/char2theta-pauli-coordinates-20261107/ReviewAxioms.lean`，退出码 0。对全部 72 个新增声明逐个 `#print axioms`，72 条记录的公理并集严格为 `propext`、`Classical.choice`、`Quot.sound`；未出现 `sorryAx` 或自定义公理。另打印五个主要入口的完整签名，核对其实际对象和假设。
5. **额外消费者的限制**：尝试在外部证明新约化核与既有 `metaplecticKlevel ... 2` 的成员条件等价。定向改写后仍在定义相等检查触发 `maxHeartbeats=1600000` 超时，因此隔离为 `ReviewConsumerWithLevelTwoAttempt.lean`，保留 `review-level-two-attempt.log`，不计入六项成功消费者。原始两个定义及相关积分投影接口已人工核对，但没有声称此额外 Lean 推导已通过。

独立检查的原执行目录为 `/private/tmp/char2theta-pauli-coordinates-20261107/`。交付归档位置约定为 `/Users/zheli/科研/AI4MATH/review/char2theta_pauli_coordinates_20261107/independent-review/`，由主 agent 原样复制本报告、上述脚本和日志；本 reviewer 未自行写入该目录。

脚本/日志版本：

| 文件 | SHA-256 |
|---|---|
| `ReviewConsumer.lean` | `da16823f789e9282bb2e29e99af7ed6a18e6b12db903419a9b6ec1c72be01d6b` |
| `ReviewAxioms.lean` | `e7dcfb067c91e99eb5941521db82d438db2ce60ec17a6a80a08ba77ce1b7c972` |
| `review-axioms.log` | `0a9b9fdf927984e0b43ef0851898bb45d3466da9aab17f52c5d3c60a73b97c86` |

## 核读的外部验收证据

完整 harness 由主 agent 调用外部可信 checker；reviewer 核读其原始产物，没有把它说成自己重跑的全项目验收。

最终记录：`/Users/zheli/科研/AI4MATH/review/char2theta_pauli_coordinates_20261107/trusted-delivery/runs/20261107-031014-1d714ee8/result.json`。

其 SHA-256 已独立重算为 `14e26512135ac48ad87abff00538fdff9a51f48904883468cbe2c6075cfed057`。原始结果为 `VERIFIED`；`inspect-imports`、`build`、`inspect-environment`、`audit` 全部退出码 0 且无超时。进一步核查了：

- 原始导入日志含 17 个项目源文件；最终环境日志含 45 个目标声明，其完整序列化类型与最终 `baseline.json` 中冻结的 45 项逐项相同。
- `03-audit.log` 明确记录审计 2565 个项目声明，包括 private/generated 声明，只允许上述三项标准公理。
- 最终 README 和数学源码与外部冻结副本完全相同；`VERIFICATION.json` 的阶段数组与原始 `result.json` 完全相同，所有所列交付哈希匹配实际文件。
- `checker.py`、`Inspect.lean`、`Audit.lean` 在 baseline-1、baseline-2、baseline-3、trusted-delivery 四个快照中分别逐字节一致。
- 核读的 baseline-1 和 baseline-2 原始记录均为完整 `VERIFIED`；baseline-3 的 `20261107-030208-8782b8c3` 仅为契约 `STAGE_PASSED`。报告没有把这一单阶段结果称为完整验收。

`VERIFICATION.json` 的 LSP 状态是主执行方记录；reviewer 没有重新建立 LSP 会话，独立诊断采用上述 `lake env lean`。本报告的数学和公理结论不依赖 LSP 清理阶段的说明。

## 验证边界与交付结论

审查覆盖新增结果及其相关依赖接口，没有重审整个既有项目、重新构建全部 mathlib，或重新验证 Lean 内核；固定依赖缓存与 Lean 标准公理是信任边界。二元基使用经典选择，不提供可执行坐标选择算法。六项成功消费者和全部新增声明公理检查、人工数学核对、最终原始全量验收分别提供不同证据；任何一项都没有被夸大为对所有数学内容的机械判定。

本批限定范围可按最终版本交付；已确认的引用错误已修复并复核，无未修复的确认问题。后续第三章目标及额外消费者的超时限制如上保留，不宣称第三章全部完成。

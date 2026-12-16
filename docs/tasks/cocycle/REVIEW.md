# 独立审查：式 (2.6) 的 cocycle 与复系数二上同调类

日期：2026-11-07。审查者为未参与起草、未继承主对话的独立 reviewer；仅接收客观任务、原始／候选／交付文件及验证资料，未递归委派，也未修改数学源码或配置。

## 版本与范围

原项目快照：`/private/tmp/char2theta-cocycle-20261107/original`。候选位于同目录的 `candidate`，实际交付项目为 `/Users/zheli/科研/AI4MATH/Char2Theta`。已逐字及按 SHA-256 比较八项交付文件；实际项目与已审候选完全一致，结果保存为 `reviewer-delivered-files.json`。

核心源码 `Char2Theta/Section2/Cocycle.lean` 的 SHA-256 为 `0dbfe3dfbb367d03c669a208a84624a81a6f0f5169b229b106016aefe38a3ef6`。入口、README、任务清单和任务记录的具体版本以该比较记录为准。原文 `docs/Char2Theta.pdf` 的 SHA-256 为 `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。

最终复核另覆盖 `docs/tasks/cocycle/VERIFICATION.json` 及其指向的原始完整验收日志。该验证文件 SHA-256 为 `1977cda5d980f27e917be6c8a0fdeefa5bd9b9b027b4dcfedfc8a4cab8a1411f`。

审查完整新增模块（273 行）、根入口改动、README 本次新增／修改内容、`harness/tasks.json`、`harness/tasks/cocycle.json` 和 `docs/tasks/cocycle/{PLAN,FORMALIZATION,STATUS}.md`。对照原文第 3 页的域、商环及正秩约定，第 5 页式 (2.6)，第 6 页命题 2.4 及随后末段；阅读所依赖的现有扩张／交换子接口和本地锁定 mathlib 的扩张、低阶上同调、平凡表示及 ULift 模结构定义。

## 实质审查

| 位置 | 核对内容与结果 |
|---|---|
| `Cocycle.lean:185–200` | `levelFourGroupExtension` 的中间群仍为原 `levelFourExtension`；两箭头定义上就是 `levelFourCentralSign` 和 `levelFourReduction`，由既有 `equation_2_6` 填充正合性。未换成另一抽象扩张。基群展开为 `Matrix.symplecticGroup (Fin n) (Integers F ⧸ Ideal.span {(4 : Integers F)})`，与原文 `Sp₂ₙ(𝒪/4𝒪)` 一致。 |
| `Cocycle.lean:28–55, 195–220` | 集合截面右乘其单位元值的逆，仍是原投影的右逆，并满足 `s(1)=1`。因子集通过原核嵌入唯一确定，满足 `j(α(g,h))s(gh)=s(g)s(h)`；两项归一化及 2-cocycle 恒等式均已证明。恒等式中因子的排列与 mathlib 低阶微分约定一致。 |
| `Cocycle.lean:95–153, 243–249` | 过渡函数定义为 `j(b(g))=s(g)t(g)⁻¹`，故 `α_s(g,h)=b(g)b(h)b(gh)⁻¹α_t(g,h)`。送入 `H2π_eq_iff` 时证明的正是 `α_s/α_t=δb`；没有把过渡函数或 coboundary 的方向倒置。结论允许任意集合截面，不仅限于归一化截面。 |
| `Cocycle.lean:128–138, 223–240` | 使用 mathlib 的实际 `cocycles₂`、`H2π` 和 `H2`。系数为 `Additive (ULift ℂˣ)` 上的平凡群作用，基环为 `ULift ℤ`；它是原乘法群的整数模编码，不是复数加法群或复向量空间。系数同态是通常的 μ₂ 包含后接 `ULift.up`。消费端以定义相等验证群作用恒等、整数作用对应整数次幂及 cocycle 的逐点包含公式。 |
| `Cocycle.lean:156–169, 252–269` | 零类经 mathlib 定理给出复系数 1-cochain；平凡作用下其 coboundary 在交换的基群元素上对称。系数包含单射使原 μ₂ 因子集对称，中心性再迫使对应提升交换。这与既有中心负符号交换子及 μ₂ 中 `−1≠1` 矛盾。因此确实证明了复系数类非零，未仅从 μ₂ 扩张不分裂作无效推断。 |
| `Cocycle.lean:179–182, 252` | 保留有限 dyadic 扩张、相容范数／Borel 接口、原导子条件及 `0<n`；后者正是原文第 3 页的 `n≥1`。没有增加非分歧、特殊剩余域、额外交换子存在性或不分裂假设。 |
| 根入口、README 第二章覆盖段及任务文档 | 新接口与已有依赖链衔接，记号和中文模块导读／英文声明注释风格保持一致。覆盖说明准确区分集合截面、μ₂ 因子集、复系数类和非零性，明示经典选择及非可执行构造的边界。通用辅助定理各有后续用途，未发现影响可读性或严谨性的重复。 |

mathlib 复用包括 `GroupExtension`、`Section`、选取截面和核像引理、`Rep.trivial`、`cocycles₂`、`H2π_eq_iff`、`H2π_eq_zero_iff` 及 ULift 标准结构。本轮自建部分是将原实际扩张接入这些接口所需的中心因子集与交换子论证，未重新定义替代上同调对象。

## 发现及结论

- 确认错误：无；未发现阻断、高、中或低严重性问题。
- 未验证的具体数学疑虑：无。
- 可选改善：没有必须列出的建议；未为填充报告而提出纯偏好的改写。

总体结论：本次独立审查通过；没有待修复的确认问题或未解决的具体数学疑虑。本轮目标在原文和现有项目上下文中得到完整表达与证明。无需数学或文档修正，因而没有修订后的二次问题清单。交付版复核包含文件一致性检查和下述独立消费端验证。

## 机械验证与证据

1. 已直接读取外部冻结证明基线 `baseline-5/runs/20261107-005838-9c126523/result.json` 及公理日志。完整检查状态为 `VERIFIED`，包括陈述／定义契约、导入覆盖、构建、目标环境及公理审计。将其与最终 `trusted-delivery/baseline.json` 比较，十五项目标类型完全相同；未将新基线的创建成功当作验收通过。
2. 已读取实际交付路径的原始完整结果：`/Users/zheli/科研/AI4MATH/review/char2theta_cocycle_20261107/trusted-delivery/runs/20261107-010339-b9d8e5f5/result.json`。状态为 `VERIFIED`，所有记录阶段退出码均为 0，未超时；结果文件 SHA-256 为 `afeaa580d042930ae2d61b5fcb3d68bcc6237f0ca5c6353f7cb1266121126697`，与交付验证文件一致。构建日志记录成功完成 3820 个 jobs，存在既有模块的 linter 警告，未见新增 `Cocycle.lean` 警告。
3. 最终 `03-audit.log` 明确记录审计 2327 个项目声明（含私有与生成声明），仅允许 `propext`、`Classical.choice`、`Quot.sound`，没有 `sorryAx` 或自定义公理。已比较外部 checker、Inspect 和 Audit 与原项目版本完全相同；Lean 4.32.0、锁定 mathlib 提交、原有数学源码、工具链及依赖锁也未变。
4. reviewer 独立编写并分别在候选和实际交付根目录运行 `/Users/zheli/.elan/bin/lake env lean /private/tmp/char2theta-cocycle-20261107/ReviewConsumer.lean`，均以退出码 0 完成。该文件从 `import Char2Theta` 消费接口，验证显式展开的目标群和整数模系数下存在 `H2π c≠0`，并验证原箭头、归一化、平凡作用、整数次幂作用和逐点系数包含。最后打印五项实际终点定理的公理依赖及非零定理的完整参数类型，结果与上述审查一致。独立消费端日志为 `reviewer-consumer-candidate.log` 和 `reviewer-consumer-delivered.log`，均位于 `/private/tmp/char2theta-cocycle-20261107/`。
5. reviewer 当前会话未提供 Lean LSP MCP 工具，因此独立验证明确降级为锁定源码阅读及项目根目录下的 `lake env lean`；没有把他人的 LSP 状态当作独立类型检查。全量 harness 的结果来自上述已核对的外部日志，reviewer 未额外重复全量构建。

核心源码及八项交付文件在最终证据复核后再次校验，版本未变化。

## 验证边界

独立语义审查针对本轮新增内容及其直接数学上下文，不等同于重新逐行人工证明全部既有局部分析和 metaplectic 理论。已阅读所依赖的关键扩张、中心性和交换子接口，其传递公理由项目全量审计覆盖。构建复用了现有固定依赖缓存，未从零重建全部 mathlib。未尝试计算可执行截面或具体数值 cocycle；代码和交付文档均未作此承诺。既有 README 中本轮未触及的历史覆盖表不属于此次全篇重新审计。

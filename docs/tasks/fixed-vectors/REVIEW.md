# 独立审查报告：第二章命题 2.3 与 2.4

## 版本、范围与总体结论

审查日期：2026-11-07。审查者以隔离上下文独立工作，未参与起草，未继续委派，未修改项目源码。采用项目 `char2theta-proof` 的只读 Lean 审查流程；原文 PDF 已提取文本并查看相关页的渲染图。

最终项目根目录：`/Users/zheli/科研/AI4MATH/Char2Theta`。
最终主文件：`Char2Theta/Section2/FixedVectors.lean`，459 行，SHA-256：
`9c3f79ccdd9c411a68e7bd0e59350cbcc1041934860036df7bd94428477a7433`。

原文依据为 `docs/Char2Theta.pdf` 第 3、5、6 页，原始工程依据为持久证据目录中的 `original/`。审查范围覆盖十一项新增定理及其直接依赖的定义、根作用、Fourier 公式、积分投影和有限正合列；同时核对总入口、README、任务清单、PLAN、STATUS、FORMALIZATION、VERIFICATION 及教学文件原样迁移。未把原工程所有基础定理重新作逐行数学审查。

**总体结论：最终版本通过本次独立审查。未发现尚未修复的确认错误、遗漏假设、循环证明或对象替换。** 命题 2.3 与命题 2.4 的两项结论忠实于原文，并可从 `import Char2Theta` 使用。审查中发现的一项低严重性文档不一致已修复并复核。后续群上同调与 cocycle 表述不计为本次已形式化内容。

## 按严重性列出的发现与复核

### 已修复的确认问题：P3，README 导入链陈旧

- **位置：** README 第 29–30 行及第 49 行。
- **证据：** 中间文档已新增 `FixedVectors` 模块，但两处仍将局部依赖链终点写作 `Section2.LevelFour`；实际总入口已导入 `Section2.FixedVectors`。
- **影响：** 模块阅读路径与实际入口不一致，可能误导后续用户定位新定理。
- **建议：** 两处同时更新为 `Section2.FixedVectors`。
- **最终复核：** 已按建议更新；总入口、模块表、完整依赖链与新模块导言一致。最终 README SHA-256 为 `6906fa7fdf0f699b3be0ffaeb87e40dcf3e59de19726506c5d4b96e485610c05`。

严重或中等严重性确认问题：无。未解决的数学疑虑：无。没有为凑审查条目而增加可选风格修改。

## 数学与形式化核对

### 命题 2.3：原空间中的固定向量

`FixedVectors.lean:18–21` 沿用有限扩张 `F/ℚ₂`、相容范数及 Borel 结构。原 `HasConductorFour` 表示整数环的完整消去子恰为 `4𝒪`，不是 `ker ψ = 4𝒪`。既有上下文已从该条件推出光滑性，故没有遗漏原文的光滑特征条件。原文正秩情形被覆盖；固定向量结论本身不需要额外增加正秩假设。

`FixedVectors.lean:24–51` 同时证明长根 `4u` 在原格表示中作用平凡、真实积分投影模四为单位元，因而属于原 `levelFourSharp = ker τ_L ∩ K̃(4)`。没有用较小生成子群替代目标群。

`FixedVectors.lean:54–77` 从非零函数值消去相位标量，取得对所有整数参数的平凡性；完整导子条件推出坐标平方整数，再用 Mathlib `IsIntegral.of_pow` 推出坐标整数。该论证涵盖分歧扩张，没有假设整数环不分歧。

`FixedVectors.lean:80–110` 使用原核 `ψ(2xy)` 和 Fourier 平移公式。Fourier 变换在非整数点为零，在整数点对 `2𝒪ⁿ` 调制平凡，故原函数具有全部 `2𝒪ⁿ` 周期。

`FixedVectors.lean:113–146` 的正向证明利用 `K♯(4)` 在原 `K̃` 中正规，使标准 Weyl 元素作用后的向量仍固定；Weyl 公式中的 Weil 标量以范数一证明非零，因此可推出完整 Fourier 变换的整数支撑。这是原文逐坐标 Fourier 论证的有效替代。反向直接使用原限制表示的核，无循环。

主等价的右侧确为原 Schwartz–Bruhat 空间中“整数支撑且 `2𝒪ⁿ` 周期”的 `LocalLatticeSpace`。审查者进一步从总入口编译出了 Mathlib `Representation.invariants` 的字面子空间等式，以及任意固定向量的支撑与周期推论。

### 命题 2.4：参数、符号和实际有限商

`FixedVectors.lean:149–164` 将 `t ↦ [y ↦ χ(ty²)]` 作为有限集合间映射。Frobenius 满射和非平凡域字符的乘法配对非退化给出单射；Mathlib 的字符数上界和有限集合基数判据给出满射。未额外假定某种特殊迹字符。

`FixedVectors.lean:168–232` 取均匀化元 `π`，由 `2∈(π)` 取得整数 `c` 满足 `πc=2`。沿用已有非平凡剩余域字符 `χ(r(z))=ψ((4/π)z)`，选择 Frobenius 参数 `t` 以及满足 `χ(r(s))=-1` 的 `s`，令 `a=πs`、`b=2ct`。所得等式为：

- `ab=4st`；
- 对每个整数 `y`，`ψ(by²)=ψ(2cy)`；
- `ψ(ac²)=-1`；
- `2acy=4sy`，故交叉相位恒等于一。

特征二保证剩余域字符值的平方为一，复数中平方根一的分类严格给出所需负号。这些条件足以完成原文论证，且涵盖一般分歧指数。`include hψ in` 保留了参数存在性所需的原导子条件。

`FixedVectors.lean:235–268` 验证现有积分投影确为所用上、下长根块矩阵。
`FixedVectors.lean:271–304` 使用参数 `-b`，与既有正 Fourier 约定
`ω(x₋(t))=𝓕⁻¹M₋ₜ𝓕` 相容。项目的 `schwartzTranslate a` 点值为 `f(z+a)`，因此结论精确表示 `f(z-c eᵢ)`。相位等式只在原格子空间及其 Fourier 像上使用，没有错误推广到整个 `Fⁿ`。审查者独立编译了该点值公式。

`FixedVectors.lean:307–395` 构造的根提升属于原 `metaplecticK`，其像属于真实有限商 `levelFourExtension = K̃/K♯(4)`。由 `a(-b)=0` 在 `𝒪/4𝒪` 中成立，得到底群矩阵交换；对原下降表示的 `δ₀` 在点 `c eᵢ` 比较复合作用，得到 `-1` 与 `1`，证明商中提升不交换。该检测不要求整个下降表示忠实。原精确二符号核随后确定交换子恰为非平凡中心符号，未把算子像群误当成覆盖群。

`FixedVectors.lean:398–417` 借助原精确列的“整个核等于中心符号像”，分别处理两种符号，确实证明全部核包含于导出子群，而非只证明一个元素属于它。

`FixedVectors.lean:420–456` 否定的是原 `Sp₂ₙ(𝒪/4𝒪)` 到原 `E_{F,n}` 的群同态右截面。证明将任意提升写成中心核元素乘以截面值，利用底群交换及核中心性推出提升交换，与上述构造矛盾。原正秩条件 `0<n` 用于选取坐标和非平凡中心符号，没有省略。

## 版本、契约和文档一致性

证明阶段文件 SHA-256 为 `4d417302586d8a04c66b1f14753a61af7430ff148fb16ab3071b181f2a9e6971`。审查者确认最终文件从首个 `set_option` 起与该版本逐字节一致；变更仅在模块说明。最终十一目标的 elaboration 类型与基线 4 一致，先前命题 2.3 的四目标类型也全部保留。

原有已导入数学源码逐字节保持不变。工具链、依赖锁、原 `Audit.lean`、验收脚本和相关工具配置未改变；基线 4 与最终外部快照中的 `checker.py`、`Inspect.lean`、`Audit.lean` 也逐字节相同。最终 `VERIFICATION.json` 列出的交付文件摘要全部与实际文件匹配。

PLAN、STATUS、FORMALIZATION 的数学范围与实际声明一致；README 和 STATUS 明确排除了后续群上同调与 cocycle 接口。新增说明与原项目记号、结构和说明详略相符，未发现应删除的实质重复。

教学文件由 `Char2Theta/Section1/Lean_Formal_Math_Companion.lean` 移至 `docs/Lean_Formal_Math_Companion.lean` 后，与原始快照逐字节相同；两者 SHA-256 均为 `fee0ed53e88bd6d9eb29050eebea02630521f0903362af9031ffc7178c1b12a0`。

## 验证记录

持久证据根目录：`/Users/zheli/科研/AI4MATH/review/char2theta_fixed_vectors_20261107`。

| 检查 | 证据及结果 |
|---|---|
| 证明阶段契约 | `baseline-4/runs/20261107-002943-2ab54099/result.json` 为 VERIFIED；陈述／定义检查、导入检查、构建、最终环境及公理审计全部退出 0。摘要 `7c3fcb3773a797e48f6547cd8e7ddc1c6e4a292abc4fe0dd6e721e50a464ab51`。 |
| 实际交付目录完整验收 | `trusted-delivery/runs/20261107-003730-a60b35a5/result.json` 为 VERIFIED，所有记录的阶段退出 0，均未超时；构建完成 3737 项任务。摘要 `17afaa8962060e56ce8dd1a3860931b715b1697879adde1559bbddeb1ebb5064`。 |
| 原公理审计 | 最终 `03-audit.log` 审计 2279 项项目声明，包括私有及生成声明；仅允许 `propext`、`Classical.choice`、`Quot.sound`。 |
| 独立源文件编译 | 审查者独立运行 `lake env lean` 编译命题 2.3 阶段文件和含全部十一目标的阶段源文件，退出 0；后一日志为 `reviewer-source-24.log`。 |
| 独立接口编译 | `reviewer-interface-23.lean` 与 `reviewer-interface-24.lean` 从 `import Char2Theta` 编译通过；检查固定子空间等式、支撑／周期、`Function.RightInverse` 形式的无截面、任意核元素属于导出群、非平凡交换子及负根点值符号。随后在实际交付目录再次运行，两份日志 `reviewer-delivery-23.log`、`reviewer-delivery-24.log` 均无错误，目标及推论只含三项标准公理。 |
| LSP 补充记录 | 查看最终原始 `lsp.jsonl`：末次诊断完整、成功、无条目、未超时、无失败依赖。审查者自身没有可用 LSP 工具，因此独立检查使用固定 Lean/Lake 工具链。 |

项目 `docs/tasks/fixed-vectors/VERIFICATION.json` 已与上述原始材料交叉核对，其摘要为 `aa7987469a53ec3b75f10155f642e277b1906f9df11e0f96288b4f94188c783a`。最终可信验收结果与原始日志分开于审查报告保存，未以作者的成功声明替代原始证据或数学审查。

## 验证边界

- LSP 退出记录为正常 STOP、退出码 0，但 `lsp-stderr.log` 在清理阶段有 Python asyncio 的 `Event loop is closed` 提示。不能将其描述为“stderr 完全干净”。最终诊断、独立 Lean 编译、完整构建及公理审计均通过；该清理提示未影响这些结果。本次未修复或深入诊断 LSP 服务器清理机制。
- 补充接口检查对商群使用其标准商群结构给出的 `One` 实例，避免重复实例搜索；没有增加数学假设或替换群对象。
- 早期基线和早期 LSP 记录含草稿错误，最终结论依据明确标识的最终版本及验收，不把早期单阶段通过视为最终完成。
- 本审查没有重新形式化全部既有 Weil／metaplectic 基础；直接依赖语义已核对，所有传递公理依赖接受原项目审计。
- 原文命题 2.4 后的 `H²(Sp₂ₙ(A), ℂ×)` 非零类与截面 cocycle 未另有 Lean 接口；最终文档对此明确说明。本报告不扩张完成范围。

最终复核状态：所有本次确认问题已修复并复查；在上述范围和边界内，没有未解决的阻断项。

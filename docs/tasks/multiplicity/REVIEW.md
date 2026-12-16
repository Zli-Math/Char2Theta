# §3.3 重数空间与射影下降独立审查

**数学结论**　式 (3.8)、非分歧剩余域辛群作用、自身的一维平凡重数，以及全部正秩下的射影下降障碍符合原文。审查对象为 2026-11-16 工作树，Git HEAD 为 `288ff63f6711a7eff0ad44c3617587c31714f940`，Lean 为 4.32.0，Mathlib 为 `81a5d257c8e410db227a6665ed08f64fea08e997`。

## 审查范围与证据

- 对照研究笔记第 3 页 §1.3 和第 9 页两节。原文固定正秩；重数空间取完整的模二同余原像上的交织算子，格表示是第一章的原作用。`Multiplicity.lean:22` 的 Hom 和像之和给出相应同型分量：不可约源的每个非零交织算子嵌入，而每份同构拷贝均是某个交织算子的像。目标表示允许任意复维数，包含原文的光滑表示。
- `Multiplicity.lean:31` 的模型规定共轭公式、纯张量评价和所有张量上的积分群等变性。`unramified_residue_quotient` 证明自然约化满射且核恰为模二原像。`unramifiedMultiplicityModel` 实际构造模型；交织算子共轭在核上平凡，因此沿自然约化下降。评价为 `w ⊗ T ↦ T w`，Mathlib 的 Schur 引理与 Jacobson 密度定理给出单射，张量生成元给出其像恰为上述同型分量。因此取逆即得原文所写的同构方向。
- `HasTrivialSelfMultiplicity` 展开为一个复线性同构到 ℂ 及其对全部剩余域群元的不变性。`lattice_self_multiplicity` 从 Schur 引理构造该坐标。射影障碍使用非零平移标签及先前证明的实际模二像等式；Pauli 正规形的唯一性排除一切复标量。恒等元与该平移的剩余域像相同，故连任意集合论可逆代表的选取也无法实现下降。此处适用全部分歧指数。分歧情况下的惯性群、延拓与交织余循环的具体确定仍是原文开放问题。
- 将上轮 `char2theta_restriction_20261116/delivery-final/source` 与当前版本逐文件比较，既有数学模块、工具链、依赖锁、检查器和 `Audit.lean` 一致。证明前的 `statement-final` 保存了模型字段及五个无证明的 Prop 值；其 `harness/SourceContracts.lean` 全文为当前契约文件的逐字前缀，原八项模型和对象定义的正文逐字相同。公开自身重数定理采用可展开的简称，五个冻结命题由最终定理直接调用。

## 机械核验

- `lake env lean -DwarningAsError=true -o <临时输出> Char2Theta/Section3/Multiplicity.lean` 通过。在项目外使用这份模块重建总入口并导入成功。模块 SHA-256 为 `2a7cb834e039905d9becb618e294d3e507c4bb530eea08ae8605b74682ab4b11`。普通项目构建日志 `proof/runs/20261116-030759-53f9a225/01-build.log` 记录 3827 项作业完成。
- 用同一份独立编译物运行原 `Audit.lean`，2813 项项目声明通过传递公理审计，只出现 `propext`、`Classical.choice`、`Quot.sound`。对具体模型和五条公开定理分别运行 `#print axioms`，相同。独立调用模型字段验证了核元素作用恒等，以及同型分量对原群作用稳定。独立调用使用临时文件；项目在 `harness/SourceContracts.lean` 中永久保留六个原文用例。
- 独立环境运行 `lean -DwarningAsError=true harness/SourceContracts.lean` 退出码为 0。最终契约文件 SHA-256 为 `2f3c04ac6ed26ad66919ff80c382cd8f79ebb39fd8854d6062fd9b8c52c26f1b`。五条原文命题与第六个具体评价用例均从总入口通过，自身重数目标的展开只用了定义等价。
- 外部证明检查 `proof-final/runs/20261116-033114-47015a2b/result.json` 与全局交付检查 `delivery/runs/20261116-033117-ad5db799/result.json` 均为 `VERIFIED`。两次的导入覆盖、构建、环境、原文用例和公理检查全部退出 0，证明专用检查另核验了五项完成状态。二者的公理审计均记录 2813 项。

## 分级发现

- **已确认，P3，证明过程的可追溯性。** `statement-final/runs/20261116-024318-993f5485` 在完整证明前编译了五个数学陈述。首轮证明快照尝试中保存的 `proof/source/Char2Theta/Section3/Multiplicity.lean` 已含完整证明，哈希与上述独立编译版本相同。成功建立的 `proof-final/runs/20261116-032926-73e97126/progress.json` 在建档时列出 5 项已完成。两份基线可以核对先定陈述与最终证明；逐引理完成顺序缺少相应检查点。后续任务宜在已核准的陈述上创建首个证明专用检查点，再记录各公开证明的完成状态。
- **数学正确性。** 无 P0–P2 缺陷。审查仅追溯本轮调用的既有数学接口；分歧惯性群与余循环的开放问题按原文标明。

# §3.3 的重数空间与射影下降

[第 9 页](../../Char2Theta.pdf#page=9) 的五项结论已在 [Multiplicity.lean](../../../Char2Theta/Section3/Multiplicity.lean) 证明。`unramifiedMultiplicityModel` 的 `action` 是剩余域辛群在全部模二交织映射上的作用，`evaluation` 把纯张量 w ⊗ T 送至 T(w)，其像是 η-同型分量，且与积分 metaplectic 群的作用相容。取目标表示为原格表示得到平凡的一维重数空间。证明在任意复表示上成立，涵盖原文的光滑表示；对目标空间无需有限维条件。

`levelTwo_nonscalar_in_residue_kernel` 在任意分歧指数、正秩下提升一个非零 Pauli 平移。它在剩余域约化下为单位元，因此任何为剩余域辛群选择的可逆算子代表均无法在相差标量的意义下给出原格表示。分歧情形的惯性群和延拓余循环的具体计算由原文留待后续研究。

| 验证 | 记录 |
|---|---|
| 证明前冻结 | [无证明的陈述快照](../../../../review/char2theta_multiplicity_20261116/statement-final/runs/20261116-024318-993f5485/result.json) 与[五个原文命题](../../../../review/char2theta_multiplicity_20261116/statement-final/source/harness/SourceContracts.lean)；在最终总入口上[重放通过](../../../../review/char2theta_multiplicity_20261116/statement-final/runs/20261116-031305-17dabdd8/result.json) |
| 专项目标 | [VERIFIED](../../../../review/char2theta_multiplicity_20261116/proof-final/runs/20261116-033114-47015a2b/result.json)；[五个证明的陈述和传递公理](../../../../review/char2theta_multiplicity_20261116/proof-final/progress.json) |
| 项目总入口 | [VERIFIED](../../../../review/char2theta_multiplicity_20261116/delivery/runs/20261116-033117-ad5db799/result.json)；21 个源码模块、1,477 个目标及 52 个[原文用例](../../../harness/SourceContracts.lean) |
| 公理 | [原有 Audit.lean 的输出](../../../../review/char2theta_multiplicity_20261116/delivery/runs/20261116-033117-ad5db799/04-audit.log)；2813 个声明仅使用允许的三个标准公理 |
| 跨阶段核对 | 冻结的原文检查文件逐字保留在交付用例前部；冻结的数学对象定义逐字保留。上次交付的 1,457 个目标在名称、种类、模块、类型上全部一致 |
| 独立审查 | [审查记录](REVIEW.md) |

机械验证使用锁定版本的 `lake build`、`lake env lean` 和两个外部快照的 `checker.py check`。五个命题与模型字段先以无证明的类型快照固定。完整证明随后进入专项目标快照。

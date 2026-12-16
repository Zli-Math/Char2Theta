# ℚ₂ 上的式 (4.1)

[原文第 9 页](../../Char2Theta.pdf#page=9) 的正合列和中心公式见 [Q2Clifford.lean](../../../Char2Theta/Section4/Q2Clifford.lean)。对每个正秩和每个满足原导子条件的特征，左箭头复合算子包含等于标准 Pauli 作用，右箭头按系数嵌回 R 后等于原 Weil 像的模二约化。这两条相容性固定了箭头的数学含义。中心在同一可逆算子群中等于 μ₄I。

| 已证明 | 声明 | 外部检查点 |
|---|---|---|
| 0/4 | 四个类型已冻结 | [陈述快照](../../../../review/char2theta_q2_clifford_20261116/stage-0/source/harness/SourceContracts.lean) · [原文检查通过](../../../../review/char2theta_q2_clifford_20261116/stage-0/runs/20261116-114720-e1e9ab1e/result.json) |
| 1/4 | `parameters` | [逐引理进度](../../../../review/char2theta_q2_clifford_20261116/stage-1/runs/20261116-115207-146d9ade/progress.json) · [该阶段源码](../../../../review/char2theta_q2_clifford_20261116/stage-1/source/Char2Theta/Section4/Q2Clifford.lean) |
| 2/4 | `pauli_kernel` | [逐引理进度](../../../../review/char2theta_q2_clifford_20261116/stage-2/runs/20261116-115511-c549e17f/progress.json) · [该阶段源码](../../../../review/char2theta_q2_clifford_20261116/stage-2/source/Char2Theta/Section4/Q2Clifford.lean) |
| 3/4 | `equation_4_1` | [逐引理进度](../../../../review/char2theta_q2_clifford_20261116/stage-3/runs/20261116-115750-d52ac51e/progress.json) · [该阶段源码](../../../../review/char2theta_q2_clifford_20261116/stage-3/source/Char2Theta/Section4/Q2Clifford.lean) |
| 4/4 | `center_eq_mu4` | [逐引理进度](../../../../review/char2theta_q2_clifford_20261116/stage-4/runs/20261116-120025-60a80982/progress.json) · [该阶段源码](../../../../review/char2theta_q2_clifford_20261116/stage-4/source/Char2Theta/Section4/Q2Clifford.lean) |

四个命题在零证明快照中以 Lean 的 Prop 类型冻结，其结论正文与最终定理逐字相符。之后分别建立累计包含 1、2、3、4 条已证明定理的专项快照。每个检查点均保留当时的源码、已完成证明、直接引用和传递公理。后续命题在之前的快照中只作为类型存在；各阶段均通过原文用例重放。

- [专项完整验收](../../../../review/char2theta_q2_clifford_20261116/stage-4/runs/20261116-120030-398213ad/result.json) 与[总入口完整验收](../../../../review/char2theta_q2_clifford_20261116/delivery/runs/20261116-120041-f24189f3/result.json) 均为 `VERIFIED`。`lake build`、冻结原文用例和原项目公理审计均通过。总入口覆盖 22 个模块、1,484 个目标和 56 个原文用例。上一轮 1,477 个目标的种类、模块、名称和类型均已对照。
- [公理审计](../../../../review/char2theta_q2_clifford_20261116/delivery/runs/20261116-120041-f24189f3/04-audit.log) 检查 2834 个声明。允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。
- [独立审查](REVIEW.md) 记录原文核对、证明与检查点的审查范围。§4.1 中式 (4.1) 之后的自同构群与 Clifford 群等式、§4.1.1 的 Weyl 算子归一化留待后续。

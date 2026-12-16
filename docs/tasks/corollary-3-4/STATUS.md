# 推论 3.4

[原文第 8 页](../../Char2Theta.pdf#page=8) 四个群阶和有限表示核的同构均已形式化。三个相对阶数见[先前验收](../relative-orders/STATUS.md)。本项证明式 (3.6) 第一行和式 (3.7)，声明收入原有的 [GroupOrders.lean](../../../Char2Theta/Section3/GroupOrders.lean)。

- `symplectic_card_finite_field` 在任意有限域上通过逐对计数辛基得到 q^(n²) ∏ⱼ₌₁ⁿ(q^(2j)−1)。取剩余域 k 即得原式。
- `levelFourTau_ker_sq` 对下降表示核的每个元素证明 g²=1。整提升作用平凡且投影在 K(2)，其平方投影在 K(4)，因此平方落在 K♯(4)。
- `corollary_3_4_kernel` 给出该群与 r 个 C₂ 直积同构的存在性，r=f(eD−2n⌈e/2⌉)−**1**₍ₑ奇₎，D=n(2n+1)。同构经二元向量空间的基给出，依赖基的选取。

| 验收 | 结果 |
|---|---|
| 本次目标 | [完整验收 VERIFIED](../../../../review/char2theta_corollary_3_4_20261114/proof-final/runs/20261114-055921-ffacc96f/result.json)，[三个目标的陈述及传递公理](../../../../review/char2theta_corollary_3_4_20261114/proof-final/progress.json) |
| 项目总入口 | [完整验收 VERIFIED](../../../../review/char2theta_corollary_3_4_20261114/delivery/runs/20261114-054916-e786b7d7/result.json)，19 个源码模块、1,454 条公开声明、44 个原文用例 |
| 与前次交付比较 | 1,451 条既有目标的名称、模块、种类及类型相同；新增 3 项 |
| 公理 | [Audit.lean 输出](../../../../review/char2theta_corollary_3_4_20261114/delivery/runs/20261114-054916-e786b7d7/04-audit.log)，2,695 个声明仅依赖允许的标准公理 |
| 独立审查 | [审查记录](REVIEW.md) |

Lean 4.32.0，沿用项目锁定的 mathlib。通过 `lake build`、从总入口重放 [SourceContracts.lean](../../../harness/SourceContracts.lean)、冻结检查器及原有公理审计。原文用例直接对剩余域上的矩阵辛群及式 (2.6) 的下降表示取值，并用奇性指标独立核对秩公式。

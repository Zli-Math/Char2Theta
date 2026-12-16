# 定理 3.5 与限制的不可约性

[原文第 8–9 页](../../Char2Theta.pdf#page=8) 与 [Lean 证明](../../../Char2Theta/Section3/Restriction.lean) 均取原格表示 τ_L 在 K̃(2) 上的限制。`theorem_3_5` 给出一个等变线性同构，右侧有 q^(2n⌊e/2⌋) 个两两不同构的不可约分量，每个分量都是维数 q^(n(e mod 2)) 的复坐标空间。`levelTwoTau_irreducible_iff` 证明限制不可约当且仅当 e=1。

用 mathlib 的有限加法特征基沿 Bⁿ 展开，分量由 Rⁿ/Jⁿ 的坐标与 Bⁿ 的特征标识。补空间和编号的选择是非规范的。式 (3.8) 的重数空间及评价同构仍待形式化。

| 检查 | 结果 |
|---|---|
| 专项目标 | [完整验收 VERIFIED](../../../../review/char2theta_restriction_20261116/proof/runs/20261116-022026-55514f04/result.json)；[两条定理的陈述、证明依据与传递公理](../../../../review/char2theta_restriction_20261116/proof/progress.json) |
| 项目总入口 | [完整验收 VERIFIED](../../../../review/char2theta_restriction_20261116/delivery-final/runs/20261116-022332-ab57065a/result.json)；20 个源码模块、1,457 条公开声明、46 个[原文用例](../../../harness/SourceContracts.lean) |
| 历史声明 | 对照上次交付，1,454 条既有公开声明的名称、模块、种类和类型全部相同 |
| 传递公理 | [原有 Audit.lean 输出](../../../../review/char2theta_restriction_20261116/delivery-final/runs/20261116-022332-ab57065a/04-audit.log) |
| 独立审查 | [审查报告](REVIEW.md) |

形式化阶段用可编译的初稿冻结了定义和两条陈述。之后仅在许可的两个证明体中改用 mathlib 的限制像与自然数幂判据，最终专项验收沿用原证明快照。

沿用锁定的 Lean 4.32.0 和 mathlib。局部编译使用 `lake env lean`；外部快照的 `checker.py check` 调用 `lake build`、重放总入口用例并运行原有公理审计。

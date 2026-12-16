# §3.1 的首个 Heisenberg 商群

已完成 H_L 的忠实整数坐标模型、N_L 的显式正规子群构造，以及实际有限商 H_L/N_L 的标签投影。`latticeHeisenbergCenter_injective`、`latticeHeisenberg_exact` 和 `latticeHeisenberg_center_eq` 共同识别其整个中心为加法群 A。

`latticeCentralCharacter_surjective` 证明 χ:A→μ₄ 满射；`latticeCentralCharacter_not_injective` 证明 d>1 时不忠实。`heisenbergDeep_fixed_iff`、`integralHeisenberg_lattice_stable` 及 `latticeHeisenbergRepresentation` 将这些群与原测试函数及格空间的 Schrödinger 作用相连，中心作用保持原字符及符号。

本轮没有宣称完成式 (3.1)：进一步中心核商 P_full、其中心 μ₄ 和阶数 4q^(2en)、标准 Pauli 同构及式 (3.2) 仍在后续任务中。原文在第 6 页；本轮验收与独立审查分别见 VERIFICATION.json 和 REVIEW.md。代码使用经典选择进行商群代表元推理，未提供可执行有限群枚举。不提交或推送。

# 第二章积分根生成性与格表示不可约性

本任务的数学范围见 PLAN.md，证明集中在 `Section2/LatticeRepresentation.lean`。

## 生成原积分 metaplectic 群

`integralCanonicalRoots_generate` 断言原 `metaplecticK` 中五类整数参数规范根提升的
**代数生成子群等于全群**。使用原文 `0<n`，不涉及拓扑闭包或另造的覆盖群。

- `local_matrix_block_reduction`、`local_matrix_diagonal_reduction` 复用 mathlib 的
  transvection、矩阵重排与分式域，将消元保持在局部整环内；
  `local_symplectic_mem_of_upper_lower` 得到对称上下剪切生成整个积分辛群。
- `symmetric_matrix_root_decomposition` 将对称相位分解为根相位；
  `integralIntertwinerRootGroup_projection_surjective` 的余域是整个 `K (Integers F) n`。
- `integralIntertwinerRootGroup_diagonal` 保留 `γ(D)/γ(∑xᵢ²)`，从原 Gaussian
  Bruhat 关系及 Fourier 四次恒等式得到单位对角形式的实际根词。
- `exists_unit_rankOneWeilDefect_neg_one` 将已有各向异性二元型的负缺陷变换为两个
  整数环单位的负缺陷；`integralIntertwinerRootGroup_neg_one` 由此得到中心 −1。
  接上原导出投影的精确二符号核与实际规范提升，即得全群生成性。

## 命题 2.1

`tauL_isIrreducible` 使用 mathlib 的 `Representation.IsIrreducible`，对象是原
`tauL : Representation ℂ (metaplecticK …) (LocalLatticeSpace …)`。

`square_congr_four_iff_congr_two` 利用整数环整闭性证明模四平方相等等价于模二相等；
导子 (1.2) 因而使长根相位区分有限标签。有限次线性组合抽取每个非零 delta 分量，
`tauL_weyl_delta_ne_zero` 保留实际 Weyl 算子的 Weil 标量并证明全部矩阵系数非零，
故非零不变子空间包含全部 delta 基。该证明亦适用于 `n=0`。
既有格稳定性与 `tauL_finrank` 给出命题 2.1 的其余断言和维数 `q^(en)`。

## 形式化契约与验收记录

各轮声明冻结与调整记录在 FORMALIZATION.md；旧基线均保留。任务清单包含 20 个目标，
固定 Lean、mathlib、checker 及 `Audit.lean`。完整验收证据见 VERIFICATION.json，
独立审查见 REVIEW.md。

尚未证明深同余子群整体分裂、式 (2.6) 或命题 2.3；第二章仍未全部完成。
未提交或推送，保留本轮开始前的已有工作区改动。

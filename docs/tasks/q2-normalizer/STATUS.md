# §4.1 的共轭作用与射影 Clifford 群

[论文第 9 页](../../Char2Theta.pdf#page=9) 式 (4.1) 后的三式在 [Q2Normalizer.lean](../../../Char2Theta/Section4/Q2Normalizer.lean) 中证明。使用正秩与原导子条件。将原格表示移到第三章的 Pauli 坐标，保持每个 Pauli 矩阵；Weil 像给出实际酉算子。其共轭作用的核由原四阶标量中心给出。标量乘积是同一矩阵空间中两个集合的相等，射影商同构在 Weil 代表元上按自然映射取值。

## 旧结果与原文复核

修改前的[全量重验](../../../../review/char2theta_q2_clifford_20261116/delivery/runs/20261116-135719-f68b6f55/result.json)重放 56 个原文用例，覆盖 22 个模块、1,484 个目标，审计 2,834 个声明。下表给出 PDF 第 2–9 页与公开接口的对照重点，分项边界见[原文覆盖表](../global-review/COVERAGE.md)。

| 范围 | 复核所得 |
|---|---|
| §§1.1–1.3 | (1.1) 的中间项是实际酉正规化子除以单位圆；Pauli 相位阶四，中心固定是逐点固定。(1.2) 对所有整数取湮灭子。正秩二重覆盖位于实际交织群的导出群。 |
| 第二章 | (2.1)、(2.2) 固定平移方向和 Fourier 共轭符号；(2.6) 取实际覆盖的商。命题 2.3 在整个 Schwartz–Bruhat 空间识别固定向量。式 (2.5) 的特定块分解和整个模四原像固定空间为零的附带陈述未单独包装。 |
| 第三章 | (3.1)、(3.2) 使用原有限格作用和对偶坐标，定理 3.2 区别奇偶分歧的标量。式 (3.6)–(3.8) 分别是群阶、核及等变评价。式 (3.3)–(3.5) 的 Hilbert 符号和迹计算未逐式形式化；现有像定理采用另一证明。§3.3.2 的分歧惯性群及其 cocycle 在原文中也留待研究。 |
| §4.1 | (4.1) 的 Pauli 箭头对应格算子，辛商箭头对应模二约化，中心在同一算子群中是 μ₄I。后续三式在指定 ψ(1)=i 之前；该规范化从 §4.1.1 开始。 |

## 证明检查点

| 阶段 | 声明 | 外部回执 |
|---|---|---|
| 0 | 七个目标的陈述冻结 | [命题](../../../../review/char2theta_q2_normalizer_20261116/stage-0/source/harness/SourceContracts.lean) · [原文用例通过](../../../../review/char2theta_q2_normalizer_20261116/stage-0/runs/20261116-140551-0700ca76/result.json) |
| 1 | `operatorMatrix_pauli` | [进度](../../../../review/char2theta_q2_normalizer_20261116/stage-1/runs/20261116-141101-7f9cdbaa/progress.json) · [源码](../../../../review/char2theta_q2_normalizer_20261116/stage-1/source/Char2Theta/Section4/Q2Normalizer.lean) |
| 2 | `card_weilImage` | [进度](../../../../review/char2theta_q2_normalizer_20261116/stage-2/runs/20261116-141342-5e2dade0/progress.json) · [源码](../../../../review/char2theta_q2_normalizer_20261116/stage-2/source/Char2Theta/Section4/Q2Normalizer.lean) |
| 3 | `unitary_of_pauli_covariance` | [进度](../../../../review/char2theta_q2_normalizer_20261116/stage-3/runs/20261116-141653-10fcd736/progress.json) · [源码](../../../../review/char2theta_q2_normalizer_20261116/stage-3/source/Char2Theta/Section4/Q2Normalizer.lean) |
| 4 | `exists_clifford_inclusion` | [进度](../../../../review/char2theta_q2_normalizer_20261116/stage-4/runs/20261116-142004-652988a7/progress.json) · [源码](../../../../review/char2theta_q2_normalizer_20261116/stage-4/source/Char2Theta/Section4/Q2Normalizer.lean) |
| 5 | `conjugation_equiv` | [进度](../../../../review/char2theta_q2_normalizer_20261116/stage-5/runs/20261116-142313-3d4dd145/progress.json) · [源码](../../../../review/char2theta_q2_normalizer_20261116/stage-5/source/Char2Theta/Section4/Q2Normalizer.lean) |
| 6 | `clifford_eq_scalar_mul` | [进度](../../../../review/char2theta_q2_normalizer_20261116/stage-6/runs/20261116-142548-d6d7923e/progress.json) · [源码](../../../../review/char2theta_q2_normalizer_20261116/stage-6/source/Char2Theta/Section4/Q2Normalizer.lean) |
| 7 | `projective_clifford_equiv` | [进度](../../../../review/char2theta_q2_normalizer_20261116/stage-7/runs/20261116-142826-73ab76fd/progress.json) · [源码](../../../../review/char2theta_q2_normalizer_20261116/stage-7/source/Char2Theta/Section4/Q2Normalizer.lean) |

七个陈述在零证明快照中以 Lean 命题冻结。随后逐条加入具名定理，每次建立包含该证明的累计快照。原文用例以各冻结命题为目标，直接调用对应定理。各阶段均保留源码、依赖、公理及进度。原有数学模块逐文件比对，原有 1,484 个目标的冻结记录保持一致。

[专项完整验收](../../../../review/char2theta_q2_normalizer_20261116/stage-7/runs/20261116-142832-7b0e721b/result.json)和[总入口完整验收](../../../../review/char2theta_q2_normalizer_20261116/delivery/runs/20261116-143201-88a5c0d0/result.json)均为 VERIFIED。总入口包含 23 个模块、1,495 个目标、63 个原文用例。[公理审计](../../../../review/char2theta_q2_normalizer_20261116/delivery/runs/20261116-143201-88a5c0d0/04-audit.log)覆盖 2856 个声明，允许 `propext`、`Classical.choice`、`Quot.sound`。Lean 诊断使用项目固定版本的 `lake env lean`。独立原文核查与证明审查见[审查报告](REVIEW.md)。

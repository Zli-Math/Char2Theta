# 第四章的有限矩阵像

[原文第 10 页](../../Char2Theta.pdf#page=10) · [正式源码](../../../Char2Theta/Section4/FiniteImages.lean) · [独立审查](REVIEW.md)

| 比特数 | 格空间维数 | 模四覆盖阶 | 矩阵像阶 | 表示核阶 |
|---:|---:|---:|---:|---:|
| 1 | 2 | 96 | 96 | 1 |
| 2 | 4 | 1,474,560 | 46,080 | 32 |

§4.1.2 的忠实性判别和严格阶差适用于任意满足 (1.2) 的加法特征。§4.2 在正秩、非分歧假设下给出标准 Pauli 群、实际 Weil 像和剩余域辛群组成的短正合列；在第三章的对偶二元坐标下，嵌入的每个矩阵都等于对应的原格算子矩阵。§4.2 随后的严格辛子群及射影像比较留待后续任务。

## 同一 prove 基线的检查点

| 完成数 | 本次证明 | 进度与源码 |
|---|---|---|
| 0/7 | 冻结全部定理头 | [回执](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-144853-59699490/progress.json) · [实际源码](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-144853-59699490/source/Char2Theta/Section4/FiniteImages.lean) |
| 1/7 | `small_rank_table` | [回执](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145243-0fb8cd83/progress.json) · [实际源码](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145243-0fb8cd83/source/Char2Theta/Section4/FiniteImages.lean) |
| 2/7 | `levelFourTau_injective_iff` | [回执](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145330-f85649ac/progress.json) · [实际源码](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145330-f85649ac/source/Char2Theta/Section4/FiniteImages.lean) |
| 3/7 | `weilImage_card_lt_cover` | [回执](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145431-5d94ba55/progress.json) · [实际源码](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145431-5d94ba55/source/Char2Theta/Section4/FiniteImages.lean) |
| 4/7 | `reduction_kernel` | [回执](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145529-68c8a9d1/progress.json) · [实际源码](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145529-68c8a9d1/source/Char2Theta/Section4/FiniteImages.lean) |
| 5/7 | `pauli_exact` | [回执](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145645-a6ee3bf2/progress.json) · [实际源码](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145645-a6ee3bf2/source/Char2Theta/Section4/FiniteImages.lean) |
| 6/7 | `pauli_matrix` | [回执](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145744-ec8c498c/progress.json) · [实际源码](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145744-ec8c498c/source/Char2Theta/Section4/FiniteImages.lean) |
| 7/7 | `clifford_inclusion` | [回执](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145832-1ec33974/progress.json) · [实际源码](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145832-1ec33974/source/Char2Theta/Section4/FiniteImages.lean) |

原始 prove 的[首次完整运行](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-145920-1c9a4558/result.json)在重放原文用例时发现，表格私有定义引用了非可计算的维数。交付版只为该定义补上 `noncomputable`，原文用例的命题及证明均未更改。七项正式证明均保存在同一原始 prove 基线；其[最终进度](../../../../review/char2theta_finite_images_20261120/prove/runs/20261120-150300-5931795c/progress.json)对应的源码与交付源码逐字节相同。

随后在独立的完整性快照中运行 `checker.py check`，取得 [VERIFIED](../../../../review/char2theta_finite_images_20261120/delivery/runs/20261120-150642-21f5fd3a/result.json)。`lake build`、最终环境核对、79 个[原文用例](../../../harness/SourceContracts.lean)和全项目[公理审计](../../../../review/char2theta_finite_images_20261120/delivery/runs/20261120-150642-21f5fd3a/04-audit.log)通过。审计覆盖 3,104 个声明，仅允许 `propext`、`Classical.choice`、`Quot.sound`。[公开声明清单](../../../../review/char2theta_finite_images_20261120/delivery/runs/20261120-150642-21f5fd3a/02-inspect-environment.log)共 1,552 项，上一轮 1,541 项的导出记录逐项相同，原有数学模块源码逐字节相同。当前会话使用 `lake env lean -DwarningAsError=true` 取得逐条诊断。

# §4.1.2 命题 4.1

在任意满足原导子条件的 ℚ₂ 加法特征下，式 (2.6) 的模四投影限制在有限格表示核上单射。正秩时，其像恰由二元矩阵 a、b、c 给出。右下块是 aᵀ，两侧的 b、c 对称且对角全零，a 的迹为零。短根与差根的偶参数实现非对角方向；差根的 −1 环面词实现成对的对角方向。矩阵参数的计数与推论 3.4 的实际核阶相等。核同构于秩 2n²−n−1 的初等二群。

| 秩 n | 模四覆盖阶 | Weil 像阶 | 表示核阶 |
|---:|---:|---:|---:|
| 1 | 96 | 96 | 1 |
| 2 | 1,474,560 | 46,080 | 32 |

[原文第 10 页](../../Char2Theta.pdf#page=10) · [Lean 声明与证明](../../../Char2Theta/Section4/Q2Kernel.lean) · [原文接口](../../../harness/SourceContracts.lean) · [独立审查](REVIEW.md)

13 个正式定理头在同一初始 `prove` 基线冻结。临时文件先验证候选证明，正式源码按冻结顺序逐条写入；每一行对应一次通过的源码快照。已证前缀与最终文件一致，待证后缀与初始快照一致。

| 完成数 | 本次定理 | 回执 |
|---|---|---|
| 0/13 | 冻结全部定理头 | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-224507-b8b2c801/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-224507-b8b2c801/source/Char2Theta/Section4/Q2Kernel.lean) |
| 1/13 | `kernel_projection_injective` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-225156-d9c663f3/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-225156-d9c663f3/source/Char2Theta/Section4/Q2Kernel.lean) |
| 2/13 | `integral_projection_matrix` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-225840-67c4907f/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-225840-67c4907f/source/Char2Theta/Section4/Q2Kernel.lean) |
| 3/13 | `difference_projection` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-230920-83609d5c/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-230920-83609d5c/source/Char2Theta/Section4/Q2Kernel.lean) |
| 4/13 | `realized_add` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-232312-78c6c48a/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-232312-78c6c48a/source/Char2Theta/Section4/Q2Kernel.lean) |
| 5/13 | `realized_sum` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-233628-2fe65c4a/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-233628-2fe65c4a/source/Char2Theta/Section4/Q2Kernel.lean) |
| 6/13 | `realized_off_diagonal` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-234924-c5675459/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261119-234924-c5675459/source/Char2Theta/Section4/Q2Kernel.lean) |
| 7/13 | `realized_diagonal_pair` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-000259-969fa02a/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-000259-969fa02a/source/Char2Theta/Section4/Q2Kernel.lean) |
| 8/13 | `realized_trace_zero` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-001619-6c6735bc/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-001619-6c6735bc/source/Char2Theta/Section4/Q2Kernel.lean) |
| 9/13 | `realized_alternating` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-002921-4d8b1545/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-002921-4d8b1545/source/Char2Theta/Section4/Q2Kernel.lean) |
| 10/13 | `kernel_blocks_card` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-004230-62036e56/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-004230-62036e56/source/Char2Theta/Section4/Q2Kernel.lean) |
| 11/13 | `proposition_4_1_image` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-005510-31099038/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-005510-31099038/source/Char2Theta/Section4/Q2Kernel.lean) |
| 12/13 | `proposition_4_1_rank` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-011229-f15a5ee7/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-011229-f15a5ee7/source/Char2Theta/Section4/Q2Kernel.lean) |
| 13/13 | `level_four_orders` | [进度](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-013004-8d17efc6/progress.json) · [源码](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-013004-8d17efc6/source/Char2Theta/Section4/Q2Kernel.lean) |

从冻结检查器运行 `checker.py check`，完整构建、模块与声明覆盖、原文接口重放和公理审计均通过。全项目声明清单包含 1,541 项；上轮交付的 1,523 份声明环境记录逐项相同，原有 24 个数学模块的源码逐字节相同。从总入口重放 74 个原文用例。公理审计只允许 `propext`、`Classical.choice` 和 `Quot.sound`。[完整验收](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-014701-732220f3/result.json) · [公理审计](../../../../review/char2theta_q2_kernel_20261119/prove/runs/20261120-014701-732220f3/08-audit.log) · [全项目环境](../../../../review/char2theta_q2_kernel_20261119/global-environment.log)

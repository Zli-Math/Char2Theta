# §4.1.1 的规范 Weyl 提升

秩一格按剩余类 0、1 取 delta 坐标。原导子条件下再取 ψ(1)=i，正长根作用为 S，归一化 Fourier 作用为 H。原积分 Weyl 提升等于长根词，因而在同一格表示中有 W=SHSHS=exp(πi/4)H，W²=iI。公共矩阵条目系数为 (1+i)/2。每个奇单位的模四类为 ±1。对应的 Weyl 相位为 ζ₈、ζ₈⁻¹，环面算子为 I、−iI。本轮结论对应式 (4.2) 及随后的奇单位公式。原文末段关于替换实 Hadamard 会改变线性群，以及一般秩生成元系数属于 ℚ(i) 的说明，见[一般秩门与群的验收](../q2-gates/STATUS.md)。[论文第 9–10 页](../../Char2Theta.pdf#page=10) · [数学源码](../../../Char2Theta/Section4/Q2Weyl.lean)

## 同一证明基线的检查点

| 已完成 | 定理 | 外部记录 |
|---|---|---|
| 0 | 冻结全部正式定理头 | [进度](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151251-b1886959/progress.json) · [当时源码](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151251-b1886959/source/Char2Theta/Section4/Q2Weyl.lean) |
| 1 | `weyl_rank_one_word` | [进度](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151307-f943888f/progress.json) · [当时源码](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151307-f943888f/source/Char2Theta/Section4/Q2Weyl.lean) |
| 2 | `qubit_long_root` | [进度](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151501-dc219ea1/progress.json) · [当时源码](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151501-dc219ea1/source/Char2Theta/Section4/Q2Weyl.lean) |
| 3 | `qubit_fourier` | [进度](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151627-d260d5db/progress.json) · [当时源码](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151627-d260d5db/source/Char2Theta/Section4/Q2Weyl.lean) |
| 4 | `weyl_rank_one_product` | [进度](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-152118-4aa00910/progress.json) · [当时源码](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-152118-4aa00910/source/Char2Theta/Section4/Q2Weyl.lean) |
| 5 | `hadamard_phase_calculation` | [进度](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-152327-bf908c20/progress.json) · [当时源码](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-152327-bf908c20/source/Char2Theta/Section4/Q2Weyl.lean) |
| 6 | `equation_4_2` | [进度](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-152433-94805609/progress.json) · [当时源码](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-152433-94805609/source/Char2Theta/Section4/Q2Weyl.lean) |
| 7 | `odd_unit_weyl_torus` | [进度](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-153121-4f292651/progress.json) · [当时源码](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-153121-4f292651/source/Char2Theta/Section4/Q2Weyl.lean) |

[原始零证明快照](../../../../review/char2theta_q2_weyl_20261116/prove/runs/20261116-150033-9fe7a668/result.json)早于首条证明。该证明首次试编译通过后，旧比较器因内部实例证明的生成名称不同，误报了类型变化。经确认，保留该历史记录，从逐字相同的数学源码重新初始化[正式零证明基线](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-151251-b1886959/result.json)。表中全部正式检查点使用这同一个外部状态。其[冻结命题](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/headers.lean.inc)独立保存。每次以 Lean 内核的定义相等检查具名定理与冻结类型。待证项仅供类型检查，完整验收对实际模块运行。

[专项完整验收](../../../../review/char2theta_q2_weyl_20261116/kernel-prove/runs/20261116-153159-d9e2b296/result.json)和[总入口完整验收](../../../../review/char2theta_q2_weyl_20261116/reviewed-delivery/runs/20261116-154345-d19718c3/result.json)均为 VERIFIED。总入口覆盖 24 个模块、1,508 个目标、67 个原文用例。原有 1,495 个目标的冻结记录及原有数学模块已逐一比对。[传递公理审计](../../../../review/char2theta_q2_weyl_20261116/reviewed-delivery/runs/20261116-154345-d19718c3/05-audit.log)覆盖 2,921 个声明，允许 `propext`、`Classical.choice`、`Quot.sound`。

独立审查后，原文调用处写明了奇单位的两个同余条件及各自的 Weyl 与环面矩阵。总入口的验收快照采用该用例；七条证明和上表的冻结记录均保留。

运行了 `init --freeze-headers`、逐引理 `bash scripts/check.sh --stage progress` 和外部 `checker.py check`。临时项目实测新入口接受初始零证明与最终完整证明，拒绝提前交付、跳序以及改成另一个可证命题。五项既有 harness 集成测试通过，覆盖证明体替换、增添假设、改变目标类型、占位公理和自定义公理拒绝。Lean 诊断使用固定工具链的 `lake env lean`。独立核查见[审查报告](REVIEW.md)。

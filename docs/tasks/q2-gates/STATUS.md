# §4.1.1 的规范门、系数域与线性群

在原导子条件和 ψ(1)=i 的约定下，四类规范门在 (𝒪/2𝒪)ⁿ 的 delta 基中具有 ℚ(i) 系数。Sⱼ 的对角元为 1 或 i，Wⱼ 的非零条目为 ±(1+i)/2，CNOT 为置换，CZ 的对角元为 ±1。坐标根词来自实际格表示。去掉 Wⱼ 的相位后得到实 Hadamard，它在每个固定其余位的二维块上按 H 作用。正秩时新群含有 (SⱼHⱼ)³=ζ₈I。第三章的标量核约束给出 ζ₈I 不属于 Gₙ，故两具体生成群不同，换门后所得群也不同于 Gₙ。[论文第 10 页](../../Char2Theta.pdf#page=10) · [正式证明](../../../Char2Theta/Section4/Q2Gates.lean)

十个目标的正式定理头在一个初始 `prove` 基线冻结。各检查点的已证前缀与最终源码逐字节相同，待证后缀与初始快照逐字节相同。

| 完成数 | 本次定理 | 同一基线的回执 |
|---|---|---|
| 0/10 | 冻结十个正式定理头 | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-155517-f6441bc9/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-155517-f6441bc9/source/Char2Theta/Section4/Q2Gates.lean) |
| 1/10 | `bit_representatives` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-155636-866e207b/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-155636-866e207b/source/Char2Theta/Section4/Q2Gates.lean) |
| 2/10 | `wire_phase_apply` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-155728-7b31eda9/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-155728-7b31eda9/source/Char2Theta/Section4/Q2Gates.lean) |
| 3/10 | `controlled_gates_apply` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-155944-3735fd27/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-155944-3735fd27/source/Char2Theta/Section4/Q2Gates.lean) |
| 4/10 | `wire_lower_two_apply` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-160300-ad657f34/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-160300-ad657f34/source/Char2Theta/Section4/Q2Gates.lean) |
| 5/10 | `wire_lower_apply` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-161535-40bdc6eb/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-161535-40bdc6eb/source/Char2Theta/Section4/Q2Gates.lean) |
| 6/10 | `wire_weyl_apply` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-162607-6f8f5565/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-162607-6f8f5565/source/Char2Theta/Section4/Q2Gates.lean) |
| 7/10 | `canonical_generator_entries` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-163235-2ed1ce9e/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-163235-2ed1ce9e/source/Char2Theta/Section4/Q2Gates.lean) |
| 8/10 | `wire_hadamard_apply` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-164001-b88e82b5/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-164001-b88e82b5/source/Char2Theta/Section4/Q2Gates.lean) |
| 9/10 | `real_gate_phase` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-164730-058a8c51/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-164730-058a8c51/source/Char2Theta/Section4/Q2Gates.lean) |
| 10/10 | `hadamard_changes_group` | [进度](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-165603-e80162ec/progress.json) · [源码](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-165603-e80162ec/source/Char2Theta/Section4/Q2Gates.lean) |

[冻结陈述](../../../../review/char2theta_q2_gates_20261116/prove/headers.lean.inc)通过 Lean 内核核对。[专项完整验收](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-170622-81d130da/result.json)与[全项目验收](../../../../review/char2theta_q2_gates_20261116/delivery/runs/20261116-171010-537a43a1/result.json)均为 `VERIFIED`。全项目验收检查 25 个模块和 1,523 个目标，并重放 70 个原文用例。前一轮 1,508 项公开目标的声明记录逐项相同，此前的 23 个数学模块与上轮交付逐字节相同。[公理审计](../../../../review/char2theta_q2_gates_20261116/delivery/runs/20261116-171010-537a43a1/05-audit.log)覆盖 2,987 个声明，传递依赖限于 `propext`、`Classical.choice` 与 `Quot.sound`。

实际运行 `init --freeze-headers`、逐引理 `bash scripts/check.sh --stage progress`、外部 `checker.py check`。正式验收构建数学源码，并从冻结的总入口用例重放矩阵公式和群判别。独立审查发现总入口导读将秩一结果归在一般秩模块下。专项验收后修正了导读和覆盖索引；全项目交付快照按已完成状态验收，全部数学证明的编写和 0–10 的顺序检查点仅使用上述初始基线。Lean 诊断使用项目工具链的 `lake env lean`。见[独立审查](REVIEW.md)。

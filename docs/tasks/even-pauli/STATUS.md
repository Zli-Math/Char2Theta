# 偶分歧下的模二同余像

三个目标均通过外部验收及[独立审查](REVIEW.md)。对应原文第 8 页定理 3.3 证明后的偶分歧断言；具体陈述见[任务范围](PLAN.md)。

对正秩、满足 (1.2) 的原格表示，实际二级同余像中的任意算子两两交换。证明先在 𝒪/2𝒪 中计算 J²，再把式 (3.2) 的交换因子化为 1，最后沿定理 3.2 的像等式传递。理想平方的证明只使用有限扩张 F/ℚ₂ 的代数结构；P_J 交换性的证明不需要正秩或额外的可测空间实例。

| 检查 | 结果 |
|---|---|
| 冻结目标与逐引理恢复 | [0 / 3](../../../../review/char2theta_even_pauli_20261114/proof-minimal/runs/20261114-032057-105e79dd/progress.json), [1 / 3](../../../../review/char2theta_even_pauli_20261114/proof-minimal/runs/20261114-033834-4e3ba3e5/progress.json), [2 / 3](../../../../review/char2theta_even_pauli_20261114/proof-minimal/runs/20261114-034917-c216503b/progress.json), [3 / 3](../../../../review/char2theta_even_pauli_20261114/proof-minimal/runs/20261114-035458-12bff6be/progress.json) |
| 证明任务 | [完整验收 VERIFIED](../../../../review/char2theta_even_pauli_20261114/proof-minimal/runs/20261114-035458-12bff6be/result.json)，三个预先冻结的目标均完成 |
| 项目交付 | [完整验收 VERIFIED](../../../../review/char2theta_even_pauli_20261114/delivery/runs/20261114-033845-c38437c7/result.json)，18 个模块、1,448 个目标、41 个原文用例 |
| 公理 | [Audit.lean 输出](../../../../review/char2theta_even_pauli_20261114/delivery/runs/20261114-033845-c38437c7/04-audit.log)，2643 个项目声明只依赖 propext、Classical.choice、Quot.sound |
| 公开陈述 | 逐项对比已有 1,445 条与新增 3 条的名称、所属模块、种类及实际类型，分别与前次交付和证明前基线完全一致 |

运行入口为 `lake build Char2Theta`、冻结证明任务的 `bash scripts/check.sh --stage progress` 及外部 `checker.py check`。当前聊天使用项目的 `lake env lean` 读取诊断，沿用本机已有 Mathlib 缓存。原有 Lean、Mathlib、检查器和公理清单均沿用项目的锁定版本。

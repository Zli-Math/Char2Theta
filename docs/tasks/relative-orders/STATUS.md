# 推论 3.4 的三个相对阶数

[原文第 8 页](../../Char2Theta.pdf#page=8)式 (3.6) 第二至四行通过完整验收与[独立审查](REVIEW.md)。令 D=n(2n+1)，s=|Sp₂ₙ(k)|。在原文的有限扩张、正秩及导子条件下，

- |Sp₂ₙ(R)| = q^((e−1)D) s。
- |E| = 2 q^((2e−1)D) s。
- |G| = mₑ q^(2n⌈e/2⌉+(e−1)D) s，其中 e 偶取 mₑ=2，e 奇取 mₑ=4。

[主要声明](../../../Char2Theta/Section3/GroupOrders.lean)和[原文用例](../../../harness/SourceContracts.lean)分别对实际辛矩阵群、模四覆盖商和原格表示的算子像取基数。每层环约化核平方为零；对称矩阵坐标有 n(2n+1) 个，导出每层辛约化核的阶 q^D。剩余域辛群本身的乘积公式与表示核 (3.7) 另列。

| 验收内容 | 结果 |
|---|---|
| 新证明任务 | [完整验收 VERIFIED](../../../../review/char2theta_relative_orders_20261114/proof/runs/20261114-043547-1489abed/result.json)，三个冻结目标全部通过 |
| 逐条进度 | [0 / 3](../../../../review/char2theta_relative_orders_20261114/proof/runs/20261114-042503-ca5e71dc/progress.json), [1 / 3](../../../../review/char2theta_relative_orders_20261114/proof/runs/20261114-043334-740b1d04/progress.json), [2 / 3](../../../../review/char2theta_relative_orders_20261114/proof/runs/20261114-043438-9c30ed7e/progress.json), [3 / 3](../../../../review/char2theta_relative_orders_20261114/proof/runs/20261114-043547-1489abed/progress.json) |
| 实际项目 | [完整验收 VERIFIED](../../../../review/char2theta_relative_orders_20261114/delivery/runs/20261114-043823-d1d333be/result.json)，19 个模块、1,451 条公开声明、42 个原文用例 |
| 原有声明 | 1,448 项名称、模块、种类及完整类型逐项相同；新增 3 项与证明前冻结的类型一致 |
| 公理审计 | [Audit.lean 输出](../../../../review/char2theta_relative_orders_20261114/delivery/runs/20261114-043823-d1d333be/04-audit.log)，2,654 个声明的传递依赖均在 propext、Classical.choice、Quot.sound 内 |

独立数值核对取 n=1，在环 (ℤ/mℤ)[π]/(π²−2) 上枚举行列式为 1 的二阶矩阵。m=2 得 48，m=4 得 3,072，分别与 q=2、e=2、D=3 的两个有限精度辛群阶一致。

数学源码由 `lake env lean` 作局部诊断；冻结任务逐引理使用 `bash scripts/check.sh --stage progress`，最后运行外部 `checker.py check`。验收使用项目原有的 Lean 4.32.0 与 Mathlib 缓存。

# §4.1.1 末段独立审查

**审查通过。** 在原导子条件及 ψ(1)=i 下，任意秩的四类规范门在格的 delta 基中均有 ℚ(i) 条目。每个正秩下，实 Hadamard 所生成的群含有旧群之外的同一个八阶标量。审查对象为 Lean 4.32.0 的 `Char2Theta/Section4/Q2Gates.lean`，交付源码 SHA-256 为 `422b3d1ce12010954d9e1ecd552488be96ba9f3e6bf84e3775596d0e49e0ef1f`。[原文第 9–10 页](../../Char2Theta.pdf#page=9) · [数学源码](../../../Char2Theta/Section4/Q2Gates.lean)

## 数学与接口

- `residueMatrix` 的第 x 行、第 y 列就是实际格算子作用于 `latticeDelta y` 后在 x 的值。剩余类环是 ℤ₂/2ℤ₂，`parameters` 给出它与 𝔽₂ 的环同构。原文的二进制坐标与所用基相符。
- `wire_phase_apply` 给出第 j 位上的 diag(1,i)。`wireWeyl` 使用同一坐标上参数为 1、−1、1 的三个实际积分根提升。`wire_weyl_apply` 给出的每个二维块是 (1+i)/2 乘以行分别为 (1,1)、(1,−1) 的矩阵。`controlled_gates_apply` 的剪切固定控制位 i，将目标位 j 替换为 xⱼ+xᵢ。另一根提升仅在这两位都为 1 时给出因子 −1。将这三个作用公式用于 delta 基即得 `canonical_generator_entries` 的四类系数。
- `wire_hadamard_apply` 显式给出去相位后的实归一化块。以 C、D 分别记替换前后门集在同一格空间可逆算子群中的生成子群。`real_gate_phase` 证明 (SⱼHⱼ)³=ζ₈I。由原 Weil 像 Gₙ 的四阶标量约束和 ζ₈⁴=−1，得 ζ₈I∈D、ζ₈I∉Gₙ。结合 C≤Gₙ，确实得到 C≠D 及 Gₙ≠D。秩 0 时坐标索引为空，两种门集的生成子群均为平凡群，故群判别使用 0<n。
- 打开 [原文接口](../../../harness/SourceContracts.lean) 的 `Q2WireSource`，逐项核对坐标算式、四类实际提升的矩阵条目及八阶相位见证。归一化取论文指定的 ψ(1)=i，导子采用原先对所有整点量化的等式。独立从 `import Char2Theta` 运行 `lake env lean`，验证矩阵条目的 delta 解释、秩一坐标 Weyl 与既有积分 Weyl 元一致、秩零生成群为平凡群，以及秩二 CNOT 在 (1,0) 上的翻转和 CZ 在 (1,1) 上的负号。Lean 退出码为 0，无诊断。

## 证明基线和交付

逐一比对同一 `prove` 目录下从 0/10 至 10/10 的十一份成功回执、当时源码及最终文件。初始基线一次冻结十个正式定理头，此后十个检查点各增加一个已证目标，每个已收录证明体均与交付版本相同。两次中途未通过的尝试没有推进已证前缀。专项全验收及全项目验收均为 `VERIFIED`。[顺序回执](STATUS.md) · [专项完整验收](../../../../review/char2theta_q2_gates_20261116/prove/runs/20261116-170622-81d130da/result.json) · [全项目验收](../../../../review/char2theta_q2_gates_20261116/delivery/runs/20261116-171010-537a43a1/result.json)

比对前一轮交付，原有 1,508 条目标记录完整相同。新增五个定义及十个定理后共 1,523 项。原有 67 个原文用例内容逐字节保留，三个新用例已随总入口重放。检查器、类型检查程序及公理审计程序与上一轮逐字节相同。原审计遍历 2,987 项声明，传递公理限于 `propext`、`Classical.choice`、`Quot.sound`。[公理审计](../../../../review/char2theta_q2_gates_20261116/delivery/runs/20261116-171010-537a43a1/05-audit.log)

## 审查发现与复核

一处文档问题已修复。总入口导读曾将秩一 Weyl 结果归给新模块，上一轮状态仍将本段列为待办。复核了总入口导读、README 的模块数和入口、总覆盖表、上一轮状态链接及本轮状态。现已分别指向秩一和一般秩成果，与最终源码和验收回执一致。[总入口](../../../Char2Theta.lean) · [覆盖表](../global-review/COVERAGE.md) · [前一轮状态](../q2-weyl/STATUS.md)

独立审查由 Codex 于 2026-11-16 签署。

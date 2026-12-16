# §7.2 分歧二次域的整数坐标、迹与导子

2026-12-12，Round 3 v3 的九个定理通过完整验收（`VERIFIED`）和独立审查（`PASS`）。[完整验收回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/result.json) · [独立审查](REVIEW.md)

对 $F=\mathbb Q_2(\sqrt 2)$，$\varpi=\sqrt 2$ 是素元，$(1,\varpi)$ 是整数环的 $\mathbb Z_2$ 基，扩张次数、分歧指数和剩余次数分别为 $2,2,1$。缩放迹 $\operatorname{Tr}_{F/\mathbb Q_2}((a+b\varpi)/(2\varpi))=b$ 给出自对偶整数格。模二时 $\varpi$ 约化为平方为零的 $\varepsilon$，模四商环有 16 个元素。基域的导子四特征沿缩放迹拉回后，导子为 $4\mathcal O_F$，诱导的二元泛函取第二坐标 $b\bmod 2$。[专著第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [正式源码](../../../Char2Theta/Section4/RamifiedQuadraticCoefficients.lean)

## v3 冻结基线的顺序检查点

十次 `--stage progress` 均为 `STAGE_PASSED`。前九次进度为 `IN_PROGRESS`，最后一次为 `PROOFS_CHECKED`，且 `next = null`。

| 完成数 | 本次证明 | 进度与源码 |
|---|---|---|
| 0/9 | 冻结九个定理头 | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012646-5f9fb9bf/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012646-5f9fb9bf/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 1/9 | `integral_basis` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012723-9cfd8fd7/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012723-9cfd8fd7/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 2/9 | `varpi_uniformizer` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012740-86a32f84/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012740-86a32f84/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 3/9 | `local_parameters` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012755-767fdf45/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012755-767fdf45/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 4/9 | `scaled_trace` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012811-76f3e8cc/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012811-76f3e8cc/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 5/9 | `trace_dual_integers` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012919-ba6ebc8e/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012919-ba6ebc8e/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 6/9 | `mod_two_coordinates` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012938-b754b5af/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012938-b754b5af/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 7/9 | `mod_four_coordinates` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012953-316861ac/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-012953-316861ac/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 8/9 | `psi_conductor` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013009-f9bede2b/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013009-f9bede2b/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 9/9 | `binary_second_coordinate` | [进度回执](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013025-2e7bea17/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013025-2e7bea17/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |

## 完整验收与独立审查

| 验收项 | 结果 |
|---|---|
| 完整 harness | 运行 `20261212-013040-6a08bcfe` 为 `VERIFIED`，九个子进程均以退出码 0 完成。最终进度为 `9/9 PROOFS_CHECKED`，`next = null`。[result.json](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/result.json) · [progress.json](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/progress.json) |
| 原文契约 | `SourceContracts.lean` 的 100/100 条契约通过。Round 2 的 88 条契约构成相同的 38,451 字节前缀，Round 3 追加 12 条，包含域上的 `Algebra.smul_def` 及整数环嵌入与标量作用的相容式。[冻结契约](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/source/harness/SourceContracts.lean) · [重放日志](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/07-source-semantics.log) |
| 传递公理审计 | 审计 3,275 个项目声明（含私有及自动生成的声明），公理白名单为 `{propext, Classical.choice, Quot.sound}`。[审计日志](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/08-audit.log) |
| 模块 SHA-256 | `0f0bcf0f79a68224b732376ddacca3cb3ffae9369505af4242295c85e3ed40f2`。[验收时的源码](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/source/Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) |
| 独立审查 | v3 裁决为 **PASS**，隔离会话为 `01a2667a-12bd-7e52-8823-0b33d8184855`。[REVIEW.md](REVIEW.md) |

v1 审查因 ℤ₂ 标量实例冲突裁决为 **FAIL**。`r • x` 选用了 `QuadraticAlgebra.instSMul`，而 `Algebra.smul_def` 使用 `integralScalars` 的作用。v3 将 `F` 改为普通 `def`，移除 `integralScalars`，由 `integersAlgebra F` 统一给出 ℤ₂ 的作用。独立审查在仅导入 `Char2Theta` 时验证了域上的等式可由 `Algebra.smul_def r x` 证明，整数环嵌入的相容式可由 `rfl` 证明。两项在 `-DwarningAsError=true` 下均以退出码 0 通过。[实例核验](REVIEW.md#实例与现场验证)

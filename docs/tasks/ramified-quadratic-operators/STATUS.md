# §7.2 分歧二次域的秩一格算子

2026-12-12，Round 4 v2 的九个定理通过完整验收（`VERIFIED`）和独立审查（**PASS**）。[完整验收回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/result.json) · [独立审查](REVIEW.md)

对 $F=\mathbb Q_2(\sqrt 2)$、$\varpi=\sqrt 2$、$n=1$，取 $\psi(a+b\varpi)=\chi(b)$，其中 $\chi$ 的导子为四且 $\chi(1)=i$。在有序 delta 基 $(0,\varpi,1,1+\varpi)$ 下，$D_1$ 与 $D_\varpi$ 的对角元分别为 $(1,1,1,-1)$ 和 $(1,-1,i,-i)$。归一化 Fourier 算子 $H$ 满足 $H^2=1$ 与 $D_1HD_1HD_1=H$。规范 Weyl 根词 $x_+(1)x_-(-1)x_+(1)$ 的像恰为 $H$，相位为 $1$。由模四坐标和负长根的共轭公式得到实际 Weil 像 $G_{F,1}=\langle D_1,D_\varpi,H\rangle$。[专著第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [正式源码](../../../Char2Theta/Section4/RamifiedQuadraticOperators.lean)

## v2 冻结基线的顺序检查点

十次 `bash scripts/check.sh --stage progress` 均返回 `STAGE_PASSED`。从 0/9 到 8/9 的进度为 `IN_PROGRESS`，9/9 为 `PROOFS_CHECKED`，且 `next = null`。

| 完成数 | 本次证明 | 进度与源码 |
|---|---|---|
| 0/9 | 冻结九个定理头 | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134327-d86a3dc0/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134327-d86a3dc0/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 1/9 | `orderedPoint_spec` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134356-f4a03df8/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134356-f4a03df8/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 2/9 | `long_one_matrix` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134416-4c63717e/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134416-4c63717e/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 3/9 | `long_varpi_matrix` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134437-b4c37362/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134437-b4c37362/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 4/9 | `fourier_matrix` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134547-987b11a8/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134547-987b11a8/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 5/9 | `gate_relations` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134615-a85e2596/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134615-a85e2596/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 6/9 | `lower_gate` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134634-eef97744/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134634-eef97744/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 7/9 | `canonical_weyl_gate` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134705-6e355931/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134705-6e355931/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 8/9 | `long_gate_coordinates` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134833-ca5e3ded/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134833-ca5e3ded/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 9/9 | `latticeWeilImage_eq_closure` | [进度回执](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134912-0c81406f/progress.json) · [当次源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134912-0c81406f/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |

## 完整验收与独立审查

| 验收项 | 结果 |
|---|---|
| 完整 harness | `20261212-134944-48a992af` 为 `VERIFIED`。九个子进程均以退出码 0 完成，最终进度为 `9/9 PROOFS_CHECKED`。[result.json](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/result.json) · [progress.json](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/progress.json) |
| 原文契约 | `SourceContracts.lean` 的 110/110 条契约在 `-DwarningAsError=true` 下通过。Round 3 v3 的 100 条契约构成逐字节相同的 42,433 字节前缀，Round 4 追加 10 条。[Round 3 v3 冻结契约](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/source/harness/SourceContracts.lean) · [v2 冻结契约](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/source/harness/SourceContracts.lean) · [重放日志](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/07-source-semantics.log) |
| 传递公理审计 | 审计 3,336 个项目声明，含私有声明和自动生成的声明。公理白名单为 `{propext, Classical.choice, Quot.sound}`。[审计日志](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/08-audit.log) |
| 模块 SHA-256 | `4b41313ccef170efe8fe136ff1df588fa443fd7bd378ede65180f61a164249f3`。[验收时的源码](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean) |
| 独立审查 | 隔离会话 `01a268db-8dbe-7d23-a62b-b294ba43f94b` 的裁决为 **PASS**，严重、高、中、低四个等级的发现数均为 0。[REVIEW.md](REVIEW.md) |

v1 在 `SourceContracts.lean:867:2` 用 `obtain ⟨hw, hH⟩` 拆解 `canonical_weyl_gate` 时，`isDefEq` 达到 200,000 heartbeats 上限。v2 的同一契约用 `let h := canonical_weyl_gate χ h₀ hi` 绑定结论，以 `h.1` 和 `h.2` 给出根词等式、Fourier 算子等式及其在实际像中的见证。[v1 诊断](../../../../review/char2theta_ramified_quadratic_operators_20261212/prove/runs/20261212-042616-63e2a5cb/07-source-semantics.log) · [v2 契约](../../../harness/SourceContracts.lean#L865)

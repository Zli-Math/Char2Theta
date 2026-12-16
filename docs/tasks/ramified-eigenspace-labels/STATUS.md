# §6.3 分歧情形的中心特征与格特征空间

2026-12-13，Round 6 v3 的八个定理通过完整验收（`VERIFIED`）。隔离独立审查结论为 **PASS**，发现数为 0。[完整验收回执](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/result.json) · [独立审查](REVIEW.md)

令 $e$ 为分歧指数，$q$ 为剩余域的阶，$m=\lfloor e/2\rfloor$，$h=e-m$。在 $R=\mathcal O/2\mathcal O$ 上，理想层 $J=\varpi^mR$ 与 $B=\varpi^hR$ 关于二元配对互为零化子。取 $S=\mathcal O/\mathfrak m^m$，标签 $\ell\in S^{2n}$ 与中心位移 $D(u,v)=Z_uX_v$（$u,v\in B^n$）的复特征一一对应。原格空间是这 $q^{2nm}$ 个非零共同特征空间 $V_\ell$ 的内直和。每块复维数为 $q^{n(h-m)}$，即偶数 $e$ 时为 $1$，奇数 $e$ 时为 $q^n$。[专著第 21–22 页](../../Char2Theta_monograph_68p.pdf#page=21) · [正式源码](../../../Char2Theta/Section3/RamifiedEigenspaceLabels.lean)

## 冻结基线的顺序检查点

v3 的九次 `bash scripts/check.sh --stage progress` 均返回 `STAGE_PASSED`。0/8 至 7/8 的进度为 `IN_PROGRESS`，8/8 为 `PROOFS_CHECKED`，且 `next = null`。

| 完成数 | 本次证明 | 进度与源码 |
|---|---|---|
| 0/8 | 冻结八个定理头 | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261212-235937-8bb82051/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261212-235937-8bb82051/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |
| 1/8 | `mutual_annihilators` | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000003-cf183f2a/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000003-cf183f2a/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |
| 2/8 | `layer_displacement` | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000143-20bccbe5/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000143-20bccbe5/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |
| 3/8 | `labelChar_of_lift` | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000224-007f81b8/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000224-007f81b8/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |
| 4/8 | `label_count` | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000414-cd4b9e07/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000414-cd4b9e07/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |
| 5/8 | `labelChar_bijective` | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000450-848b59a0/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000450-848b59a0/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |
| 6/8 | `weight_finrank` | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000637-d4dd70d1/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000637-d4dd70d1/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |
| 7/8 | `weight_ne_bot` | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000722-c0d0ce61/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000722-c0d0ce61/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |
| 8/8 | `weights_internal` | [进度记录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000923-2594df9d/progress.json) · [当次源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-000923-2594df9d/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |

## 完整验收与独立审查

| 验收项 | 结果 |
|---|---|
| 完整 harness | 运行 `20261213-001039-26373d80` 返回 `VERIFIED`，9 个子进程均以 0 退出。最终环境核准 8/8 个定理。[result.json](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/result.json) · [最终进度](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/progress.json) |
| 原文契约 | `SourceContracts.lean` 在 `-DwarningAsError=true` 下通过 130/130 条契约。Round 5 的 120 条契约共 49,275 字节，逐字节构成 v3 文件前缀。本轮追加 10 条。[Round 5 冻结契约](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/source/harness/SourceContracts.lean) · [v3 冻结契约](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/source/harness/SourceContracts.lean) · [重放日志](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/07-source-semantics.log) |
| 契约修正 | v1 在第 977 行编译私有辅助定义 `scaled` 时报告缺少 `noncomputable`。在形式化阶段改为 `private noncomputable def scaled` 后重新冻结，v3 已通过该项检查。[v1 编译诊断](../../../../review/char2theta_ramified_eigenspace_labels_20261212/prove/runs/20261212-235142-aa7e3356/07-source-semantics.log) · [v3 验收回执](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/result.json) |
| 传递公理审计 | 审计覆盖 3,457 个项目声明，包括私有和自动生成的声明。公理依赖限于 `{propext, Classical.choice, Quot.sound}`。[审计日志](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/08-audit.log) |
| 独立审查 | 隔离会话 `01a26b18-4b1e-78e2-b83e-f44f85561595` 的裁决为 **PASS**，发现数为 0。[REVIEW.md](REVIEW.md) |
| 模块 SHA-256 | `0dc0258c50835894004ab4f0953efc504e06f575769fda22ee034bab18fef1e5`。[验收时的源码](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/source/Char2Theta/Section3/RamifiedEigenspaceLabels.lean) |

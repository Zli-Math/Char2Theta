# §6.3 分歧惯性群与标签运输

2026-12-14，Round 7 v3 的九个定理通过完整验收（`VERIFIED`）。隔离独立审查结论为 **PASS**，无阻塞问题，有两项非阻塞观察。[完整验收回执](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-231320-2e02f53c/result.json) · [独立审查](REVIEW.md)

任务 `ramified-inertia-transport` 对应 [68 页专著第 22 页 §6.3 式 (6.7)](../../Char2Theta_monograph_68p.pdf#page=22)。证明模块为 [`Char2Theta/Section3/RamifiedInertiaTransport.lean`](../../../Char2Theta/Section3/RamifiedInertiaTransport.lean)，证明会话使用 `gpt-6.3-astra` / `ultra`。[本轮计划](PLAN.md) · [第六轮标签与特征空间](../ramified-eigenspace-labels/STATUS.md)

沿用第六轮的 $m=\lfloor e/2\rfloor$、$h=e-m$、$R=\mathcal O/2\mathcal O$ 和 $S=\mathcal O/\varpi^m\mathcal O$。令 $q$ 为剩余域的阶，$g=p(\tilde g)=\left(\begin{smallmatrix}A&U\\ C&D\end{smallmatrix}\right)$，取 $2\delta=\varpi^{2h}$。对 $z=(u,v)$，位移 $D(z)=Z_uX_v$ 在 $\tau_L(\tilde g)$ 共轭下变成 $\psi(Q_0(z)-Q_0(gz))D(gz)$，其中 $Q_0(z)=u^Tv$。在 $z=\varpi^h w$ 上，平方伴随 $T$ 把对角项 $d(g)=(\operatorname{diag}(A^TC),\operatorname{diag}(U^TD))^T$ 化为线性相位。对源标签和目标标签的任意整数提升 $a,b$，下式给出运输判据，其中右侧在 $R^{2n}$ 中计算。

$$
\tau_L(\tilde g)V_{\bar a}=V_{\bar b}
\quad\Longleftrightarrow\quad
\varpi^h(g^Tb-a)=T(\delta d(g)).
$$

取 $b=a$ 得到惯性群 $I_{\bar a}$ 的成员判据。标签运输在 $S^{2n}$ 上具有传递性，左陪集与标签一一对应，故 $[\widetilde K:I_\ell]=q^{2nm}$。惯性群表示与诱导同构留给[下一轮](../monograph-roadmap/ROADMAP.md)。

## 冻结版本

- [v1](../../../../review/char2theta_ramified_inertia_transport_20261213/prove/) 在模块顶层打开 `BorelTopology` 和 `Classical`。加入位移共轭定理后，导出 `.olean` 约需 400 秒。
- [v2](../../../../review/char2theta_ramified_inertia_transport_v2_20261213/prove/) 显式引入 `[MeasurableSpace (Fin n → F)]` 和 `[BorelSpace (Fin n → F)]`，将理想层、混合项和相位化简三条纯代数定理排在位移共轭之前。Lean 自动为定理引入了冻结命题中没有的实例参数。
- [v3](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/) 在 `mixed_vanish` 前用局部 `omit` 省略有限维及两个可测空间参数，在 `phase_sign` 前只省略两个可测空间参数。第 4 至 9 条保留三个参数。v1、v2 快照原样保留。

## 冻结基线的顺序检查点

建基线后，十次 `bash scripts/check.sh --stage progress` 均返回 `STAGE_PASSED`。0/9 至 8/9 的进度为 `IN_PROGRESS`，9/9 为 `PROOFS_CHECKED`，且 `next = null`。

| 完成数 | 本次证明或操作 | 运行 ID（进度记录）与源码 |
|---|---|---|
| 0/9 | 冻结九个定理头（`BASELINE_CREATED`） | [`20261213-142735-0db32258`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142735-0db32258/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142735-0db32258/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 0/9 | 首轮进度检查 | [`20261213-142754-757c369e`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142754-757c369e/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142754-757c369e/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 1/9 | `layer_square` | [`20261213-142814-7a682a25`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142814-7a682a25/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142814-7a682a25/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 2/9 | `mixed_vanish` | [`20261213-142831-2f120a5e`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142831-2f120a5e/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142831-2f120a5e/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 3/9 | `phase_sign` | [`20261213-142945-04ed05b8`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142945-04ed05b8/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-142945-04ed05b8/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 4/9 | `displacement_conjugate` | [`20261213-143009-82626c14`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-143009-82626c14/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-143009-82626c14/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 5/9 | `transport_iff` | [`20261213-145149-386b8452`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-145149-386b8452/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261213-145149-386b8452/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 6/9 | `transport_spec` | [`20261214-210142-0cfde7bf`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-210142-0cfde7bf/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-210142-0cfde7bf/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 7/9 | `mem_inertia_iff` | [`20261214-210505-d471ce6d`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-210505-d471ce6d/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-210505-d471ce6d/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 8/9 | `transport_transitive` | [`20261214-224211-7c19cab1`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-224211-7c19cab1/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-224211-7c19cab1/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |
| 9/9 | `inertia_index` | [`20261214-230637-c9b7d2af`](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-230637-c9b7d2af/progress.json) · [当次源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-230637-c9b7d2af/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |

## 完整验收与独立审查

| 验收项 | 结果 |
|---|---|
| 完整 harness | 运行 `20261214-231320-2e02f53c` 返回 `VERIFIED`。九个子进程均以 0 退出，无超时。静态覆盖与最终环境均核准 34 个模块，最终环境核准 9/9 个定理。[result.json](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-231320-2e02f53c/result.json) · [最终进度](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-231320-2e02f53c/progress.json) |
| 原文契约 | `SourceContracts.lean` 在 `-DwarningAsError=true` 下通过 139/139 条契约。第六轮的 130 条契约共 52,791 字节，逐字节构成 v3 文件前缀。本轮追加 9 条。[第六轮冻结契约](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/source/harness/SourceContracts.lean) · [v3 冻结契约](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/source/harness/SourceContracts.lean) · [重放日志](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-231320-2e02f53c/07-source-semantics.log) |
| 传递公理审计 | 审计覆盖 3,522 个项目声明，包括私有和自动生成的声明。传递公理依赖限于 `{propext, Classical.choice, Quot.sound}`。[审计日志](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-231320-2e02f53c/08-audit.log) |
| 独立审查 | Codex 隔离会话 `01a27528-db87-7ea1-a73c-6555eef62d69` 使用 `gpt-6.3-astra` / `ultra`，裁决为 **PASS**。审查核对原文、源码、实例、冻结材料和已有验收回执，未重跑完整 harness。[REVIEW.md](REVIEW.md) |
| 模块 SHA-256 | `2cd131bdc8bb503b0d5a0cff17bdd063a3ded19cf2cc6401d1f051798dc28b6b`。[验收时的源码](../../../../review/char2theta_ramified_inertia_transport_v3_20261213/prove/runs/20261214-231320-2e02f53c/source/Char2Theta/Section3/RamifiedInertiaTransport.lean) |

### 两项非阻塞观察

1. [冻结任务清单](../../../harness/tasks/ramified-inertia-transport.json) 的 `description` 仍写 `Round 7 v2`，进度记录沿用这段文字。活动路径、冻结头、验收源码及回执均对应 v3。为保持验收依据不变，本次未改动冻结清单，仅在[任务登记表](../../../harness/tasks.json)中将状态更新为 `proved`。
2. [计划](PLAN.md)按原书的 $e>1$ 描述契约，实际九条契约和定理覆盖一般分歧指数及任意秩。计划用维数证明逆向包含，实际证明用可逆线性映射及其逆映射直接建立双向包含。标签唯一性来自内直和独立性与各权空间非零。

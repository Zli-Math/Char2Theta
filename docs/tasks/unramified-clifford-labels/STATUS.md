# §7.2 非分歧 Weil 像的 Clifford 标签与真包含

[68 页专著第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [正式源码](../../../Char2Theta/Section4/UnramifiedCliffordLabels.lean) · [独立审查](REVIEW.md)

设 $F/ℚ₂$ 非分歧，剩余域为 $k$，剩余次数为 $f$，辛秩 $n≥1$。在同一组 Pauli 坐标中，嵌入的 Weil 算子的二元辛标签等于其剩余域约化经限制标量得到的标签。标签像恰由保持 $k$ 线性的二元辛变换组成。取 $ψ₀(1)=i$，每个源 Weil 矩阵都属于标准 $nf$ 比特有限 Weil 群 $G_{nf}$。当 $f>1$ 时，提升一个像外标签即得 $G_{F,n} ⊊ G_{nf}$，且源群在酉 Clifford 正规化群及其射影商中的像也分别是真子群。

## 同一 prove 基线的检查点

| 完成数 | 本次证明 | 进度与源码 |
|---|---|---|
| 0/8 | 冻结八个定理头 | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-153551-822eae11/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-153551-822eae11/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |
| 1/8 | `cliffordEmbedding_spec` | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-153916-4c6ecff2/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-153916-4c6ecff2/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |
| 2/8 | `projectiveSymplectic_cliffordEmbedding` | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154156-e8f6e695/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154156-e8f6e695/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |
| 3/8 | `cliffordEmbedding_label_range` | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154404-cea20301/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154404-cea20301/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |
| 4/8 | `mem_residue_label_range_iff` | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154447-e3cba3fd/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154447-e3cba3fd/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |
| 5/8 | `exists_clifford_lift_outside_weil` | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154713-6844d161/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154713-6844d161/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |
| 6/8 | `cliffordEmbedding_ranges_lt_top` | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154957-3d47d7f0/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-154957-3d47d7f0/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |
| 7/8 | `weilMatrix_mem_q2_range` | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-210553-847dbc20/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-210553-847dbc20/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |
| 8/8 | `cliffordEmbedding_range_lt_q2` | [回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-210843-710f2e8b/progress.json) · [实际源码](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-210843-710f2e8b/source/Char2Theta/Section4/UnramifiedCliffordLabels.lean) |

| 验收项 | 结果 |
|---|---|
| 完整 harness | [`20261211-211640-95c529aa/result.json`](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-211640-95c529aa/result.json)，退出码 0，`VERIFIED`。八个定理全部通过，[最终进度](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-211640-95c529aa/progress.json)为 `PROOFS_CHECKED`，`next = null` |
| 原文契约 | [88/88 通过](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-211640-95c529aa/07-source-semantics.log)，含 82 项既有用例和 6 项新增用例 |
| 传递公理审计 | [3,174 个声明](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-211640-95c529aa/08-audit.log)，白名单为 `propext`、`Classical.choice`、`Quot.sound` |
| 模块 SHA-256 | `3c57c69d337b9007235b3f827a783eff04bd3a93c09973eaa8fdefd6d0764492` |
| 独立审查 | [通过（PASS）](REVIEW.md)，一个定义和八个定理均与计划及原文相符。隔离会话 `01a26548-991a-75e0-8605-415de2fc2acc` |

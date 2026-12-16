# §7.2 非分歧剩余域辛群的严格嵌入

[68 页专著第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [正式源码](../../../Char2Theta/Section4/UnramifiedSymplecticStrict.lean) · [独立审查](REVIEW.md)

设 $F/ℚ₂$ 非分歧，剩余域为 $k$，剩余次数 $f>1$，辛秩 $n≥1$。对满足式 (1.2) 的加法特征，限制标量给出与原 Pauli 标签作用相容的单射 $Sp_{2n}(k) ↪ Sp_{2nf}(𝔽₂)$。两群的阶严格不等，因此该单射的像是真子群。实际 Weil 算子的 Clifford 共轭作用与此嵌入的逐标签比较列入后续任务 `unramified-clifford-labels`。

## 同一 prove 基线的检查点

| 完成数 | 本次证明 | 进度与源码 |
|---|---|---|
| 0/6 | 冻结六个定理头 | [回执](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-143425-f6f668d3/progress.json) · [实际源码](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-143425-f6f668d3/source/Char2Theta/Section4/UnramifiedSymplecticStrict.lean) |
| 1/6 | `residueLabelCoordinates_pauli` | [回执](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-143703-c8cef34a/progress.json) · [实际源码](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-143703-c8cef34a/source/Char2Theta/Section4/UnramifiedSymplecticStrict.lean) |
| 2/6 | `residueLabelCoordinates_pairing` | [回执](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-143755-edfcf643/progress.json) · [实际源码](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-143755-edfcf643/source/Char2Theta/Section4/UnramifiedSymplecticStrict.lean) |
| 3/6 | `exists_residue_symplectic_lift` | [回执](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-143952-86ef86fc/progress.json) · [实际源码](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-143952-86ef86fc/source/Char2Theta/Section4/UnramifiedSymplecticStrict.lean) |
| 4/6 | `residue_symplectic_lift_injective` | [回执](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144029-94f57d1c/progress.json) · [实际源码](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144029-94f57d1c/source/Char2Theta/Section4/UnramifiedSymplecticStrict.lean) |
| 5/6 | `residue_symplectic_card_lt` | [回执](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144247-131b4498/progress.json) · [实际源码](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144247-131b4498/source/Char2Theta/Section4/UnramifiedSymplecticStrict.lean) |
| 6/6 | `residue_symplectic_strict` | [回执](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144334-f3f9c278/progress.json) · [实际源码](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144334-f3f9c278/source/Char2Theta/Section4/UnramifiedSymplecticStrict.lean) |

| 验收项 | 结果 |
|---|---|
| 完整 harness | [`20261211-144801-f7877a76/result.json`](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144801-f7877a76/result.json)，退出码 0，`VERIFIED` |
| 原文契约 | [82/82 通过](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144801-f7877a76/07-source-semantics.log)，含 79 项既有用例和 3 项新增用例 |
| 传递公理审计 | [3,134 个声明](../../../../review/char2theta_unramified_symplectic_strict_20261211/prove/runs/20261211-144801-f7877a76/08-audit.log)，白名单为 `propext`、`Classical.choice`、`Quot.sound` |
| 模块 SHA-256 | `193ff2a2461dbaae56bdfea2705b0975d75e4b7c77b464939e2e888520e104f8` |
| 独立审查 | [通过](REVIEW.md)，六项数学陈述和证明均通过核验 |

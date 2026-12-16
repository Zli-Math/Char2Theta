# §7.2 非分歧剩余域辛群严格嵌入独立审查

**2026-12-11 独立审查通过。** 对任意满足原文导子条件的字符，在 `e = 1`、`0 < n`、`1 < residueDegree F` 下，交付定理给出原 Pauli 标签上的剩余域辛群作用，并证明同一个群同态单射且像为真子群。六个证明、79 项既有契约及 3 项新增契约均通过核验。发现一处低严重度的文档问题。

## 版本与范围

| 核验对象 | 版本或标识 |
|---|---|
| 任务与工具链 | `unramified-symplectic-strict`，Lean 4.32.0（`8c9756b28d64dab099da31a4c09229a9e6a2ef35`），Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` |
| 交付模块 | `Char2Theta/Section4/UnramifiedSymplecticStrict.lean`，SHA-256 `193ff2a2461dbaae56bdfea2705b0975d75e4b7c77b464939e2e888520e104f8` |
| 68 页专著 | 第 6、20、21、23 页，PDF SHA-256 `4acd884e7c9fda1a62edca03072c181ec03fd405f2983efc0eb66a0f80045a10` |
| 冻结与完整验收 | `prove/baseline.json` 的 SHA-256 为 `f1b5079f2d585410baf296e78942f3156f43fd942686284ca4a73afa6d28f83d`。最终运行 `20261211-144801-f7877a76`，状态 `VERIFIED` |

按任务计划和清单复核第 23 页 §7.2 第一段括号内的严格包含。该段另述实际 Weil 像的 Clifford 共轭作用，计划将其与本次嵌入的逐标签相容性列入后续任务 `unramified-clifford-labels`。

## 数学与证明

- **假设与坐标。** 第 6 页 §1.3 的式 (1.2) 要求使所有 `x ∈ 𝒪` 都满足 `ψ(a*x) = 1` 的 `a` 恰组成 `4𝒪`。从总入口展开 `HasConductorFour` 和 `conductorSet` 得到这一量词。模块第 21 行的 `residueLabelCoordinates` 用非分歧同构把两个剩余域分量送回 `R`，由 `d = ef` 和 `e = 1` 识别 `dn = nf`。它把格标签 `(u,v)` 依次送为平移坐标 `pauliCoordinates(v)`、对偶调制坐标 `pauliDualCoordinates(u)`。第 37 行的定理对每个 `FullPauli` 元素调用 `fullPauliToPauli_label` 验证该次序。
- **字符与符号。** 第 20 页式 (6.2) 由 `ψ(2a) = (−1)^λ(ā)` 决定交换相位。Lean 的 `characterModTwo` 将 `a ↦ ψ(2a)` 下降到商环，`binaryCharacter` 将其写为二元线性泛函。第 61 行的定理把二元辛配对等同于该泛函作用在原配对上。原配对展开为 `v.1 · w.2 − w.1 · v.2`，证明在两次应用坐标对偶关系后才用特征二将减号化为加号。
- **指定作用与单射。** 第 33 行的 `ActsOnResidueLabels` 对所有矩阵 `g` 和所有标签 `v` 要求 `ι(g)(C v) = C(g v)`。第 85 行从原作用限制标量，经 `C` 共轭并取矩阵，利用配对保持证明矩阵属于目标辛群。第 124 行用 `C` 的单射性恢复源作用，再从作用恢复源矩阵。因而该单射实现原来的逐标签作用。
- **严格性。** 第 136 行按第 21 页推论 6.4 式 (6.5) 比较群阶。将源乘积中第 `j` 个奇因子对应到目标的第 `fj` 个（从 1 计），余下因子至少为 1。由正秩及 `f > 1` 有 `fn² < (nf)²`，二的幂因子给出严格不等式。纯阶数引理适用于任意分歧指数。第 175 行的最终定理显式带回 `ψ`、`hψ`、`he`、`hn`、`hf`。若其像为全群，该单射即给出双射，与阶数严格不等矛盾，故 `ι.range < ⊤`。

## 冻结与顺序检查点

计划中的两个定义与交付源码一致。`headers.lean.inc` 中六个命题的绑定器及结论均与交付定理头对应，顺序与清单一致。逐份读取 `progress.json` 及同次运行的模块原始字节，以交付文件为底稿，仅将当时待证的证明体恢复为冻结的 `by done`。所得文件与每份快照逐字节相同，涵盖定义、定理头、已完成的证明体和空白。

| 进度 | 首次取得该进度的运行 | 本步完成项 |
|---|---|---|
| 0/6 | `20261211-143425-f6f668d3` | 六个初始证明体均为 `by done` |
| 1/6 | `20261211-143703-c8cef34a` | `residueLabelCoordinates_pauli` |
| 2/6 | `20261211-143755-edfcf643` | `residueLabelCoordinates_pairing` |
| 3/6 | `20261211-143952-86ef86fc` | `exists_residue_symplectic_lift` |
| 4/6 | `20261211-144029-94f57d1c` | `residue_symplectic_lift_injective` |
| 5/6 | `20261211-144247-131b4498` | `residue_symplectic_card_lt` |
| 6/6 | `20261211-144334-f3f9c278` | `residue_symplectic_strict` |

重复记录的 0/6、2/6、4/6 均与各自首次快照一致。首次 6/6 和最终完整验收的模块均与交付文件逐字节相同，最终进度为 `PROOFS_CHECKED`，下一目标为空。

## 契约与公理

- **79 项旧契约。** 直接以二进制读取上次交付的整个 `char2theta_finite_images_20261120/delivery/source/harness/SourceContracts.lean`。其 33,849 字节与当前文件开头的 33,849 字节完全相同，SHA-256 为 `ce15b79e31d23a1babea67ebbe70767dffd9903cd5e560667acd6359c224d603`。该前缀含 79 个 `example`，其后恰有 3 个。当前完整文件与本任务冻结副本也逐字节相同。
- **3 项新契约。** `SourceContracts.lean` 从总入口 `import Char2Theta` 取得新模块。第 645、652 行的用例直接调用标签和配对定理。第 657 行调用 `residue_symplectic_strict`，从同一见证取出对所有 `g,v` 的作用等式、单射性及真像。三个用例都以原 `ψ` 和导子假设实例化。
- **实际检查。** 独立运行 `lake env lean -DwarningAsError=true Char2Theta/Section4/UnramifiedSymplecticStrict.lean`，退出 0。经总入口对六个定理逐一执行 `#print axioms`，每项恰列 `propext`、`Classical.choice`、`Quot.sound`。独立运行 `lake env lean` 检查冻结的 `prove/Audit.lean`，退出 0，涵盖 3,134 个声明，包括私有及生成声明。三个指定 Lean 文件中均未发现 `sorry`、`admit` 或自定义公理声明。
- **契约重放与完整回执。** 独立运行 `lake env lean -DwarningAsError=true harness/SourceContracts.lean`，82 项用例全部通过，退出 0。最终 `result.json` 记录九个阶段全部退出 0。`07-source-semantics.log` 为空，对应事件记录同样以警告视为错误的方式检查冻结契约成功。`08-audit.log` 明列上述三项许可公理，与独立审计相符。项目级 `lake build` 的结果取自该次回执。

## 问题与未核事项

**低严重度文档问题。** `harness/SourceContracts.lean:3` 的文件总说明只标示旧版第 2–10 页。第 633 行已经正确标注新版第 20、23 页，但只读文件开头会遗漏新增契约的来源。可在后续文档维护时将总说明扩及两个版本。此问题不影响契约类型或证明。

本任务验收范围内没有待核事项。六个证明分别承担坐标识别、配对、构造、忠实性、计数和最终合成，未发现需要合并的重复证明。

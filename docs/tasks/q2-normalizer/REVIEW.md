# §4.1 式 (4.1) 后三式独立审查

**结论**　三式通过数学审查。在原文的正秩与导子条件下，实际 Weil 矩阵在标准 Pauli 矩阵上的共轭给出 `Gₙ/μ₄ ≃ Aut_Z(Pₙ)`，整个酉正规化子满足 `Clₙ = U(1)Gₙ`，且 `Clₙ/U(1) ≃ Gₙ/μ₄` 在每个 Weil 代表元上取规定值。七个定理均由 Lean 核查，传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。确认一项中等程度的流程差异，影响对冻结历史的表述。

## 版本与资料

原文为 2026-10-09 版 `docs/Char2Theta.pdf`，第 2–9 页，SHA-256 为 `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。独立查看了第 9 页原版图像，包括 §4.1.1 的起始位置。本轮 Git 基点为 `288ff63f6711a7eff0ad44c3617587c31714f940`，被审工作树含未提交修改。以最终工作树及外部交付快照锁定版本。`Char2Theta/Section4/Q2Normalizer.lean` 的 SHA-256 为 `75aa66c2d038d7bd234f23ec756876969d47ab60e128fbe34b6a63dfba0d404d`，工作树、`stage-7/source`、`delivery/source` 中该文件逐字节相同。工具链为 Lean 4.32.0，Mathlib 为 `81a5d257c8e410db227a6665ed08f64fea08e997`。

## 群、箭头与证明

| 原文对象或断言 | 从源码及独立调用核实的含义 |
|---|---|
| `Gₙ` 和 `Pₙ` | `Section3/Heisenberg.lean` 第 1353 行取格表示 `tauL` 的可逆算子像。式 (4.1) 左箭头复合包含等于原格上的 `pauliOperator`，右箭头回到原系数环后等于实际模二约化。`Q2Normalizer.lean` 第 18–64 行把同一格空间送入标准计算基，并证明每个 Pauli 元素逐个对应第一章的矩阵 `iˢXₐZᵦ`。 |
| `Clₙ` 与 `Aut_Z(Pₙ)` | `Section1/Clifford.lean` 第 194–235、515、1209–1234 行分别给出忠实 Pauli 矩阵像、全体酉矩阵内的正规化子、对中心每个元素均为恒等的自同构群、以及 `U P U⁻¹` 的共轭公式。中心逐点固定的定义遍历四个相位，`Pauli.mem_center_iff` 给出中心全体。 |
| `Gₙ/μ₄ ≃ Aut_Z(Pₙ)` | `Q2Normalizer.lean` 第 67、87、129、172 行由两条正合列计算阶数，由协变性、Pauli 交换子代数与有限阶推出矩阵酉性，再构造忠实包含。共轭作用核等于整个 `Gₙ` 的中心，`Q2Clifford.center_eq_mu4` 在原算子群中识别为全部四次单位根标量。除以核后的单射由有限群阶数相等推出满射。独立探针取任意中心逐点固定的自同构 α，得到一个实际 Weil 元素 g，使所有 x 同时满足 `ρ(g)P(x)ρ(g⁻¹)=P(αx)`。 |
| `Clₙ = U(1)Gₙ` | 第 235 行比较同一矩阵环中的集合。对任意正规化子元素选取诱导同一自同构的 Weil 元素，两者之商属于 `cliffordAction_ker`，即单位圆标量。反包含由标量与实际 Weil 矩阵相乘得到。独立探针从任意 `U : Clifford n` 提取了两个因子。 |
| `Clₙ/U(1) ≃ Gₙ/μ₄` | 第 260 行使用两个实际共轭商同构的合成。对每个 `g`，忠实包含给出矩阵等于 `ρ(g)` 的 `U`，所得同构把 `[U]` 送到 `[g]`。独立探针在两边实际商群验证逆向代表元公式，并将 `g ∈ Z(Gₙ)` 展开为存在 `z⁴ = 1` 且 `g = zI`。 |

全局条件来自原文第 3 页 §1.3。`HasConductorFour` 量化全部整数并规定湮灭子为 `4𝒪`。秩取 `0 < n`。酉性、有限性、核和满射性在证明中导出。第 9 页的 `ψ(1)=i` 从 §4.1.1 起使用。本轮三式的成立适用于原导子条件下的每个 ψ。

## 旧交付复核范围

将 `char2theta_q2_clifford_20261116/delivery` 与本轮 `char2theta_q2_normalizer_20261116/delivery` 逐项比较。旧的 21 个数学模块逐字节相同，原有 1,484 个目标的完整冻结记录逐项相同，含种类、模块、全名和精化后的类型。旧版 56 个原文调用在当前总入口上独立重放通过。原审计、检查器、依赖锁和 PDF 均逐字节比对通过。

| 页码 | 对照原文与公开调用的范围 |
|---|---|
| 2–3 | Pauli 相位和有序乘法、(1.1) 两个实际箭头、(1.2) 的整环量词、正秩二重覆盖以及原格表示。 |
| 4–5 | (2.1) 的平移与相位、(2.2) 的三类规范根公式、(2.3) 的 Fourier 核、格空间的不可约性及维数、(2.6) 的实际商和全局测试函数上的固定向量。 |
| 6–8 | 有限扩张不分裂及复系数上同调类；(3.1) 的两步商、(3.2) 的对偶坐标作用，定理 3.2–3.3 的实际像及奇偶标量，(3.6)–(3.7) 的阶数与有限表示核，定理 3.5 的分量数和维数。 |
| 9 | (3.8) 的 `Hom_N` 空间及等变张量评价、射影下降障碍、(4.1) 的 Pauli 与约化箭头和四阶标量中心，以及本轮三个结论。 |

这里复核既有原文接口和声明的继承，并逐段读了本轮新增证明。旧的分析、算术等辅助引理没有逐行重新手审。旧覆盖表已明确，(2.5) 的特定块分解及 `K̃(4)` 的固定空间为零未单独包装，(3.3)–(3.5) 的 Hilbert 符号与迹公式未逐式形式化。分歧惯性群与扩张余循环由原文留待确定。§4.1.1 及以后位于本轮范围外。

## 已确认的流程差异与机械验收

**中等，冻结流程。** `AGENTS.md` 第 10–13 行规定形式化后冻结，并在证明阶段只编辑列明的证明体。`stage-0/baseline.json` 实际为 `integrity` 模式，`editable_proofs` 为空。当时数学模块有四个定义；七个结论已经作为 `Q2NormalizerTargets` 的 `Prop` 在外部冻结，受保护任务文件也已有完整具名顺序。逐项比对七份绑定参数与结论正文，同最终定理完全对应，差别限于空白和未用参数名前的下划线。随后每个 `stage-i` 的 `prove` 基线都已含第 i 项证明。各阶段源码保留前序证明，原文调用每阶段增加一个，进度回执依次给出 1 至 7 项已核查。对历史的准确表述是先冻结全部原文命题，再逐条加入具名定理并验收。七个具名定理在同一份初始 `prove` 基线下只改证明体，这一更严格的流程在本轮未执行。此差异不涉及最终命题与公理。后续按该项目约定执行时，应在首个证明前保存含所有正式定理头的 `prove` 基线。

所有回执目录位于 `../review/char2theta_q2_normalizer_20261116/`。零证明基线运行号为 `20261116-140551-0700ca76`；七个逐项进度运行号依次为 `20261116-141101-7f9cdbaa`、`20261116-141342-5e2dade0`、`20261116-141653-10fcd736`、`20261116-142004-652988a7`、`20261116-142313-3d4dd145`、`20261116-142548-d6d7923e`、`20261116-142826-73ab76fd`。已核对各阶段的源码、目标、完成顺序及每条证明的传递公理。

专项完整回执 `stage-7/runs/20261116-142832-7b0e721b/result.json` 与总入口回执 `delivery/runs/20261116-143201-88a5c0d0/result.json` 均为 `VERIFIED`。总入口的导入检查、构建、目标环境、原文调用与原审计均以退出码 0 结束，涵盖 23 个模块、1,495 个目标、63 个原文调用。构建日志记录 3,829 项构建工作，公理日志记录 2,856 个项目声明，含私有及生成声明。旧交付在本次修改前的 `20261116-135719-f68b6f55` 回执也已核实，结果为 `VERIFIED`。

## 独立执行

在项目根目录实际运行以下核查，使用项目已安装的 Lean 及依赖。PDF 通过 Ghostscript 提取第 2–9 页，另以 `pdftoppm` 渲染第 9 页。LSP 未用于本次独立审查。原文、源码与哈希的比较使用只读操作，额外调用写入项目外临时目录。

```text
gs -q -dBATCH -dNOPAUSE -sDEVICE=txtwrite -dFirstPage=2 -dLastPage=9 -dTextFormat=3 -sOutputFile=/private/tmp/q2normal.Qy4TVt/indep-original-pages.txt docs/Char2Theta.pdf
pdftoppm -f 9 -l 9 -scale-to 1150 -png -singlefile docs/Char2Theta.pdf /private/tmp/q2normal.Qy4TVt/indep-page9
python3 /private/tmp/q2normal.Qy4TVt/IndependentSnapshots.py
lake env lean -DwarningAsError=true ../review/char2theta_q2_clifford_20261116/delivery/source/harness/SourceContracts.lean
lake env lean -DwarningAsError=true /private/tmp/q2normal.Qy4TVt/IndependentPauliReview.lean
lake env lean -DwarningAsError=true Char2Theta/Section4/Q2Normalizer.lean
```

上述命令最终均以退出码 0 结束。独立 Lean 探针含四个数学用例、一个标量子群定义等式和七条 `#print axioms`。探针调试时显式指定了 Pauli 元素类型、使用项目的正规标量子群实例，并统一了商映射的记号。针对最终源码的关键词扫描未匹配到 `sorry`、`admit`、`axiom`、`native_decide`。本轮审查看过完整构建回执，另用已有依赖直接检查了新增文件；没有独立冷构建全部依赖。

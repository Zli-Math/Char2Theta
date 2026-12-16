# 68 页本的形式化路线

§7.2 的前五轮及 §6.3 的特征空间、惯性群判据和[具体不可约分量](../ramified-constituents/STATUS.md)已有对应模块。下一步是惯性群延拓和诱导。页码采用 [68 页本](../../Char2Theta_monograph_68p.pdf) 的印刷页码。扩展前的[逐条对照](CONCORDANCE.md)与[当前覆盖表](../global-review/COVERAGE.md)分别记录历史范围及新增结论。

## 前五轮

| 顺序与清单 ID | 原文与前置 | 本轮可验收的结果 |
|---|---|---|
| 1 · `unramified-symplectic-strict` | p. 23，§7.2 首段。沿用 `Section4.FiniteImages`，其中 `e=1, f>1, n>0` | 在已选的对偶二进坐标识别剩余域标签，证明标签映射保持二元辛配对，是群同态且单射；用一个不保持剩余域标量的二元辛变换证明像为真子群。声明头和实际坐标见[首轮计划](../unramified-symplectic-strict/PLAN.md)。 |
| 2 · `unramified-clifford-labels` | p. 23，同一段。依赖第 1 轮与 `Unramified.pauli_exact`、`pauli_matrix`、`clifford_inclusion` | 从已有 Weil 矩阵的 Pauli 共轭取标签，证明它与 `Unramified.reduction` 后接第 1 轮映射交换；用满射识别全部标签像；用标准 Clifford 到二元辛群的满射提升遗漏的标签；证明该正规化算子不在 Weil 像；推出论文的真包含。这里使用实际作用，可同时区分有限像与含所有单位标量的正规化群。 |
| 3 · `ramified-quadratic-coefficients` | p. 23，§7.2 第二段；p. 23 式 (8.1) 的具体情形 | 用 Eisenstein 多项式构造带赋值的二次扩张，识别整数基 `1,ϖ` 和 `ϖ²=2`，确定 `e=2,f=1`，计算逆不同理想，给出模二双数环及模四坐标，证明 `Tr((a+bϖ)/(2ϖ))=b`、所选特征的导子为 `4O`、二元泛函取第二坐标。冻结前须在项目 `Integers F` 上实现并核对该域的实例。 |
| 4 · `ramified-quadratic-operators` | p. 23，§7.2 显式算子。依赖第 3 轮及规范根、有限 Fourier 接口 | 在顺序 `0,ϖ,1,1+ϖ` 的 delta 基给出两个实际根算子的对角项与 Fourier 核，证 `H²=I`、`D₁ H D₁ H D₁=H`、规范 Weyl 元的相位为一，并证 `G_{F,1}=⟨D₁,Dϖ,H⟩`。 |
| 5 · `quadratic-field-image-table` | p. 23，§7.2 末表；依赖第 3–4 轮与定理 6.2–6.3、推论 6.4 | 识别 `J=εR`；在原格空间证明 `−I,Xε,Zε` 生成、对易、平方为一且独立，得到 `P_J ≃ (C₂)³`；分别证明三行四元组（维数、覆盖阶、像阶、中心阶）为 `(2,96,96,4)`、`(4,7680,3840,4)`、`(4,6144,384,2)`；用阶差证两二次域的覆盖、像、中心互不同构。第二行可对任意已给定的非分歧二次扩张直接使用 `e=1,f=2`；论文的 `Q₄` 表示这个扩张。 |

各轮与后文每个 ID 对应一个待建的单模块 `prove` 清单；表内列出目标及其数学依赖。目标数量是冻结前的估计，通常 5–12 条；一个大定理的不同编号条款可跨任务。每轮均以原对象上的结论收束。项目现有 `harness/tasks/finite-images.json`、`restriction.json`、`group` 阶数相关清单展示了这种划分。§1 引言中的跨章主结果随对应正文章节验收，附录 C、D 分别作旧稿导航和记号索引。

## 工具链和可行性

| 路线 | 锁定源码中可复用的部分 | 需要在项目中建立的东西 |
|---|---|---|
| 有限群、扩张与迹型 | Lean `v4.32.0`，Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`。可查 `Mathlib.LinearAlgebra.SymplecticGroup`、`FieldTheory.Finite.Trace`、`FieldTheory.Finite.GaloisField`（后两者同在 `Mathlib` 下），项目 `Dyadic.symplectic_card_finite_field` 及现有 Pauli 坐标。 | 坐标运输、特殊旗与轨道、给定特征的具体 cocycle。正特征二中保留二次型，极化后可能丢失对角信息。 |
| 二进整数格和局部算子 | `Mathlib.RingTheory.AdjoinRoot`、`RingTheory.Polynomial.Eisenstein.Criterion`、`NumberTheory.Padics.Hensel`、`NumberTheory.LocalField.Basic`、`RingTheory.WittVector.Truncated`，项目 `DyadicArithmetic`、`DyadicFourier`、`DyadicWeil`、`LevelFour`。 | 特定二次扩张的整数环、逆不同理想和导子，逐层 Hensel 修正，具体分裂与 Fourier 相位。§11 局部平均需要 Haar 测度、拓扑与 Schwartz–Bruhat 实际作用。 |
| 有限表示、Hecke 作用和组合 | `Mathlib.RepresentationTheory.Induced`、`Character`、`Maschke`、`Intertwining`，另有 `Mathlib.GroupTheory.Coxeter.Length`、`Mathlib.Algebra.Polynomial.Laurent`、`Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`、`Mathlib.Combinatorics.Young.YoungDiagram`。 | 有限 parabolic、定支撑卷积、类型 B 的带参数 Hecke 关系、Pieri 分支、Witt 塔及 Gram 商。Parts 5–6 均有有限代数对象，但从现有 26 个模块到全秩公式需要多轮基础工作。 |
| 文献定理 | 锁定源码的表示、诱导和余不变量可作为底层类型。以 `Deligne–Lusztig`、`Jacquet module`、`Moy–Prasad`、`Whittaker datum` 等检索此次 Mathlib 源码，未定位到能直接调用的下述分类定理。 | 条件推论、数值检查、文献引用单列。若采用原文引用路线，要先证明相应理论或提供经同一公理审计的依赖。只有实际无条件定理通过完整 harness 后，才能升级该源条目。 |

以下按数学依赖组织，括号是每批预计的目标条数。每个表格单元中的顺序即推荐的分解方式；文献前置另见末节。

## I. 补齐 Part 2 与 §1 的既有接口

| 任务 | 页码、前置和预期声明 |
|---|---|
| `ramified-eigenspace-labels`（7） | pp. 21–22，§6.3，接 `Dyadic.theorem_3_5`。取 `m=⌊e/2⌋, h=e−m, S=O/ϖᵐ`。证两层互为零化子、特征由 `ℓ∈S²ⁿ` 良定义、标号忠实且穷尽、实际特征空间非零并直和、其维数与定理 6.5 一致。现有公共结论提供分块数与维数，需新建具名的空间。 |
| `ramified-inertia-transport`（8） | p. 22，§6.3。固定 `D(w)=ZᵤXᵥ`；证相位共轭、混合项消失、对角项经平方伴随变成 `T(δd(g))`、两标签运输等价条件、稳定子即 (6.7) 描述的 `Iℓ`、轨道传递、指数 `q^(2nm)`。 |
| [`ramified-constituents`](../ramified-constituents/STATUS.md)（5） | pp. 21–22。原格的各个共同特征空间正是两两不等价的模二不可约分量。 |
| `ramified-inertia-induction`（6） | p. 22。限制实际作用于 `Vℓ` 得到惯性群表示、与二级成分相容、搬运到陪集分块、诱导映射等变、双射、得到 `τL ≃ Ind(Iℓ→K̃) Vℓ`。使用有限指数；整体 `K̃` 是紧开群。 |
| `dyadic-source-endpoints`（6） | pp. 18–20，§5。证块分解 (5.5) 中首块可逆、上下剪切对称、三块相乘还原原矩阵；在整 Schwartz–Bruhat 空间上用中央负号推出命题 5.3 的全逆像固定空间为零，与 `K♯(4)` 固定空间合并为两条原式。 |
| `torus-sign-and-trace`（6） | p. 21，§6.2。证明 `N(1+2t) ≡ 1+2Tr(t) (mod 4)`、二进单位 Hilbert 符号式、经范数相容得到 (6.3)，由 `O/2O` 的 `e` 层迹加和得 (6.4)，在两种奇偶性下恢复原标量结论。原始群阶可直接复用。Hilbert 符号桥须与原本 [33] 的归一化相同。 |
| `binary-orthogonal-and-phase`（两批，各 5–6） | 第一批 p. 6，§1.2，处理非退化正维二元空间的辛变换、二次细化的轨道、各维严格反例与唯一各向异性平面等号。第二批 p. 22，§7.1，沿用 `Q2Gates`，证明实 Hadamard 所生成群中的八次单位根、射影正规形、标量的反向包含及中心恰为 μ₈。两批分别建 `binary-orthogonal-exception`、`hadamard-scalar-center` 清单。 |
| `paull-trace-lattice`（8） | pp. 23–24，§8，(8.1)–(8.3)。证明逆不同理想迹配对完美、导子特征的单位参数、迹对偶积分基、自对偶格、两个辛嵌入、Heisenberg/Weil 相容、命题 8.1 的有限覆盖拉回。 |
| `paull-projective-stable`（8） | pp. 24–25，定理 8.2、评注 8.3。构造 Paull 原模型与局部格上的交织、推出射影相等、二余循环标量比、秩 ≥3 的平方特征消失、双覆盖的线性纤维相等、低秩反例、添正交补后的稳定等式。需要证明用到的完美性和 Paull 归一化。 |
| `paull-ramified-pair`（6）与 `paull-affine`（6） | pp. 25–26，§§8.2–8.3。前者依赖前五轮中的具体二次域，核对两套生成元、模四矩阵、投影核、相位、命题 8.4 的配对覆盖。后者建立仿射 cocycle、定义基群映射、比较标量、证明四次幂特征与高秩消失、推出推论 8.5。先对齐 Paull [29] 371 页版与 [30] 376 页版的编号。Savin [31] 的比较保留原限定。 |

## II. Part 1 的共同基础与截断酉轨道

| 任务 | 页码、前置和预期声明 |
|---|---|
| `heisenberg-central-algebra`（6） | pp. 5–8，§§1.1、2。建立兼容振子数据、忠实中心特征商、扭曲基乘法、维数、满矩阵代数同构和唯一简单模（引理 2.1）。把既有 Pauli 特例接回一般构造。 |
| `coherent-double-action`（8） | pp. 7–9，命题 2.2 至命题 2.5。证明 cochain 的三个提升方程、单侧乘子、交叉标量的双特征性、同时线性化的充要性、Pauli 的混合反例、截面/正交和/标量迹的相容性。 |
| `form-module-models`（8） | pp. 9–10，§§3.1–3.3。分别构造 GL、二次、Hermitian 标签和协变作用；证中心迹映射、酉群中心扩张同构、与原 Heisenberg 表示及 Imai–Tsushima [14] 中模型的具体对象对应（命题 3.1）。 |
| `unitary-congruence-lifts`（8） | pp. 10–11，定理 3.2。证酉约化满射、计算切映射及其核、父稳定子作用良定义、仿射 cocycle、子轨道双射、Burnside 计数和稳定子正合列。 |
| `unitary-degenerate-image`（7） | pp. 11–13，定理 3.3、命题 3.4。构造零 Gram 矩阵、证明 Smith 因子、双向分类与降一层性质；在 `j≥7` 的两个具体系数环上分别计算六个与四个子轨道。 |
| `unitary-rank-two-means`（7）与 `unitary-rank-two-count`（7） | pp. 13–16，§3.7。首批证引理 3.6 的长度分层、各秩期望和条件交织数。次批证 Cayley 变换与逆、单位谱的分支分类、剩余重数、Burnside 合并、定理 3.5 的 `6Nⱼ=25·4ʲ−(15+9j)2ʲ−4`（整数式，`j≥1`），同时恢复除以 6 的原文公式。 |
| `series-hecke-detector`（8）与 `unitary-panel-parameters`（5） | pp. 16–18，§4。先构造双陪集支撑核、卷积、反代数端同态、左右作用、等变 Hom 与重数检测（4.1、4.2）；再对通常酉 Borel 各类面板计数、得分支参数与二次关系（4.3）。 |

## III. Part 3：张量幂、局部比较与文献边界

每个独立 ID 对应一个新快照。括号中是预计冻结的定理数，包括为该原文结果服务的具体引理。

| 源范围 | 顺序、任务与验收结果 |
|---|---|
| §§9.1–9.3，pp.26–28；附录 A，p.64 | `finite-double-commutant`（6）证明矩阵块、重数空间及双交换代数判据。`integral-orthogonal-lifting`（8）沿附录 A 证明初始模 8 系统可解、逐位提升、收敛及命题 9.2 满射。`maximal-rank-clifford`（7）在此前提下完成稳定区配对与不稳定例的两个块；推论 9.3 所用的 [24] 有限张量对偶须落实到指定算子空间。 |
| §§10.1–10.3，pp.28–30 | `single-qubit-tensors`（8）核查三次与四次块、不可约性与角色。`pauli-fourth-commutant`（7）建立平均投影、秩与压缩交换代数。`fourth-tensor-css`（8）构建 CSS 商基、S₄→S₃、分量秩及全部重数表。 |
| §§11.1–11.2，pp.30–32 | `fourfold-cover`（7）处理四重直和、分裂、正交覆盖奇偶和作用核。`three-lattice-compression`（8）固定三个格、平均投影、压缩常数与精确像。两批复用 dyadic 模型；定理 11.3 的局部不可约、与大小 theta 提升一致及 Siegel 嵌入另列 `local-theta-embedding`（6），依赖 Kudla 的分裂与 Gan–Takeda 的对偶定理。 |
| §§12.1–12.2，pp.33–34 | `tempered-seed-jacquet`（8）涵盖规范化 Jacquet 模、Sp₄ 种子、Sp₈ 商与重数；`siegel-submodule-lattice`（8）涵盖三个组成因子、两端子模格、交织核像和非分裂扩张。Jantzen、Gan–Takeda 等文献中的局部结论是实质前置。 |
| §§13.1–13.2，pp.34–36；附录 B，p.64 | `orthogonal-averaging`（7）核对两个商、平均和重数空间；`rank-one-stabilizer-sums`（8）以八个范数类、阶 48 子群、两张角色频数表和零平均完成附录 B；`orthogonal-first-occurrence`（8）把这两批接入八个输入的生成表示、首现与秩四商。后两类局部识别需接续上一行。 |
| §§13.3–13.5，pp.36–42 | `seed-parahoric-types`（7）、`rank-three-enhancement`（7）、`coxeter-oscillator-multiplicity`（8）、`depth-zero-family`（8）分别交付两个紧型、秩三参数及符号、有限重数多项式、定理 13.6 的全族。Deligne–Lusztig 的 cuspidal 表示、Moy–Prasad 的深度零理论、Atobe–Gan 的参数与符号、Gan–Takeda 的局部对应需按所用的域、抛物子群及归一化单独证明或对齐现成定理。§13.5 原列的开放问题没有证明任务。 |

**可行性分界。** §§9–11 的矩阵、有限群、投影与格运算可以在锁定环境分批实现；定理 11.3 的局部识别起即有外部依赖。§§12–13 中，有限计数和附录 B 可先做；带未履行文献假设的推论只能登记为条件结果。完整的局部识别需连同依赖通过公理审计。

## IV. Part 4：极化模型与二次商

| 源范围 | 顺序、任务与验收结果 |
|---|---|
| §§14.1–14.3，pp.42–44 | 依赖第一部的相容作用。`polarized-fixed-line`（6）给出唯一规范化与协变；`polarized-centralizers`（8）处理自然／对偶模、二元小维例外及几何和算子中心化子；`matrix-rank-duality`（8）按秩分层给出诱导分解、cuspidal 对应及长方形障碍。另列 `equal-characteristic-polarization`（5），在特征二局部域验证模函数、酉性、光滑性与协变。 |
| §§15.1–15.3，pp.44–46 | `quadratic-corrections`（6）构造提升并证明选择无关与交换；`quadratic-gauss-operators`（8）计算符号、部分 Fourier 和群生成关系；`unramified-quadratic-descent`（8）连接具体整二次格、约化和有限 Weil 作用；`singular-quotient-intertwiners`（5）给出等距嵌入及两侧交织。 |

## V. Part 5：有限主系列、关系代数与 Gram 商

| 源范围 | 顺序、任务与验收结果 |
|---|---|
| §§16–17，pp.46–49 | 接 §4 的核与 §15 的商。`singular-flag-words`（8）处理奇异旗轨道与带符号字基；`laurent-hecke-bimodule`（9）证明面板计数、参数和 Laurent 双模关系；`weyl-bipartition-multiplicity`（8）处理 u=1 特化、正参数传输与两端水平条带判据。 |
| §§18.1–18.3，pp.49–51 | `finite-hc-restriction`（7）建立 Levi 作用与限制公式；`lagrangian-relation-commutant`（8）建立关系分类、K_L 及交换代数；`primitive-gram-quotients`（8）给出原始投影和全秩分解；`anisotropic-plane-lifts`（6）计算平面的全部对应、次数与支撑。 |
| §§19–20，pp.51–54 | `relation-mobius-kernel`（7）计算 Fourier–Möbius 基与核；`dickson-gram`（8）处理临界秩与 Dickson 特征值；`central-annihilator`（7）构造中心生成元并证首现互补；`principal-tower-lifts`（8）合并原始标签、全提升与精确首现。 |

## VI. Part 6：负分量与非分裂环面级数

| 源范围 | 顺序、任务与验收结果 |
|---|---|
| §§21–22，pp.54–58 | 接第五部完整提升与各向异性平面种子。`mixed-model-restriction`（7）给出秩一限制和沿旗迭代；`negative-rank-one-parameter`（7）隔离唯一支撑并算出 q³；`negative-supported-hecke`（8）验证双陪集及交织代数；`negative-theta-spectrum`（9）给出点模回文算子、负分量的完整谱与首现。 |
| §§23–24，pp.58–64 | `torus-seed-isolation`（8）处理双侧隔离、第一层输入和最大商 Gram 积；`torus-supported-algebras`（7）构造双方 Hecke 代数及次数比；`split-bimodule-isomorphism`（7）核查显式基、双侧作用与联合谱；`torus-primitive-labels`（7）计算首现与 Gram 商保留分支；`all-branch-gram-polynomials`（8）证明中心最长元标量、所有水平条带分支的带符号内容乘积 (24.4) 及例 24.5。 |

第四至六部以具体有限群、矩阵、商和多项式为主，可以固定工具链推进。旗的轨道、带参数的 Hecke 模型、分拆分支和表示论识别均要构造并验证；已有通用代数库只提供底层对象。附录 A、B 已并入第三部的实际调用处；C、D 为索引。

# 原文陈述与 Lean 对应核查

核查原文为 `docs/Char2Theta.pdf`，2026-10-09 版，53 页，SHA-256 为
`72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。
页码采用 PDF 页码。原稿对应第 2–10 页，后续结果使用[68 页专著](../../Char2Theta_monograph_68p.pdf)第 21–23 页。
本表记录陈述覆盖，不将辅助构造、条件性接口或 Lean 编译通过等同于论文全部完成。
11 月 7 日的原始全项目机械证据见 `VERIFICATION.json`，独立核查见 `REVIEW.md`。此后新增分项使用表内链接的独立验收记录。

## 第一章及其证明基础设施

| 原文位置／陈述 | Lean 入口与核查内容 |
|---|---|
| 第 2 页 §1.1：Pauli 群与 Clifford 群 | `FiniteBasics`、`Clifford` 保留 `X_a Z_b` 的有序乘法、四次单位相位、delta 作用、阶数与中心。`Clifford` 是实际酉矩阵群内的正规化子，含全部单位标量，因而无限。 |
| 式 (1.1) | `equation_1_1` 的中间项为该正规化子除以全部单位标量；左右映射分别由 Pauli 射影作用和实际共轭诱导。`projectivePauli_eq_mk`、`projectiveSymplectic_mk` 校验箭头，终点使用 mathlib 的完整辛矩阵群。包含单射、正合及满射，并有商群有限性。 |
| 第 2–3 页 §1.2：中心为二阶的 Heisenberg 群 | `Heisenberg₂` 保留双线性 cocycle、平方二次型、极化交换子；`inducedLabelEquiv` 从中心固定自同构推出标签作用，再证明保二次型与极化形式。非退化性是原文的前提。各向异性平面例外与双曲平面的严格限制例子分别处理。 |
| 第 3 页：中心为四阶的模型及 affine symplectic 描述 | `heisenbergEquivPauli` 明示交换两个标签，使原文 cocycle `2x·y′` 与有序 `X_a Z_b` 的 cocycle `2b·a′` 相容。`exists_correction_description` 和 `toSymplectic_surjective` 给出自同构的中心修正及向完整辛群的满射；未声称此正合列分裂。 |
| §1.3：dyadic 域和有限商 | `DyadicArithmetic` 中 `Integers F` 是 `ℤ₂` 的整闭包，建立 DVR、剩余域、`d=ef`、`|R|=q^e`、`|A|=q^(2e)`。非分歧时的商域／截断 Witt 环同构与分歧时的非零幂零元、不同模方商环分别有证明。`R=𝒪/2𝒪`、`A=𝒪/4𝒪` 不与剩余域或 `𝒪/ϖ²𝒪` 混用。 |
| 式 (1.2) | `HasConductorFour` 是 `{a : ψ(a𝒪)=1}=4𝒪` 的湮灭子条件。`DyadicCharacter` 构造光滑特征并证明此条件；加法群模四同构和 `d>1` 的点核障碍说明它不等于 `ker ψ=4𝒪`。 |
| 辛空间、格、`S_L` | `DyadicLatticeModel` 保留配对 `x·y′−x′·y`、标准格与极化。`lattice` 是紧支撑局部常值函数中支撑于 `𝒪ⁿ`、以 `2𝒪ⁿ` 为周期的子空间。`latticeEquivFinite`、delta 基及维数定理对应 `(𝒪/2𝒪)ⁿ` 上的函数。 |
| `Mp(W)→Sp(W)` 与 `ωψ` | `DyadicWeil` 构造完整 L² 上的实际协变交织群及其导出群，并证明原导出投影满射；`DyadicMetaplectic` 证明正秩时核恰为两符号；`DyadicTopology` 对同一底层群建立拓扑二重覆盖及光滑 Schwartz–Bruhat 作用，统一接口为 `Mp`、`metaplecticProjection`、`omegaPsi`。 |
| `K̃`、同余原像、`τ_L`、`K`-type | `metaplecticK` 是实际积分辛群的原像，`metaplecticKlevel` 使用有理整数理想，`metaplecticKuniformizer` 使用均匀化元；二者分别处理。`tauL` 来自实际作用的格稳定性；包含映射、光滑性和 genuine 性均有证明。`IsKType` 以不可约性及单射交织映射表达出现；在当前应用中环境 `omegaPsi` 的光滑性另有证明。 |

局部域的额外结构参数用于表达标准拓扑及其测度，不作为新的算术限制：有限 `ℚ₂`
扩张可启用已有 `SpectralTopology` 实例；给定相容 `NormedAlgebra ℚ₂ F` 也可直接使用。
原文 `n≥1` 用于非平凡覆盖核、负恒等及后续正秩结论；允许 `n=0` 的基础定理是扩展适用范围。
通用辅助引理可能带非退化、生成性或有限维条件，不能单独替代最终 dyadic 实例。

`DyadicFourier`、`DyadicWeil`、`DyadicPfister` 与 `DyadicMetaplectic` 的大量分析及
二次型引理是上述实际构造所需的证明基础设施，原文并未逐条陈述这些结果。本轮保留其
证明依赖和公开数学结论，不因它们未在原文中单独编号而删除。

## 第二章

| 原文位置／陈述 | Lean 入口与覆盖边界 |
|---|---|
| 第 4 页式 (2.1) | `localSchrodinger`／其 L² 延拓使用 `ψ(t+2x·z−x·y)f(z−y)`；局部群中心 cocycle 为完整辛配对，没有 `1/2`。 |
| 式 (2.2) 及根提升 | `CanonicalRoots` 中实际加法提升的唯一性固定中心符号；`omegaPsi_canonical*Root`、`tauL_canonical*Root` 核对全空间及格空间公式。短根要求不同坐标。负二次根保留 `𝓕ψ⁻¹ M_(−tQ) 𝓕ψ` 中的负号。 |
| 根参数模四／模二下降 | 三类积分根作用的参数同余及有限参数表示均已证明，负根通过实际 Weyl 共轭处理。这里是格算子相等，不是覆盖群内根元素相等。 |
| 式 (2.3)、命题 2.1 | 字符配对非退化、实际 Weyl 算子的非零 Fourier 系数、整个积分原像的格稳定性、`tauL_isIrreducible`、`tauL_finrank` 给出命题所需的稳定性、不可约性和维数。 |
| 第 5 页式 (2.4) | 根词 `h̃α(a)=w̃α(a)w̃α(−1)` 与深单位条件下的恒等作用在 `CanonicalRoots` 中证明；相应条件为 `a : 𝒪ˣ` 的模四类等于一。 |
| 命题 2.2、式 (2.5) | `levelFour_unique_trivial_lift` 覆盖整个 `K(4)`，并以精确二符号核给出唯一性。证明使用拉回环与局部环生成定理；未将原文式 (2.5) 的专门模四块分解另行包装为同名终点定理。命题本身不以此编号公式作为新增假设。 |
| `K♯(4)`、式 (2.6) | `LevelFour` 的 `levelFourSharpEquiv`、连续性及 `levelFourSection` 给出实际正规分裂；`equation_2_6` 的中间项是原覆盖群的实际商。`levelFourTau` 是原格表示在有限商上的 genuine 不可约下降。 |
| 命题 2.3 | `levelFourSharp_fixed_iff` 在整个 Schwartz–Bruhat 空间中证明固定向量恰为原 `S_L`，没有只在格空间内验证固定性。原文随后提到的整个 `K̃(4)` 固定向量为零，尚未另行包装为独立终点。 |
| 第 6 页命题 2.4 | `levelFour_exists_sign_commutator` 在实际有限商中实现中心负符号的交换子；`levelFour_kernel_le_commutator`、`levelFour_extension_nonsplit` 对应中心核包含于导出群及不分裂。 |
| 其后的复系数上同调非零 | `levelFourCocycle` 是实际商投影的 `μ₂` 值乘法缺陷；`levelFourCohomologyClass_ne_zero` 排除复系数 coboundary，不仅证明 `μ₂` 扩张不分裂。系数使用 `Additive (ULift ℂˣ)` 的平凡整数模来接 mathlib `H2`，含义是群上同调 `H²(Sp(A),ℂˣ)`，并非复向量空间系数。 |

## 第三章：完整结论与尚缺部分

| 原文位置／陈述 | 当前范围 |
|---|---|
| 第 6 页 §3.1，式 (3.1) | `IntegralHeisenberg`、`heisenbergDeepSubgroup`、`LatticeHeisenbergQuotient`、`FullPauli` 是实际子群及两步商群；完整中心、中心特征、忠实格作用及 `card_fullPauli` 已证明。 |
| 标准 Pauli 同构、式 (3.2) | `fullPauliEquivPauli` 与 `latticePauliEquiv_intertwines` 保留中心修正和对偶坐标；`finitePauliX`、`finitePauliZ` 给出减法平移、符号乘子、交换关系。实际 Weil 像正规化该群，其标签作用为模二辛约化。 |
| 第 7 页引理 3.1 | `residueSquareAdjoint`、`residueSquareAdjoint_range`、`residueSquare_eq_zero_iff` 和 `residueIdealLayer_annihilator` 给出平方映射的伴随、像 `J=ϖ^⌊e/2⌋R` 及理想湮灭子公式。 |
| 定理 3.2 | `pauliJ_eq_closure`、`latticeWeilLevelTwoOperators_eq_pauliJ` 和 `metaplecticLevelTwo_tauL_image` 识别整个实际模二同余像。`latticeWeilLevelTwo_scalar_even/odd` 区分偶／奇分歧时与标量群的交为 `μ₂`／`μ₄`。`metaplecticLevelTwo_tauL_image_card` 计算同一实际像的阶 mₑ q^(2n⌈e/2⌉)，见[原文用例](../../../harness/SourceContracts.lean)、[验收](../congruence-order/STATUS.md)及[独立审查](../congruence-order/REVIEW.md)。 |
| 式 (3.3)–(3.5) | 未另行形式化 Hilbert 符号及迹的这组公式。已证像与标量结论使用 Heisenberg 协变、平方伴随和局部环辛生成的另一条证明路线。 |
| 第 8 页定理 3.3 | `latticeWeilReduction_surjective`、`latticeWeilReduction_exact` 及定理 3.2 识别满射与核；`latticeWeilImage_center` 给出整个像的中心 μₘₑI。见[中心的验收与审查](../weil-center/STATUS.md)。 |
| 定理 3.3 后的偶分歧断言 | `residueIdealLayer_half_sq_of_even`、`pauliJ_isMulCommutative_of_even` 及 `metaplecticLevelTwo_tauL_image_isMulCommutative_of_even` 对应 J²=0、P_J 及实际同余像的交换性。见[原文用例](../../../harness/SourceContracts.lean)、[验收](../even-pauli/STATUS.md)及[审查](../even-pauli/REVIEW.md)。 |
| 推论 3.4，式 (3.6) 第二至四行 | `corollary_3_4_relative_orders` 给出 Sp₂ₙ(R)、E、G 的阶数，保留原文因子 Sp₂ₙ(k) 的基数。见[原文用例](../../../harness/SourceContracts.lean)、[验收](../relative-orders/STATUS.md)及[独立审查](../relative-orders/REVIEW.md)。 |
| 推论 3.4，式 (3.6) 第一行及式 (3.7) | `symplectic_card_finite_field` 计算剩余域辛群的阶；`corollary_3_4_kernel` 给出模四覆盖上表示核的群同构及秩。见[验收](../corollary-3-4/STATUS.md)及[独立审查](../corollary-3-4/REVIEW.md)。 |
| 定理 3.5，§§3.3.1–3.3.2 的不可约性判据 | `theorem_3_5` 给出 τ_L 限制到 K̃(2) 的等变直和分解，分量数 q^(2n⌊e/2⌋)，共同维数 q^(n(e mod 2))。`levelTwoTau_irreducible_iff` 给出不可约当且仅当 e=1。见[验收](../restriction/STATUS.md)及[独立审查](../restriction/REVIEW.md)。 |
| §§3.3.1–3.3.2，式 (3.8) | `unramifiedMultiplicityModel` 构造剩余域辛群作用及张量评价等变同构；`lattice_self_multiplicity` 识别平凡的一维重数。正秩时，模二原像中存在非标量平移，从而格表示不能沿剩余域约化射影下降。原文将分歧情形的惯性群及余循环的确定留作开放问题。见[验收](../multiplicity/STATUS.md)和[独立审查](../multiplicity/REVIEW.md)。 |
| §4.1，式 (4.1) | ℚ₂ 上有 e=f=1、J=R，两个系数环分别同构于 𝔽₂ 与 ℤ/4。标准 Pauli 作用忠实嵌入原 Weil 像，自然模二约化满射到 Sp₂ₙ(𝔽₂) 且核为其像；整个中心等于 μ₄I。[逐引理验收](../q2-clifford/STATUS.md)和[独立审查](../q2-clifford/REVIEW.md)。 |
| §4.1，式 (4.1) 后三式 | 在格空间的标准 Pauli 坐标中，实际 Weil 像模四阶中心由共轭同构于中心逐点固定自同构群。完整酉正规化子等于单位圆与该像的乘积，射影商同构保持 Weil 代表元。见[原文复核与验收](../q2-normalizer/STATUS.md)。 |
| §4.1.1，式 (4.2) 与奇单位公式 | 在 ψ(1)=i 下，原秩一积分 Weyl 提升作用为 SHSHS=ζ₈H，平方为 iI。证明给出矩阵全部条目，并区分模四两个单位类的 Weyl 与环面作用。见[验收与审查](../q2-weyl/STATUS.md)。 |
| §4.1.1 末段 | 从实际根提升计算各比特门，四类生成元的条目属于 ℚ(i)。正秩时 (SⱼHⱼ)³=ζ₈I，而 ζ₈I 不在 Gₙ，故更换 Weyl 生成元会改变线性群。见[验收与审查](../q2-gates/STATUS.md)。 |
| §4.1.2 命题 4.1 | 模四投影限制在格表示核上单射。其像恰为二倍二元分块矩阵加恒等，其中 b、c 对称且对角为零，右下块为 aᵀ，tr a=0。核为秩 2n²−n−1 的初等二群，并给出 Eₙ、Gₙ 的阶。[证明与审查](../q2-kernel/STATUS.md) |
| §4.1.2 末表、§4.2 首段 | 一、二比特的维数与三个群阶；正秩格表示的忠实性及从二比特起的严格阶差。非分歧实际 Weil 像到剩余域辛群的映射以标准 Pauli 群为核，并在对偶二元坐标下忠实嵌入酉 Clifford 群。[证明与审查](../finite-images/STATUS.md) |
| §4.2 的严格辛子群与射影像 | 见下表专著 §7.2 两个非分歧模块，按各自的群及投影区分陈述。 |

## 68 页专著的增补

正秩条件见第 6 页。全项目清单覆盖 34 个数学模块，另由总入口统一导入。最新的冻结检查点、审计和独立审查见[交付记录](../ramified-constituents/STATUS.md)。

| 位置 | Lean 的对象与结论 |
|---|---|
| 第 21–22 页，§6.3 定理 6.5 | [中心位移](../ramified-eigenspace-labels/STATUS.md)在原格上的共同特征空间具有给定标号与维数。[具体分量](../ramified-constituents/STATUS.md)以 `levelTwoInK` 限制 `tauL`，将每个子表示的空间等同于对应的共同特征空间，证明内直和、不可约性及两两不等价性。 |
| 第 22 页，式 (6.7) | [惯性群](../ramified-inertia-transport/STATUS.md)的共轭相位为 ψ(Q₀(z)−Q₀(gz))。转置作用于目标标签。固定原标签得到稳定子与指数。 |
| 第 23 页，§7.2 非分歧 | [二元辛群中的真包含](../unramified-symplectic-strict/STATUS.md)要求剩余次数大于一。[标签与约化相容](../unramified-clifford-labels/STATUS.md)给出剩余域线性判据与有限 Clifford 群、酉正规化群和射影商内的真包含。 |
| 第 23 页，§7.2 分歧二次域及式 (8.1) 的特例 | [整数基与缩放迹](../ramified-quadratic-coefficients/STATUS.md)对应 ϖ²=2，迹分母 2ϖ。基域特征在 1 取 i 时，[秩一算子](../ramified-quadratic-operators/STATUS.md)按 0、ϖ、1、1+ϖ 排列，规范 Weyl 算子等于归一化 Fourier 算子。 |
| 第 23 页末表 | [同余像及三行群阶](../quadratic-field-image-table/STATUS.md)的末列是实际算子像的中心。非分歧二次行对任意 e=1、f=2 的扩张成立。 |

尚未覆盖第 22 页末的惯性群延拓和诱导同构，也未由二次域特例推导一般限制标量理论。后续章节与附录按[路线图](../monograph-roadmap/ROADMAP.md)逐项核对。

## 必须保留的语义约定与审查界限

- Fourier 核为 `ψ(2x·y)`，采用正号；若 `N=q^(en)`，自对偶测度满足
  `μ(2𝒪ⁿ)=N^(-1/2)`、`μ(𝒪ⁿ)=N^(1/2)`，有限限制的系数为 `N^(-1/2)`。
  规范 Weyl 根词另有 Gaussian 定义的 `γ(∑xᵢ²)`，不能丢弃为一。
- `localIntertwinerGroup` 的核是单位圆；只有其实际导出群在正秩时核恰为两符号。
  覆盖及光滑性定理显式使用 `letI := derivedIntertwinerTopology ...`，不能用底层类型
  自动继承的范数子空间拓扑代替这个已构造的拓扑。
- `Pauli.Hilbert` 的全体有限函数与原文有限支撑空间等价，酉性在标准 Hermitian
  矩阵群中检验。`SchwartzBruhat` 是局部常值紧支撑空间；完整 L² 的等式按几乎处处理解。
- 原辛配对对应 mathlib 的 `-J`；已有配对保持定理把它接到同一个辛矩阵群。
  局部 Gaussian 常数用稳定的紧集振荡积分定义，并不假设全空间绝对可积。
- 原论文的陈述相符性、已完成范围、Lean 内核证明正确性是三项不同检查。
  声明类型和保留代码的机械比对不独自证明语义忠实；独立审查报告列出人工核查范围及限制。

# 68 页专著与 Char2Theta 的逐项对照

基准原文是 [68 页归档](../../Char2Theta_monograph_68p.pdf)，对照本是 [2026-10-09 版，53 页](../../Char2Theta.pdf)。下文页码均为 PDF 自身印刷页码。旧本只有 §§1–18 和附录 A–D。新本 p.65 附录 C 对照的是**另一份 60 节草稿**，不能把它的节号填进本项目旧本一栏。

| 身份核验 | 68 页归档中的位置与内容 |
|---|---|
| 原件 | `/Users/zheli/Documents/MathResearch/mathassistant/mathlib-tasks/dyadic-weil-submission-20261202/Dyadic_Weil_and_Char2_Theta.pdf` |
| 题名 | *Dyadic Weil Representations, Clifford Groups, and Theta Correspondence*；副题 *Compatible Oscillator Actions, Dyadic Comparison, and Finite Theta Decomposition* |
| SHA-256 | 源文件与归档同为 `4acd884e7c9fda1a62edca03072c181ec03fd405f2983efc0eb66a0f80045a10`。旧本为 `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。 |
| 离散计数及 dyadic 断点 | p.13 定理 3.5 式 (3.10) 为 (N_j=(25·4^j-(15+9j)2^j-4)/6)。p.22 式 (6.7) 给出惯性群与指数 (q^{2nm})。p.23 分歧二次域表行是 (4,6144,384,2)，第一列为维数。 |
| 后半册 | p.39 定理 13.6 为 `ϕ_d = 1 ⊕ δ ⊕ R_d ⊕ S₃ᴰ`，分量符号依次为 `(−,+,−,+)`。p.61 定理 24.4 给出全部水平条带分支上的 Gram 多项式乘积。 |
| 卷末 | 六部、24 节；附录 A、B 起于 p.64，C 起于 p.65，D 与参考文献起于 p.66；p.68 末条 [37] 为 H. Zhu、R. Kueng、M. Grassl、D. Gross。 |

`VERIFIED` 表示现有公开 Lean 结果给出该条的数学结论。文字比较针对两版 PDF，Lean 端以类型、对象和条件为准。`PARTIAL` 表示该条有可定位的已证子结论，并列出余项。`NOT_STARTED` 表示在 26 个项目模块中没有该条的一般结论。基础工具、类似特例、旧本印有的证明均与新结果的 Lean 交付分开计数。页码标在陈述或小节起始处，跨页证明沿用其陈述的状态。

阅读顺序是先查现有证明覆盖的 §§1、5–7 及 26 个模块，再查其余 §§2–4、8–24 与附录。各表同时收录编号引理、推论、注和例，以及没有单独定理号的实质段落。每个编号属于本行的小节，与同号的旧本条目独立。

## 按节查阅

| 部 | 新节与状态 | 已证范围或待做主题 |
|---|---|---|
| 1 | §1 PARTIAL；§2 PARTIAL；§3 NOT_STARTED；§4 NOT_STARTED | Pauli 与 dyadic 约定已有实现；一般同时作用、截断酉轨道与 Hecke 检测待做。 |
| 2 | §5 PARTIAL；§6 PARTIAL；§7 PARTIAL；§8 NOT_STARTED | 格不可约、模四分裂、像的群阶与限制分解已有证明；全逆像固定空间、惯性群、具体分歧算子、非分歧严格性及 Paull 比较见细表。 |
| 3 | §9、§10、§11、§12、§13 各为 NOT_STARTED | 张量幂、有限至局部压缩、主系列、紧型与增强参数。 |
| 4 | §14、§15 各为 NOT_STARTED | 极化与二次模型、有限／等特征实现。 |
| 5 | §16、§17、§18、§19、§20 各为 NOT_STARTED | 旗、主系列双模、关系代数、Dickson 零化子与首现。 |
| 6 | §21、§22、§23、§24 各为 NOT_STARTED | 负分量与各向异性环面级数、完整提升与 Gram 因子。 |
| 附录 | A、B 各为 NOT_STARTED；C、D 各为 VERIFIED（文献核对） | A、B 有数学证明目标；C、D 是版本对照表与记号索引，仅登记文献核对状态。 |

## 已有证明集中的四节

下表页码先列新版，再列 2026-10-09 版。模块名均以 `Char2Theta.` 为前缀，可直接换成同名路径。有限群声明名省略共同前缀 `Char2Theta.`，局部域声明名省略 `Char2Theta.Dyadic.`，例如 `Section4.FiniteImages` 中的 `Unramified.pauli_exact` 全名为 `Char2Theta.Dyadic.Unramified.pauli_exact`。编号公式相同指所写数学公式相同，英文陈述的改写、合并和增补另列。

| 新版内容 | 旧版位置、措辞及状态 | Lean 对应与待补内容 |
|---|---|---|
| §1 导论，pp.4–7 | **PARTIAL**。旧 §1，pp.2–3。新版另列各部分主结果与依赖关系。 | p.4 的 (6.7)、3.2、3.4、3.5、13.3、13.6、13.7、18.2、19.3、24.4 等是后文预告，各按其正式出现位置计一次。 |
| §1.1，p.5 | **NOT_STARTED**。旧 §1 无对应小节，旧 §8.1，p.19 涉及新 9.1 的有限双交换子判据。 | 相容振子数据、几何互中心化、乘子与混合交换子、有限 Hom 与局部余不变量之间的约定分别通往 §§2、4、9、11–13。`Section3.Multiplicity` 的 `equation_3_8` 只处理特定格表示的重数空间。 |
| §1.2，pp.5–6，Pauli、(1.1) 与四阶中心 | **VERIFIED**。旧 §§1.1–1.2，pp.2–3 合并。Pauli 群阶、交换关系、该正合列及箭头的数学表达保留，叙述改写。 | `Section1.FiniteBasics` 的 `BilinearExtension.commutator`、`heisenbergEquivPauli` 明示中心 cocycle 和坐标交换。`Section1.Clifford` 的 `Pauli.X_delta`、`Pauli.Z_delta`、`Pauli.Z_mul_X`、`Pauli.card`、`Pauli.mem_center_iff`、`Pauli.matrix_ofCenter`、`clifford_infinite`、`equation_1_1`、`projectivePauli_eq_mk`、`projectiveSymplectic_mk`、`PauliAut.toSymplectic_surjective` 对应算子、中心、实际正规化子及完整辛标签作用。 |
| §1.2，p.6，二阶中心及正交例外 | **PARTIAL**。旧 §1.2，pp.2–3 写一般可严格，并列各向异性平面等号例。新版明确使用 ‘with equality only for the anisotropic plane’。 | `Section1.Clifford` 的 `Heisenberg₂.square`、`Heisenberg₂.commutator`、`Heisenberg₂.inducedQuadraticIsometry`、`Heisenberg₂.inducedLabelEquiv_preserves_polar`、`Heisenberg₂.anisotropicPlane_orthogonal_eq_symplectic`、`Heisenberg₂.hyperbolicPlane_symplectic_not_orthogonal`。待补正维一般空间的逆向分类，并明确零维等号的边界。 |
| §1.3，pp.6–7，数值、环与导子 (1.2) | **VERIFIED**。旧 §1.3，p.3。原导子等式、正秩、次数与群阶记号保留；新文改变引文及行文。 | `Section1.DyadicArithmetic` 的 `dyadic_numerical_identities`、`unramifiedREquivResidue`、`unramifiedAEquivWittTwo`、`ramified_R_exists_nonzero_nilpotent`、`ramified_A_not_ringEquiv_quotient_uniformizer_sq`；`Section1.DyadicCharacter` 的 `exists_smooth_character_conductor_four`、`conductor_four_strictSubset_kernel`。 |
| §1.3，pp.6–7，格、覆盖、同余层与表示 | **PARTIAL**。旧 §1.3，p.3，主要对象相同。新版还明确断言在分歧时有理层与剩余层有别。 | `Section1.DyadicLatticeModel` 的 `latticeEquivFinite`、`latticeDelta_reduceVector_eq_indicator`；`Section1.DyadicTopology` 的 `integralPolarizedEmbedding_pairing`、`derivedIntertwinerProjection_fiber_card`、`derivedIntertwinerProjection_isCoveringMap`、`derivedIntertwinerSchwartz_genuine`、`metaplecticK_compact_open`、`mem_metaplecticKlevel_iff`、`metaplecticKuniformizer_eq_residue`、`tauL_smooth`、`tauL_finrank`、`isKType_of_tauL_occurrence` 对应原对象。两种同余层均有定义；分歧正秩下严格包含的专门声明待补。分析及算术依赖分别见 `Section1.DyadicFourier` 的 `selfDualFourierMeasure_unique`、`Section1.DyadicWeil` 的 `derivedIntertwinerProjection_surjective`、`Section1.DyadicPfister` 的 `localWeilIndex_pfister_sq`、`Section1.DyadicMetaplectic` 的 `derivedIntertwinerProjection_ker_eq_pair`。 |
| §5 与 §5.1，pp.18–19，(5.1)–(5.3)、命题 5.1 | §5 整体 **PARTIAL**，本行主要结论 **VERIFIED**。旧 §2、§2.1，p.4，(2.1)–(2.3)、命题 2.1。公式换号、变量字形调整；命题重写，稳定、不可约及维数三项相同。 | `Section1.DyadicWeil` 的 `localSchrodinger_apply`、`localIntertwiner_lattice_stable`；`Section2.CanonicalRoots` 的 `omegaPsi_canonicalDifferenceRoot`、`omegaPsi_canonicalShortRoot`、`omegaPsi_canonicalLongRoot`、`tauL_longRoot_parameter_ideal`、`tauL_shortRoot_parameter_ideal`、`tauL_differenceRoot_parameter_ideal`、`tauL_negativeLongRoot_parameter_ideal`、`tauL_negativeShortRoot_parameter_ideal`；`Section1.DyadicLatticeModel` 的 `fourierPairingChar_integral`、`fourierPairingChar_injective`；`Section2.LatticeRepresentation` 的 `tauL_isIrreducible` 配合 `Section1.DyadicTopology` 的 `tauL_finrank`，给出原空间维数 $q^{en}$。 |
| §5.2，p.19，(5.4)、命题 5.2、(5.6) | **VERIFIED**。旧 §2.2，p.5，(2.4)、命题 2.2、(2.6)。唯一平凡作用提升及有限中心扩张重编号、改述。 | `Section2.CanonicalRoots` 的 `tauL_longRootTorus_deepUnit`、`tauL_shortRootTorus_deepUnit`、`tauL_differenceRootTorus_deepUnit`。`Section2.LevelFour` 的 `levelFour_unique_trivial_lift`、`levelFourSharpEquiv`、`levelFourSharpEquiv_continuous`、`levelFourSection_spec`、`equation_2_6`、`levelFourTau_genuine`、`levelFourTau_isIrreducible` 分别给出提升、连续分裂、正合列与下降表示。 |
| §5.2，p.19，证明中的 (5.5) 及开性 | **PARTIAL**。旧 p.5 (2.5) 是同一块分解。 | `Section1.DyadicTopology` 的 `symplecticBigCell_decomposition` 给出大胞腔分解。现有命题 5.2 的证明用局部环生成，尚需将 (5.5) 在积分模四层、两侧参数属于 $4M_n(𝒪)$ 的断言单独打包。正规性已有实例，$K^♯(4)$ 在 $\widetilde K$ 中开也可由有限维光滑作用与开同余层推出，当前模块没有同名开性终点。 |
| §5.2，p.19，命题 5.3 | **PARTIAL**。旧 p.5 命题 2.3 陈述分裂子群的固定向量，整层的零空间写在命题后。新版把两项并入同一命题。 | `Section2.LevelFour` 的 `levelFourSharp_fixed_iff` 已证 $\mathcal S(F^n)^{K^♯(4)}=S_L$。`Section1.DyadicTopology` 的 `derivedIntertwinerSchwartz_genuine` 与 `Section1.DyadicMetaplectic` 的 `derivedIntertwinerEpsilon_projection` 可直接推出正秩下 $\mathcal S(F^n)^{\widetilde K(4)}=0$；完整零空间等式待接入。 |
| §5.2，p.20，命题 5.4 | **VERIFIED**。旧 p.6 命题 2.4 及其后随的复系数上同调结论。新版把三项合并。 | `Section2.LevelFour` 的 `levelFour_extension_nonsplit`、`levelFour_kernel_le_commutator`、`levelFourCohomologyClass_ne_zero`，针对同一有限商与平凡作用的 $\mathbb C^\times$ 系数。 |
| §6 与 §6.1，p.20，(6.1)–(6.2)、引理 6.1 | §6 整体 **PARTIAL**，本小节 **VERIFIED**。旧 §3.1，pp.6–7，(3.1)–(3.2)、引理 3.1。显示公式及 $\operatorname{im}T=J$ 保留，标题及说明改写。 | `Section3.Heisenberg` 的 `latticeHeisenberg_center_eq`、`latticeCentralCharacter_surjective`、`fullPauli_center_eq`、`card_fullPauli`、`fullPauliRepresentation_injective`、`latticePauliEquiv_intertwines`、`finitePauliZ_mul_X`、`tauL_fullPauli_covariance`、`latticeWeilReduction_spec` 覆盖实际商、标签与协变。引理 6.1 及后随长根公式用 `residueSquareAdjoint_spec`、`residueSquareAdjoint_range`、`latticeLongRoot_two_finite`、`tauL_negativeLongRoot_two_finite`。 |
| §6.2，pp.20–21，定理 6.2 | **VERIFIED**。旧 p.7 定理 3.2，实际像、奇偶相位与 $m_e q^{2n\lceil e/2\rceil}$ 相同，题名与行文改变。 | `Section3.CongruenceImage` 的 `pauliJ_eq_closure`、`mem_pauliJ_iff`、`metaplecticLevelTwo_tauL_image`、`latticeWeilLevelTwoOperators_eq_pauliJ`、`latticeWeilLevelTwo_scalar_even`、`latticeWeilLevelTwo_scalar_odd`。`Section3.CongruenceOrder` 的 `metaplecticLevelTwo_tauL_image_card` 计算原表示在整层上的实际像。 |
| §6.2，p.21，证明中的 (6.3)–(6.4) | **NOT_STARTED**（这两条原式）。旧 p.7 (3.3) 是环面平方，(3.4) 对应新 (6.3)，(3.5) 对应新 (6.4)。 | 定理 6.2 的 Lean 证明采用共轭相位和理想层。Hilbert 符号的范数公式及 $\operatorname{Tr}_{F/\mathbb Q_2}(t)\equiv e\operatorname{Tr}_{k/\mathbb F_2}(\bar t)\pmod2$ 仍需独立陈述与证明。 |
| §6.2，p.21，定理 6.3 | **VERIFIED**。旧 p.8 定理 3.3，正合列与全像中心公式相同，编号与表述更新。 | `Section3.Heisenberg` 的 `latticeWeilReduction_surjective`、`latticeWeilReduction_exact`，配合上行实际像识别。`Section3.WeilCenter` 的 `latticeWeilImage_center` 核对在全像中取中心，`residueIdealLayer_half_sq_of_even`、`pauliJ_isMulCommutative_of_even` 给出偶分歧理想平方零及交换性。新版随文另用 ‘elementary abelian up to ±I’；精确指数结论可由有序标准形再打包。 |
| §6.2，p.21，推论 6.4，(6.5)–(6.6) | **VERIFIED**。旧 p.8 推论 3.4，(3.6)–(3.7)；四个群阶和核秩相同。新版给出 ‘exponent dividing two’，包括平凡核。 | `Section3.GroupOrders` 的 `symplectic_card_finite_field`、`corollary_3_4_relative_orders`、`levelFourTau_ker_sq`、`corollary_3_4_kernel`。核秩为 $f(eD-2n\lceil e/2\rceil)-\mathbf1_{e\text{ odd}}$。 |
| §6.3，pp.21–22，定理 6.5；非分歧重数与射影下降障碍 | **VERIFIED**。旧 pp.8–9 定理 3.5 及 §§3.3.1–3.3.2，旧 (3.8) 在新版取消式号。定理陈述改写，分量数与维数相同。 | `Section3.Restriction` 的 `theorem_3_5`、`levelTwoTau_irreducible_iff`，分量数 $q^{2n\lfloor e/2\rfloor}$，各维数 $q^{n(e\bmod2)}$。`Section3.Multiplicity` 的 `unramified_residue_quotient`、`equation_3_8`、`levelTwo_nonscalar_in_residue_kernel`、`lattice_no_projective_descent`。此处的旧定理 3.5 与新版 p.13 的轨道计数定理 3.5 是两个命题。 |
| §6.3，p.22，分歧惯性段 (6.7) | **NOT_STARTED**（本小节合计 **PARTIAL**）。旧 p.9 §3.3.2 明列待定的惯性群与延拓障碍。 | $e>1,\ m=\lfloor e/2\rfloor,\ h=e-m,\ S=𝒪/ϖ^m𝒪,\ \delta=ϖ^{2h}/2$。待把 `theorem_3_5` 的计数指标与 $\ell\in S^{2n}$ 的实际联合本征空间对应，证明对 $g=\left(\begin{smallmatrix}A&U\\C&D\end{smallmatrix}\right)$、$d(g)=(\operatorname{diag}(A^tC),\operatorname{diag}(U^tD))^t$，惯性条件为 $ϖ^h(g^t\ell-\ell)=T(\delta d(g))$ 于 $R^{2n}$，并证传递作用、指数 $q^{2nm}$、$I_\ell$ 对 $V_\ell$ 的延拓与 $\tau_L\simeq\operatorname{Ind}_{I_\ell}^{\widetilde K}V_\ell$。 |
| §7 与 §7.1，p.22，(7.1)–(7.2) 及射影、门公式 | §7 整体 **PARTIAL**。本行已列原公式 **VERIFIED**。旧 §4.1、§4.1.1，pp.9–10，(4.1)–(4.2)；正合列、中心、$S,H,W$ 和奇单位公式同一数学表达，正文合并。 | `Section4.Q2Clifford` 的 `Q2.equation_4_1`、`Q2.center_eq_mu4`；`Section4.Q2Normalizer` 的 `Q2.conjugation_equiv`、`Q2.clifford_eq_scalar_mul`、`Q2.projective_clifford_equiv`；`Section4.Q2Weyl` 的 `Q2.equation_4_2`、`Q2.odd_unit_weyl_torus` 用 $\psi(1)=i$；`Section4.Q2Gates` 的 `Q2.canonical_generator_entries` 给出四类门条目在 $\mathbb Q(i)$ 中。 |
| §7.1，p.22，改用实 Hadamard 门后的中心 | **PARTIAL**。旧 p.10 说明替换后线性群及相位改变；新版断言新群的标量中心恰为 $\mu_8$。 | `Section4.Q2Gates` 的 `Q2.real_gate_phase` 给出 $(SH)^3=\zeta_8 I$，`Q2.hadamard_changes_group` 证明含此标量并改变群；新群所有标量都属于 $\mu_8 I$ 的上界待补。 |
| §7.1，pp.22–23，命题 7.1 与秩 1、2 表 | **VERIFIED**。旧 p.10 §4.1.2 命题 4.1，块条件和单射结论重排；旧表改为连续文字，数值不变。 | `Section4.Q2Kernel` 的 `Q2.kernel_projection_injective`、`Q2.proposition_4_1_image`、`Q2.proposition_4_1_rank`、`Q2.level_four_orders`；`Section4.FiniteImages` 的 `Q2.small_rank_table` 逐行给出 $(\dim S_L,\lvert E\rvert,\lvert G\rvert,\lvert\ker\bar\tau_L\rvert)=(2,96,96,1),(4,1474560,46080,32)$。 |
| §7.2，p.23，非分歧分支 | **PARTIAL**。旧 §§4.2–4.3 的两个分支合并，非分歧段见旧 pp.10–11。$e=1$、$f>1$ 的严格辛标签包含在旧文已有。 | `Section1.DyadicArithmetic` 的非分歧环同构及 `Section4.FiniteImages` 的 `Unramified.reduction_kernel`、`Unramified.pauli_exact`、`Unramified.pauli_matrix`、`Unramified.clifford_inclusion` 已给出实际核、余群及矩阵嵌入。仍需指定二元辛标签上的限制标量映射，证 $\mathrm{Sp}_{2n}(k)\subsetneq\mathrm{Sp}_{2nf}(\mathbb F_2)$，并与实际共轭相接。酉 Clifford 群含无限标量，仅用像有限不能识别这里的 $k$-线性约束。新版具体引述 Gurevich–Hadani 的四重覆盖、双重覆盖同态及拉回，比较依赖另见 §8。 |
| §7.2，p.23，$\mathbb Q_2(\sqrt 2)$ 与三行比较表 | **PARTIAL**。旧 §4.3，p.11，三个矩阵与三行数值保留；新版压缩叙述，不再单列分歧核阶 16。 | 设 $ϖ^2=2$。特征 $\psi(a+bϖ)=\psi_0(b)$、$\lambda(a+b\epsilon)=b$、有序基 $(0,ϖ,1,1+ϖ)$ 上的 $D_1,D_ϖ,H$、$H^2=1$、$D_1HD_1HD_1=H$、实际像的三生成元和 $P_J=\langle-I,X_\epsilon,Z_\epsilon\rangle\simeq(C_2)^3$ 均待完成。在 $(\dim S_L,\lvert E\rvert,\lvert G\rvert,\lvert Z(G)\rvert)$ 顺序下，$\mathbb Q_2$ 一行 $(2,96,96,4)$ 来自 `Q2.small_rank_table` 与 `Q2.center_eq_mu4`；非分歧二次域一行 $(4,7680,3840,4)$、分歧二次域一行 $(4,6144,384,2)$ 有 §6.2 的通式可用，尚缺具体域实例及对照表声明。 |


## 第一部其余各节：一般有限模型与 Hecke 接口

这些一般陈述在 53 页旧本中没有对应的整节。旧 §1 的二元 Pauli 与 dyadic 单一群的表象，是下表指明的特例。特别要区分新定理 3.5 的酉轨道计数与旧定理 3.5 的无重数限制。

| 新节／页 | 状态 | 新本陈述与现有证明边界 |
|---|---|---|
| §2，pp.7–9 | PARTIAL | 一般有限阿贝尔标号群、任意归一化二上闭链和两群同时作用尚待形式化。旧 §1.2 的双线性中心扩张交换子已在 `Char2Theta.Section1.FiniteBasics` 的 `Char2Theta.BilinearExtension.commutator` 实现。 |
| §2 开头，引理 2.1，p.7 | NOT_STARTED | 指定非退化中心特征商代数是全矩阵块，其维数等于 W 的阶，唯一不可约模及其交织算子。旧 Pauli 模型的 `Char2Theta.Pauli.commutant_scalar`（`Section1.Clifford`）是具体模型。 |
| §2.1，命题 2.2，p.7 | NOT_STARTED | 提升的上闭链、复合与混合交换方程分别为充要条件；缺陷为可加映射及其在改变提升下的变换。段末二元特例复用 `Char2Theta.Heisenberg₂.square` 与 `Char2Theta.projectiveSymplectic_surjective`（`Section1.Clifford`）。 |
| §2.2，定理 2.3，p.8 | NOT_STARTED | 同时线性化需要两个乘子类消失且混合双特征 κ 平凡；包括 κ 的阶界、乘积乘子和线性化的特征扭转。 |
| 注 2.4，p.8 | PARTIAL | 单 qubit 的反交换式由 `Char2Theta.Pauli.Z_mul_X` 在坐标 1 的特例给出（`Section1.Clifford`）；两个内自同构作用的单独分裂以及 κ = −1 在新的一般混合障碍接口中待接。 |
| 命题 2.5，p.8 | NOT_STARTED | 改截面、正交直和的中心积与张量积、有限域迹的中心满射和中心特征表示回拉。 |
| §3，pp.9–16 | NOT_STARTED | 三种特征二形式模型及截断酉轨道。旧 §§1–4 的 dyadic 扩域格不提供这些分类。 |
| §§3.1、3.2，p.9 | NOT_STARTED | 极化 GL×GL 的准确作用、核、中心迹；正交–辛张量模型上的二次修正与同时提升。后者的证明在 §15。 |
| §3.3，命题 3.1，p.10 | NOT_STARTED | 酉张量模型的迹修正及与文献 Heisenberg 扩张的等变比较。 |
| §3.4，定理 3.2，p.11 | NOT_STARTED | 每多一层同余时，酉矩阵标号的子轨道由剩余稳定子在修正商空间上的仿射作用分类。 |
| §3.5，定理 3.3，p.12 | NOT_STARTED | 退化像、交叉配对及零 Gram 层中的自伴随参数，可从等价类恢复酉相似类。 |
| §3.6，命题 3.4，p.13 | NOT_STARTED | 对指定秩二矩阵与 j ≥ 7，等特征纤维有六个子轨道，混合特征有四个。 |
| §3.7，定理 3.5，p.13；引理 3.6，p.14 | NOT_STARTED | 分别为所有 j ≥ 1 的式 (3.10)，以及固定自伴随剩余矩阵的平均核大小、非标量情形迹与行列式的联合分布。 |
| §4，pp.16–18；命题 4.1、注 4.2，p.17 | NOT_STARTED | 双陪集上支撑的算子核、卷积和相反代数约定；式 (4.5) 从两个级数的 Hecke 模检测指定乘数，注 4.2 说明与 Ma–Qiu–Zou 接口的关系。`Section3.Multiplicity` 的现有评价同构限于另一种格表示情形。 |
| §4.1，命题 4.3，p.18 | NOT_STARTED | 普通酉旗的内面板参数 q²，末端参数分别为偶维的 q 和奇维的 q³。 |

## 第二部 §8 与第三部：与 53 页旧本的逐项对应

下表的旧本编号定位纸面上的对应命题或相关段落。新本重组、合并了这些段落；除列出的共用接口外，现有 26 模块止于旧 §4.2 断点。表内每个源条目均为 `NOT_STARTED`，包括由已证低阶数值支持、但需要另建比较映射的条目。

| 新节／页 | 旧本对应 | 状态 | 新本待证结论 |
|---|---|---|---|
| §8 起首，pp.23–24；命题 8.1，p.24 | §5.1，命题 5.1，p.12；§5.2 | NOT_STARTED | 逆不同理想下的自对偶迹格、模四嵌入；中心扩张和 genuine 格表示沿限制标量一起回拉。 |
| §8.1，定理 8.2，p.24 | §§6.1–6.4，定理 6.1–6.3，pp.13–14 | NOT_STARTED | 分别为射影算子相等及标量迹、m = nd ≥ 3 时线性比较、任意秩升至 M ≥ max(nd,3) 的稳定比较。 |
| 注 8.3，p.25 | §6.5，pp.14–15 | NOT_STARTED | 低秩两种相位归一化、平方特征准则、Paull 的秩一反例。 |
| §8.2，命题 8.4，p.25 | §6.6，命题 6.4，pp.15–17 | NOT_STARTED | 对分歧二次域三个生成元同时计算基群矩阵和交织算子；给出有序对群的同构、核和像。§7.2 的阶数只是该结果的一部分输入。 |
| §8.3，推论 8.5，p.26 | §§7.1–7.3，推论 7.1，pp.18–19 | NOT_STARTED | m ≥ 3 的仿射标量相容，稳定化后的同态、像及核 (8.8)，与 Savin 模型的对象区别。 |
| §9.1，命题 9.1，p.26 | §8.1，命题 8.1，p.19 | NOT_STARTED | 一般同时表示的双交换代数判据，含不可约性及互不同构性。 |
| §9.2，命题 9.2、推论 9.3，p.27 | §§8.2–8.3，命题 8.2／推论 8.3，pp.20–21 | NOT_STARTED | 整正交约化满至随机正交群；n ≥ t 时最大秩子空间上的双交换代数与无重数配对；满射另有附录 A 的初等证明。 |
| §9.3，p.28 | §§8.4–8.6，命题 8.4，pp.21–23 | NOT_STARTED | 不稳定例 (2,0,1) 的 SWAP、两不可约块、覆盖中心与中心化子分析。 |
| §10.1，命题 10.1，p.28 | §9.1，命题 9.1，pp.23–25 | NOT_STARTED | 单 qubit 三次与四次张量幂的联合分解和生成矩阵。 |
| §10.2，定理 10.2，p.29 | §9.2，定理 9.2，p.25 | NOT_STARTED | 四次 Pauli 平均投影、完整交换代数、正负空间的不可约重数模、投影及对称部分的秩。 |
| §10.3，p.30 | §§10.1–10.3，pp.26–28 | NOT_STARTED | CSS 基与标签商、S₄→S₃、秩 2/4 分量及 n ≥ 4 的完整重数表。 |
| §11.1，命题 11.1，p.31 | §§11.1–11.3，命题 11.1–11.2，pp.28–30 | NOT_STARTED | 四重直和的辛分裂、作用核、依奇偶的正交覆盖与联合像。旧 `Section4.Q2Kernel` 只给单一格表示的核。 |
| §11.2，引理 11.2，p.31 | §12.1，引理 12.1，p.31 | NOT_STARTED | 四元二次型的各向异性、紧群及三个具体格的轨道。 |
| 定理 11.3，p.32 | §§12.2–12.6，定理 12.2、12.3 与命题 12.4，pp.31–35 | NOT_STARTED | 压缩恒等式、精确像；局部 θ 的不可约性与非零性；Siegel 诱导中的嵌入及连接两个紧型的非整 Levi 元。 |
| §12.1，定理 12.1，p.33 | §§13.1–13.4，命题 13.1、定理 13.2、引理 13.3、命题 13.4、推论 13.5，pp.35–38 | NOT_STARTED | tempered 的 Sp₄ 种子、Sp₈ Langlands 商、以规范化 Jacquet 函子给出的整模同构及嵌入空间。 |
| §12.2，定理 12.2，p.34 | §§14.1–14.5，命题 14.1、定理 14.2，pp.39–42 | NOT_STARTED | 标量扩张后的各向异性判据及 Siegel 主系列 I_F(∓1/2) 的全部子模、交织核像和非分裂扩张。 |
| §13.1，命题 13.1，p.34 | §15，命题 15.1、定理 15.2、推论 15.3，pp.42–44 | NOT_STARTED | 两个 S₃ 商的联合满射、行列式分解，以及无独立新编号的正交平均和重数空间压缩。 |
| §13.2，定理 13.2、13.3，p.35 | §16 命题 16.1／定理 16.2；§17 命题 17.1／定理 17.2，pp.44–47 | NOT_STARTED | 格平移生成的空间、八个正交输入及不可约性；首现秩、有限重数及秩四 Langlands 商。秩一消失回指附录 B。 |
| §13.3，命题 13.4，p.36；定理 13.5，p.37 | §18.1，p.47 把种子的识别列为问题 | NOT_STARTED | 秩三种子的两个紧型，以及指定 Whittaker 归一化下的增强参数。旧本的提问没有给出这两项结论。 |
| §13.4，定理 13.6、引理 13.7，p.39 | 旧本无整族陈述 | NOT_STARTED | 所有 d ≥ 1 的深度零紧诱导／增强参数 (13.6)，以及有限振子重数多项式 (13.7) 的分裂与非分裂特化。 |
| §13.5，p.42 | §18，pp.47–48 的问题经更新 | NOT_STARTED | 原文开放问题。包括剩余六个输入的增强参数、完整 K₄ 限制、两个 Ext¹ 的维数。作为研究边界登记，不设已知真值的证明目标。 |

## 第四至第六部：特征二的有限与等特征模型

这三部没有与 53 页旧本逐条相对的章节，表中每个编号结论均为 `NOT_STARTED`。两个具体的跨部接口是 定理 14.3(ii) 所需的非分歧 Clifford 标签像，以及定理 15.3 所需的 dyadic 格下降。旧本的对应基础分别在 `Char2Theta.Section4.FiniteImages` 和 `Char2Theta.Section2.LevelFour`；两者都没有构造表中的新表示。

| 新节／起始页 | 状态 | 编号陈述和未编号内容 |
|---|---|---|
| §14.1，命题 14.1，p.42 | NOT_STARTED | 用指定固定直线唯一规范化一族交织算子；极化模型的精确辛提升、协变、乘法及算子群归属。 |
| §14.2，引理 14.2，p.42；定理 14.3，p.43 | NOT_STARTED | 自然模与对偶模间的交织子和小二元维数例外；GL 双对的几何中心化子及 Clifford 算子中心化子。 |
| §14.3，定理 14.4，p.43；命题 14.5，p.44 | NOT_STARTED | 有限域矩阵秩分层的级数分解、cuspidal 对偶和长方形障碍；另在**等特征二局部域**上构造带行列式模因子的光滑酉作用。 |
| §15.1，命题 15.1，p.44 | NOT_STARTED | 二次细化给出相容的 Heisenberg 修正，识别正交群，确定何时与辛作用交换。 |
| §15.2，引理 15.2、定理 15.3，p.45 | NOT_STARTED | 二次 Gauss 和的正负号；用 M_A、D_T、ε_Q F_i 构造有限 Weil 表示及其与实际非分歧整二次格的下降。 |
| §15.3，命题 15.4，p.46 | NOT_STARTED | 完全奇异商 N⊥/N 的等距嵌入 J_N 同时交织辛群和正交稳定子的作用，式 (15.6)。 |
| §16.1，定理 16.1，p.47 | NOT_STARTED | 奇异旗轨道、全正交群 Hecke 角、Borel 不变量及带符号字基。 |
| §16.2，注 16.2、定理 16.3，p.48 | NOT_STARTED | 垂直关联和显式 Hecke 算子；分裂／非分裂平面的特化；一般 Laurent 双模及其在 u=q 的实现。 |
| §17，定理 17.1，p.49 | NOT_STARTED | u=1 的 Weyl 群分解，正参数传输；由成对分拆和水平条带给出的双边主系列重数 0 或 1。 |
| §18.1，定理 18.1，p.49 | NOT_STARTED | 任意秩的 Harish–Chandra 限制和整个 theta 提升，含 Levi 上的 GL、辛、正交作用。 |
| §18.2，定理 18.2，p.50 | NOT_STARTED | Lagrangian 关系的缺陷空间与商等距映射，K_L 及所有秩的辛交换代数。 |
| §18.3，定理 18.3，p.50；推论 18.4，p.51 | NOT_STARTED | 原始 Witt 塔的互反对应、全秩 Gram 商分解和投影；各向异性平面的完整对应、次数与 cuspidal 支撑。 |
| §19.1，定理 19.1，p.52 | NOT_STARTED | 形式关系代数的 Fourier–Möbius 基、可实现配对及精确核基。 |
| §19.2，定理 19.2，p.52 | NOT_STARTED | 临界秩的一维核、Dickson 等型分量的 Gram 乘积、本征值以及完整提升的分解与维数。 |
| §19.3，定理 19.3，p.53 | NOT_STARTED | 原始零化理想的单个中心生成元、Dickson 扭转下首现的互补性。 |
| §20，定理 20.1，p.54 | NOT_STARTED | 分裂与非分裂正分量的原始标签、完整主系列分解及精确首现；非分裂负分量的支撑转至第六部。 |
| §21.1，定理 21.1，p.54 | NOT_STARTED | 混合模型中取平凡 GL₁ 型的正交秩一限制和沿旗迭代。 |
| §21.2，推论 21.2、定理 21.3，p.55 | NOT_STARTED | 负分量的唯一 cuspidal 支撑与完整检测；Sp₆ 中相对秩一分解、两种算子标量及参数 q³。 |
| §22.1，定理 22.1，p.56 | NOT_STARTED | 支撑双陪集、归一化交织子以及所有相对秩的 H_l(q;q³)。 |
| §22.2，定理 22.2，p.56 | NOT_STARTED | 点模回文算子、前缀局部化、共同的种子值基、Laurent 双模；负分量完整与原始提升及首现。 |
| §23.1，定理 23.1，p.58 | NOT_STARTED | 环面级数与通常 Borel 级数的双边隔离，唯一第一层输入、Dickson 伴随及最大商的 Gram 特征值。 |
| §23.2，定理 23.2，p.59 | NOT_STARTED | 两端支撑 Hecke 代数 H_w(q,1)、H_ℓ(q,q) 与目标次数比。 |
| §24.1，定理 24.1，p.60 | NOT_STARTED | 由带种子值的显式基给出的非主块与分裂主系列振子双模同构，以及联合谱。 |
| §24.2，定理 24.2，引理 24.3，p.61 | NOT_STARTED | 环面种子全部提升、首现、原始标签、保留的 Gram 商分支；H_m(u,1) 的中心最长元在每个简单模上的标量。 |
| 定理 24.4，p.61；例 24.5，p.63 | NOT_STARTED | 对 (γ,δ) ⊢ s、r ≥ 0 及两侧水平条带，Gram 多项式为 ∏ᵦ(1+εᵦ q^(s+1+ct(b)) z)，λ 侧正、μ 侧负，z=q⁻ⁿ 的范围 n ≥ s+1+δ₁。例子给第一行、第二行迹及更高行分支的核对。 |

## 附录和卷末资料

| 新本 | 53 页旧本 | 状态 | 目标 |
|---|---|---|---|
| 附录 A，p.64 | 附录 A，p.48 起 | NOT_STARTED | 初始模 8 线性系统的相容性，逐位改正非对角项与对角项，在 GL_t(ℤ₂) 中取极限。同 §9.2 命题 9.2 共用一个满射结论。 |
| 附录 B，p.64 | 附录 D，pp.50–52 | NOT_STARTED | 八个非零范数平方类、每类稳定子内的反射置换子群、阶 48 及两张精确特征值频数表；平均为零推出秩一消失并供定理 13.3 使用。 |
| 附录 C，p.65 | 对照另一份 60 节稿；旧附录 C 为有限计算记录 | VERIFIED（文献核对） | 已按该页核对版次和分部节号。无数学声明。 |
| 附录 D，p.66 | 对应用途为旧附录 B | VERIFIED（文献核对） | 已核对主要记号索引。无数学声明。新本 pp.66–68 的参考文献另计 37 条。 |

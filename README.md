# Char2Theta — Lean 4 形式化

目标是形式化 *Dyadic Weil Representations, Clifford Groups, and Theta Correspondence*（2026-10-09 版）。当前覆盖第一章的数学约定、第二章的规范根与模四下降，第三章的有限 Weil 像和限制分解，以及第四章 ℚ₂ 情形的式 (4.1) 、射影 Clifford 群、规范 Weyl 相位、命题 4.1 的表示核与后续数值表，以及非分歧情形的 Pauli 正合列与矩阵嵌入。具体范围见下表。

原文为 [docs/Char2Theta.pdf](docs/Char2Theta.pdf)，SHA-256：`72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。[原文对应核查](docs/tasks/global-review/COVERAGE.md)区分论文陈述、证明基础设施与未完成项；[本轮记录](docs/tasks/ramified-constituents/STATUS.md)和[独立审查](docs/tasks/ramified-constituents/REVIEW.md)说明具体改动及验证边界。第一章原覆盖记录仍保留在[原任务目录](docs/tasks/chapter1-interfaces/COVERAGE.md)。

[68 页专著](docs/Char2Theta_monograph_68p.pdf)的 §7.2 已完成非分歧剩余域辛群的严格嵌入，并证明嵌入的 Weil 算子的 Clifford 标签与剩余域约化相容。正秩且剩余次数 $f>1$ 时，有限 Weil 像在标准 $nf$ 比特有限 Clifford 群中是真子群。分歧二次域 ℚ₂(√2) 的整数基、缩放迹、模二与模四坐标及导子见[第三轮验收](docs/tasks/ramified-quadratic-coefficients/STATUS.md)。秩一情形的两个长根矩阵、归一化 Fourier 矩阵、规范 Weyl 相位为 1 及实际 Weil 像的生成等式见[第四轮验收](docs/tasks/ramified-quadratic-operators/STATUS.md)。第五轮证明了分歧同余像 $P_J\simeq(C_2)^3$ 和第 23 页的三行群阶表，并由阶差得出两二次域的覆盖、实际像和中心分别非同构。[第五轮验收](docs/tasks/quadratic-field-image-table/STATUS.md) · [逐节对照](docs/tasks/monograph-roadmap/CONCORDANCE.md)记录扩展前的覆盖范围，[路线图](docs/tasks/monograph-roadmap/ROADMAP.md)列出后续任务。

## 打开与编译

用 VS Code 打开 [Char2Theta.code-workspace](Char2Theta.code-workspace)，或直接打开本目录。推荐扩展为 `leanprover.lean4`；入口文件是 [Char2Theta.lean](Char2Theta.lean)。

工具链固定为 Lean `v4.32.0`，mathlib 固定为提交 `81a5d257c8e410db227a6665ed08f64fea08e997`（`v4.32.0` 标签）；传递依赖由 `lake-manifest.json` 锁定。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

如果默认缓存目录不可写，可以使用项目内缓存：

```sh
MATHLIB_CACHE_DIR="$PWD/.lake/cache" lake exe cache get
```

## 模块组织与阅读顺序

第一章有 **10 个主题模块**，第二章有 `CanonicalRoots`、`LatticeRepresentation`、`LevelFour`，第三章有 `Heisenberg`、`CongruenceImage`、`CongruenceOrder`、`WeilCenter`、`GroupOrders`、`Restriction`、`Multiplicity`、`RamifiedEigenspaceLabels`、`RamifiedConstituents` 和 `RamifiedInertiaTransport`，第四章有 `Q2Clifford`、`Q2Normalizer`、`Q2Weyl`、`Q2Gates`、`Q2Kernel`、`FiniteImages`、`UnramifiedSymplecticStrict`、`UnramifiedCliffordLabels`、`RamifiedQuadraticCoefficients`、`RamifiedQuadraticOperators` 和 `QuadraticFieldImageTable`。共 **34 个数学模块**，加上总入口与公理审计共 **36 个 Lean 文件**。
每个模块保留中文导读，内部按依赖顺序组织。总入口导入 `Section4.UnramifiedCliffordLabels`、`Section3.RamifiedConstituents`、`Section3.RamifiedInertiaTransport` 和 `Section4.QuadraticFieldImageTable`，
其依赖已包含 `Clifford`，使用 `import Char2Theta` 无需修改。合并后不保留空转发文件。

| 模块 | 内容 | 原直接导入路径的迁移（省略 `Char2Theta.Section1.`） |
|---|---|---|
| [FiniteBasics.lean](Char2Theta/Section1/FiniteBasics.lean) | 中心扩张、有限坐标、复相位、公共特征延拓 | `FiniteBasics`；`extend_unit_character` 从 `SymplecticLifting` 移入 |
| [Clifford.lean](Char2Theta/Section1/Clifford.lean) | Pauli、Heisenberg、自同构、辛提升、正合列 (1.1) | `Pauli`、`Heisenberg`、`PauliAutomorphisms`、`SymplecticLifting`、`CliffordExactSequence` |
| [DyadicArithmetic.lean](Char2Theta/Section1/DyadicArithmetic.lean) | 整数环、剩余域、数值公式、Witt 及模四商比较 | `DyadicArithmetic`、`DyadicQuotients`；`Dyadic` 的算术约定 |
| [DyadicCharacter.lean](Char2Theta/Section1/DyadicCharacter.lean) | 局部域拓扑、导子、核障碍、光滑特征 | `DyadicCharacter`；`DyadicTopology` 的局部域部分、`Dyadic` 的特征约定 |
| [DyadicLatticeModel.lean](Char2Theta/Section1/DyadicLatticeModel.lean) | 格与表示约定、紧开坐标格、有限模型、delta 基及根算子 | `DyadicLatticeModel`、`DyadicWeilOperators`；`DyadicTopology` 的坐标格部分、`Dyadic` 的函数与表示约定 |
| [DyadicFourier.lean](Char2Theta/Section1/DyadicFourier.lean) | Haar 积分、有限限制、归一化、测试函数反演与 Plancherel | `DyadicLocalFourier`、`DyadicFourierNormalization`；`DyadicFourierAnalysis` 的测试函数部分 |
| [DyadicWeil.lean](Char2Theta/Section1/DyadicWeil.lean) | 完整 L² 酉算子、Gaussian 与 Weil 关系、Schrödinger 表示、完整辛作用及协变 | `DyadicFourierAnalysis` 的 L² 部分、`DyadicGaussian` |
| [DyadicPfister.lean](Char2Theta/Section1/DyadicPfister.lean) | 有限域与局部各向异性维数界、整数格和剩余型、Pfister 平方公式、秩一特征、负 Gauss 和及负缺陷存在性 | 局部二次型算术；沿用 `DyadicWeil` 中的指数定义 |
| [DyadicMetaplectic.lean](Char2Theta/Section1/DyadicMetaplectic.lean) | 一般平方指数、Gaussian 正规分解、实际群平方特征及精确二符号核 | 沿用原实际交织群和导出群 |
| [DyadicTopology.lean](Char2Theta/Section1/DyadicTopology.lean) | 原导出群的拓扑、二重覆盖、紧开积分原像、统一 Weil／格表示接口及 `K`-type | 新的覆盖群拓扑主题；前次同名文件的局部域与格内容仍在 `DyadicCharacter`、`DyadicLatticeModel` |
| [CanonicalRoots.lean](Char2Theta/Section2/CanonicalRoots.lean) | 第二章规范根提升、式 (2.2)、有限参数表示、负根积分接口及深单位环面根词 | 新增第二章主题模块 |
| [LatticeRepresentation.lean](Char2Theta/Section2/LatticeRepresentation.lean) | 积分规范根生成原 `K̃`、局部整环消元、单位负 Weil 缺陷及命题 2.1 不可约性 | 第二章格表示证明 |
| [LevelFour.lean](Char2Theta/Section2/LevelFour.lean) | 命题 2.2–2.4、模四分裂、固定向量、有限扩张及非零二上同调类 | 合并原 `Section2.LevelFour`、`Section2.FixedVectors`、`Section2.Cocycle` |
| [Heisenberg.lean](Char2Theta/Section3/Heisenberg.lean) | 实际 Heisenberg 商、标准 Pauli 同构、有限算子与 Weil 协变、模二像投影及平方伴随 | 第三章 §3.1（含引理 3.1）及 §3.2 的部分像结构 |
| [CongruenceImage.lean](Char2Theta/Section3/CongruenceImage.lean) | 实际模二同余像 `P_J`、原格算子生成与标准形、分歧奇偶对应的标量交集 | 第三章 §3.2 定理 3.2 的像识别与标量结论 |
| [CongruenceOrder.lean](Char2Theta/Section3/CongruenceOrder.lean) | 理想层基数、有序算子的标签唯一性及实际像的阶 | 定理 3.2 的群阶 |
| [WeilCenter.lean](Char2Theta/Section3/WeilCenter.lean) | 原格表示整个算子像的中心 | 定理 3.3 的中心 |
| [GroupOrders.lean](Char2Theta/Section3/GroupOrders.lean) | 剩余域及有限层辛群、覆盖群和 Weil 像的阶，以及有限格表示核的同构与秩 | 推论 3.4，式 (3.6)–(3.7) |
| [Restriction.lean](Char2Theta/Section3/Restriction.lean) | 模二同余原像上的格表示，分量数、维数和不可约性判据 | 定理 3.5，§§3.3.1–3.3.2 |
| [Multiplicity.lean](Char2Theta/Section3/Multiplicity.lean) | 重数空间的剩余域辛群作用、等变评价、自身重数和射影下降障碍 | §§3.3.1–3.3.2，式 (3.8) |
| [RamifiedEigenspaceLabels.lean](Char2Theta/Section3/RamifiedEigenspaceLabels.lean) | 中心位移的特征标号、原格共同特征空间的维数与内直和 | 68 页专著 §6.3 第 21–22 页，定理 6.5 的分量标号。[第六轮验收](docs/tasks/ramified-eigenspace-labels/STATUS.md) |
| [RamifiedConstituents.lean](Char2Theta/Section3/RamifiedConstituents.lean) | 模二原像上的具体不可约子表示、两两不等价性及无重数内直和 | 68 页专著 §6.3 第 21–22 页，定理 6.5。[证明与验收](docs/tasks/ramified-constituents/STATUS.md) |
| [RamifiedInertiaTransport.lean](Char2Theta/Section3/RamifiedInertiaTransport.lean) | 中心位移的共轭相位、特征空间的标签运输、惯性群判据、传递性与指数 | 68 页专著 §6.3 第 22 页，式 (6.7)。[第七轮验收](docs/tasks/ramified-inertia-transport/STATUS.md) |
| [Q2Clifford.lean](Char2Theta/Section4/Q2Clifford.lean) | ℚ₂ 的商环、实际算子像的标准 Pauli 核、剩余辛群商与四阶标量中心 | §4.1 式 (4.1)，[检查点与审查](docs/tasks/q2-clifford/STATUS.md) |
| [Q2Normalizer.lean](Char2Theta/Section4/Q2Normalizer.lean) | 原 Weil 算子的酉矩阵实现、Pauli 共轭、Clifford 群的标量分解及射影商 | §4.1 式 (4.1) 后三式，[原文复核与检查点](docs/tasks/q2-normalizer/STATUS.md) |
| [Q2Weyl.lean](Char2Theta/Section4/Q2Weyl.lean) | 秩一规范 Weyl 提升在格表示中的精确 Hadamard 相位与平方，奇单位的 Weyl 和环面公式 | §4.1.1 式 (4.2)，[证明与审查](docs/tasks/q2-weyl/STATUS.md) |
| [Q2Gates.lean](Char2Theta/Section4/Q2Gates.lean) | 一般秩四类规范门的矩阵条目属于 ℚ(i)，实 Hadamard 生成群的八阶标量与两群不等式 | §4.1.1 末段，[证明与审查](docs/tasks/q2-gates/STATUS.md) |
| [Q2Kernel.lean](Char2Theta/Section4/Q2Kernel.lean) | 模四投影在有限格表示核上单射，其像由两个零对角条件和一个零迹条件刻画。给出核的初等二群同构和两个群阶 | §4.1.2 命题 4.1，[证明与审查](docs/tasks/q2-kernel/STATUS.md) |
| [FiniteImages.lean](Char2Theta/Section4/FiniteImages.lean) | 一、二比特的维数与群阶，忠实性判别及覆盖与矩阵像的阶差；非分歧 Weil 像的 Pauli 核与酉 Clifford 嵌入 | §4.1.2 末表、§4.2 首段，[证明与审查](docs/tasks/finite-images/STATUS.md) |
| [UnramifiedSymplecticStrict.lean](Char2Theta/Section4/UnramifiedSymplecticStrict.lean) | 非分歧剩余域辛群在二元 Pauli 标签上的作用、单射与严格包含 | 68 页专著 §7.2，[证明与审查](docs/tasks/unramified-symplectic-strict/STATUS.md) |
| [UnramifiedCliffordLabels.lean](Char2Theta/Section4/UnramifiedCliffordLabels.lean) | 非分歧 Weil 像的 Clifford 标签交换图、剩余域线性判据，以及有限 Clifford 群、酉正规化群和射影商中的真包含 | 68 页专著 §7.2，[证明与审查](docs/tasks/unramified-clifford-labels/STATUS.md) |
| [RamifiedQuadraticCoefficients.lean](Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) | ℚ₂(√2) 的整数基与素元、缩放迹与迹对偶、模二和模四坐标、导子四特征及其二元泛函 | 68 页专著 §7.2 及式 (8.1)，[证明与审查](docs/tasks/ramified-quadratic-coefficients/STATUS.md) |
| [RamifiedQuadraticOperators.lean](Char2Theta/Section4/RamifiedQuadraticOperators.lean) | ℚ₂(√2) 的秩一长根与 Fourier 矩阵、算子关系、规范 Weyl 相位及实际 Weil 像的生成元 | 68 页专著 §7.2 第 23 页，[证明与审查](docs/tasks/ramified-quadratic-operators/STATUS.md) |
| [QuadraticFieldImageTable.lean](Char2Theta/Section4/QuadraticFieldImageTable.lean) | 分歧同余像的三位坐标、秩一群阶表及两个二次域的覆盖、像和中心的非同构 | 68 页专著 §7.2 第 23 页，[证明与审查](docs/tasks/quadratic-field-image-table/STATUS.md) |

局部理论的依赖链为 `FiniteBasics → DyadicArithmetic → DyadicCharacter → DyadicLatticeModel → DyadicFourier → DyadicWeil → DyadicPfister → DyadicMetaplectic → DyadicTopology → Section2.CanonicalRoots → Section2.LatticeRepresentation → Section2.LevelFour → Section3.Heisenberg → Section3.CongruenceImage → Section3.CongruenceOrder → Section3.WeilCenter → Section3.GroupOrders`。`Section3.Restriction` 直接导入 `Section3.CongruenceOrder`。 分歧情形的标签与惯性群从 `Section3.RamifiedEigenspaceLabels` 分出。具体不可约分量在 `Section3.RamifiedConstituents` 中使用 `Section3.Multiplicity` 定义的模二原像，运输及指数见 `Section3.RamifiedInertiaTransport`。
有限群理论为 `FiniteBasics → Clifford`；`Section3.Heisenberg` 在末端引入 `Clifford`，复用标准 Pauli 群和矩阵表示。通用特征延拓保留在公共基础，局部特征模块不依赖 Clifford 理论。

## 结构整理与兼容性

本次将 `FixedVectors` 与 `Cocycle` 合入 `LevelFour`，声明全名保留；直接导入旧文件的代码应改为 `import Char2Theta.Section2.LevelFour`。删除 12 项已被实际表示接口取代的声明及 15 条传递冗余导入。源码引用和编译后类型／证明依赖均已检查，删除集合没有外部调用；明细与替代接口见[整理记录](docs/tasks/global-review/STATUS.md)。无下游调用的论文终点定理仍保留。

以下是前次整理已经删除的接口，保留迁移说明：

| 删除的声明 | 保留内容或直接替代 |
|---|---|
| `BilinearExtension.labelHom` | 没有调用的标签投影包装；实际证明直接使用 `.label` |
| `μ` | 直接使用 mathlib `rootsOfUnity` |
| `Dyadic.ComplexRepresentation` | 直接使用 mathlib `Representation ℂ`；`SmoothRepresentation` 和 `Genuine` 保留 |
| `Dyadic.liftedSubgroup` | 直接使用 mathlib `Subgroup.comap` |
| `binary_field_card` | mathlib `Module.card_eq_pow_finrank`；实际剩余域公式 `residueCard_eq_two_pow` 保留 |
| `Dyadic.smoothConductorFourCharacter` | 保留 `conductorFourCharacter` 及光滑性、导子与存在性定理 |
| `Dyadic.LocalQuadraticDatum.dual` | 删除未调用的数据再包装；`dualForm` 及其极化、配平方定理保留 |
| `Dyadic.localWeilIndexUnit` | 保留 `localWeilIndex` 和带单位模长证明的 `localWeilScalar : unitary ℂ` |

直接引用上述历史名称或旧模块路径的外部代码需要按上表迁移。保留的公开声明经过类型比对；
差异限于宇宙参数和自动证明名、`ComplexRepresentation` 别名展开，以及定义相等的实例项。
合并后另删除 62 条传递冗余导入；每项均由 importGraph 检测，并以重新构建验证。
该次结构整理未改变原文记号、Fourier 正负号、Haar 归一化、定理假设和当时已完成的数学范围。

## 第一节覆盖情况

“定义”只表示对象或条件已经准确写出；“证明”表示存在经过 Lean 内核检查的证明。条件性结果的假设列在声明中，不能当作已从局部域假设推出的事实。

| 原文内容 | 当前状态与入口 |
|---|---|
| §1.1：`𝔽₂ᴺ`、`ℂ[𝔽₂ᴺ]`、delta 向量、`X_a`、`Z_b` | [FiniteBasics.lean](Char2Theta/Section1/FiniteBasics.lean)、[Clifford.lean](Char2Theta/Section1/Clifford.lean) 定义；证明 `X_delta`、`Z_delta`、`Z_mul_X`。有限标签上全体函数与有限支撑函数有相同数学含义，本项目使用全体函数。 |
| Pauli 群乘法、阶数、中心、酉表示 | 证明 `Pauli.card`、`matrix_mul`、`matrix_unitary`、`matrix_injective`、`matrix_delta`、`mem_center_iff`、`matrix_ofCenter`；[Clifford.lean](Char2Theta/Section1/Clifford.lean) 给出与实际算子子群的群同构和该子群的阶数；`pauliCenterEquiv` 的定义域是抽象群 `Pauli N` 的中心，给出它与加法 `ZMod 4` 的群同构。具体算子群的中心可经已有群同构传递；中心元素的算子恰按 `i^s I` 作用。 |
| 完整 Clifford 群 | 用 mathlib 的酉群和正规化子定义 `Clifford`；证明所有单位复标量均属于该群，并证明群无限。另证明 `dim ℋ_N = 2^N`。 |
| 式 (1.1)：有限射影商及其正合列 | **已证明**：[Clifford.lean](Char2Theta/Section1/Clifford.lean) 中 `equation_1_1` 汇总左箭头单射、中间 `Function.MulExact`、右箭头满射；`projectiveClifford_finite` 证明商群有限。中间项是实际酉正规化子除以全部单位标量，右端直接使用 mathlib 的 `Matrix.symplecticGroup (Fin N) F₂`。对任意 `N : ℕ`（包括 0）成立。 |
| §1.2：`H(B)`、`Q(v)=B(v,v)`、平方、交换子 | [FiniteBasics.lean](Char2Theta/Section1/FiniteBasics.lean) 证明一般双加性 cocycle 的群公理；[Clifford.lean](Char2Theta/Section1/Clifford.lean) 证明平方与交换子公式，在极化形式非退化的显式假设下证明中心恰为零标签。 |
| 中心固定自同构保持 `Q`，及 `O(Q) ⊆ Sp(W)` | [Clifford.lean](Char2Theta/Section1/Clifford.lean) 的 `inducedLabelEquiv` 从自同构本身构造线性标签作用；`inducedQuadraticIsometry` 将其封装为 mathlib 的 `QuadraticMap.IsometryEquiv`，无需另给相容线性映射。`inducedLabelEquiv_preserves_polar` 证明其保持极化形式。 |
| 二维各向异性例外 | `anisotropicPlaneQ` 使用 mathlib 的矩阵二次型；证明它在三个非零向量上取值 1，故每个可逆线性变换均保持它。`anisotropicPlane_orthogonal_eq_symplectic` 进一步给出同一线性自同构空间中的正交与保极化形式集合相等；两种二元型的极化形式非退化性均已验证。`hyperbolicPlane_symplectic_not_orthogonal` 给出双曲平面的辛而非正交自同构，证明一般情形可能是严格限制。 |
| 中心为四阶的 `H₄` | 定义原文 cocycle `2x·y'`，证明换坐标群同构 `heisenbergEquivPauli`；加法嵌入 `twoLift : ZMod 2 →+ ZMod 4` 和中心相位 `phase` 均已验证。 |
| affine symplectic 描述、向整个 `Sp(W)` 的满射、`Aut_Z(P_N)` | `PauliAut` 定义中心逐点固定的自同构群；[Clifford.lean](Char2Theta/Section1/Clifford.lean) 的 `exists_correction`、`ofCorrection`、`exists_correction_description` 给出辛变换加中心修正的双向描述，并证明 `toSymplectic_surjective`。`projectiveCliffordEquiv` 证明实际 Clifford 射影商与 `PauliAut` 同构。未另外给修正数据的集合打包独立群结构，也未声称该正合列有群同态截面。 |
| §1.3：dyadic 域、`𝒪,R,A,k,ϖ,d,e,D` | [DyadicArithmetic.lean](Char2Theta/Section1/DyadicArithmetic.lean) 定义 `Integers F` 是 `ℤ_[2]` 在 `F` 中的整闭包，`R,A` 是 `(2)`、`(4)` 的理想商，并从 `[Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]` 推出整数环的有限自由模、Dedekind、局部环、DVR 和分式域实例。 |
| `k=𝒪/ϖ𝒪`、`v(ϖ)=1`、`q=2^f` | [DyadicArithmetic.lean](Char2Theta/Section1/DyadicArithmetic.lean) 建立有限剩余域、特征 2、`𝔽₂`-代数及 `Fintype` 实例；定义 `residueDegree`、`residueCard`，证明 `residueCard_eq_two_pow`。`residueEquivQuotientUniformizer` 给出任意均匀化元下的商环同构；均匀化元存在，原有 `valuation_uniformizer` 可直接用于此整数环。 |
| `d=ef`，`|R|=q^e`，`|A|=q^(2e)` | **已证明**：`degree_eq_ramificationIndex_mul_residueDegree`、`card_R`、`card_A`，汇总于 `dyadic_numerical_identities`。没有额外假设整数环是 DVR 或剩余域有限；`e` 保持原定义 `v_F(2)`。另有 `d,e,f>0`，以及 `R,A` 的有限、非平凡、局部环实例，分别具有特征 2、4 及对应 `ZMod`-代数结构。 |
| 有限函数空间维数 | [DyadicLatticeModel.lean](Char2Theta/Section1/DyadicLatticeModel.lean) 的 `dyadic_finiteLatticeSpace_finrank` 从上述实例证明有限函数模型的维数为 `q^(en)`；`localLatticeSpace_finrank` 经线性同构将此公式传到实际局部子空间 `S_L`，并提供有限维实例。 |
| 非分歧时 `R≃k`、`A≃W₂(k)` | **已证明**：[DyadicArithmetic.lean](Char2Theta/Section1/DyadicArithmetic.lean) 的 `unramifiedREquivResidue`，以及同一文件的 `unramifiedAEquivWittTwo` 给出环同构；Witt 环直接使用 mathlib 的 `TruncatedWittVector 2 2 (Residue F)`。假设是 `e=1`，另证明它等价于 `Algebra.FormallyUnramified ℤ_[2] (Integers F)`。两个同构均与约化到 `k` 相容。 |
| 分歧时 `R` 有非零幂零元，`A≠𝒪/ϖ²𝒪` | **已证明**：在 `1<e` 下，`ramified_R_exists_nonzero_nilpotent` 以均匀化元的模 2 类为见证，它非零且 `e` 次幂为零；`card_quotient_uniformizer_sq_lt_card_A` 对任意均匀化元证明 `q²<q^(2e)`，从而 `ramified_A_not_ringEquiv_quotient_uniformizer_sq` 排除环同构，甚至不存在集合等价。 |
| 加法特征的导子式 (1.2) | 使用 `AddChar F ℂˣ`；`HasConductorFour` 保留 `∀ x∈𝒪, ψ(ax)=1` 的集合等于 `4𝒪`。[DyadicCharacter.lean](Char2Theta/Section1/DyadicCharacter.lean) 的 `characterModFour` 将在 `4𝒪` 上平凡的特征下降到实际商环 `A`，代表元公式由 `characterModFour_mk` 验证。`hasConductorFour_iff_isPrimitive` 证明在此平凡性假设下，(1.2) 等价于下降特征满足 mathlib 的 `AddChar.IsPrimitive`；`conductorCharacter_annihilator` 给出 `(∀b, χ(ab)=1) ↔ a=0`。`SmoothCharacter` 独立表达局部常值性。 |
| 满足 (1.2) 的光滑加法特征存在性 | **已构造并证明**：[DyadicCharacter.lean](Char2Theta/Section1/DyadicCharacter.lean) 给出 `conductorFourCharacter F` 及其导子等式；其中 `exists_smooth_character_conductor_four` 同时给出光滑性和 (1.2)，并证明特征连续。一般地，任何在 `4𝒪` 上平凡的加法特征均光滑。构造使用经典选择，没有指定迹公式或规范化选择。 |
| dyadic 局部域拓扑 | [DyadicCharacter.lean](Char2Theta/Section1/DyadicCharacter.lean) 在相容的 `NormedAlgebra ℚ_[2] F` 下提供 `CompleteSpace`、`ProperSpace`、`IsUltrametricDist` 及整数环的 `CompactSpace` 实例；mathlib 随之提供局部紧、Hausdorff、全不连通及拓扑除环结构。证明 `𝒪` 是闭单位球，`𝒪` 和 `4𝒪` 在 `F` 中均紧开。仅有有限扩张假设时，可开启 `Char2Theta.Dyadic.SpectralTopology` 作用域取得相容谱范数；`exists_smooth_character_conductor_four_spectral` 已用此拓扑证明存在性。 |
| `(𝒪/4𝒪,+) ≃ (ℤ/4ℤ)^d` | **已构造**：[DyadicArithmetic.lean](Char2Theta/Section1/DyadicArithmetic.lean) 的 `AAddEquivModFour`。选择 `𝒪` 的 `ℤ₂`-基后，逐坐标模 4 约化，证明该加法同态满射且核恰为 `(4)`，再使用 mathlib 的商群同构定理。它是依赖基选择的加法群同构，对所有有限 dyadic 扩张成立；没有要求 `e=1`。 |
| 不能把导子条件替换成 `ker ψ=4𝒪` | **已补全连接**：`A_character_not_injective` 将 [DyadicCharacter.lean](Char2Theta/Section1/DyadicCharacter.lean) 的有限群反证转移到实际 `A`；`exists_integral_kernel_outside_four` 在 `d>1`、`ψ` 对 `4𝒪` 平凡时给出额外的整数核元素。`character_kernel_ne_four` 对任意域特征证明 `{a : F ∣ ψ a = 1} ≠ 4𝒪`；若满足 (1.2)，`conductor_four_strictSubset_kernel` 进一步证明 `4𝒪 ⊊ ker ψ`。这些结论不需要光滑性假设。 |
| `W,L`、辛形式、`K`、`K(r)`、`K(ϖ)` | 定义有极化的自由模及原文配对；`K` 直接使用 mathlib 辛群。`preserves_pairing_iff_matrix` 证明保持原配对等价于矩阵属于 `K`；`symplecticAction` 给出其保配对线性作用，适用于任意交换环及任意 `n`。构造环同态上的辛群映射；同余子群定义为该映射的核。`W O n` 可表示积分格，`W F n` 可表示局部空间；`integralPolarizedEmbedding` 现打包实际包含，证明单射、像恰为两份整数格的直积、保持原辛配对，且 `dim_F W=2n`。`integralSymplecticSubgroup_compact_open` 证明积分辛群在局部辛群中紧开。 |
| 复表示、光滑表示、genuine、逆像子群、`μ_r` | 复用 `Representation`、`Subgroup.comap`、`rootsOfUnity`；定义开稳定子条件及指定元素作用为 `-I` 的条件。`Genuine ρ ε` 的语义依赖调用者将 `ε` 选为覆盖核的非平凡元。 |
| `𝒮(F^n)`、`S_L` 与有限商函数空间 | **已构造同构**：[DyadicLatticeModel.lean](Char2Theta/Section1/DyadicLatticeModel.lean) 的 `LocalLatticeSpace` 是原有 `latticeSubmodule` 的别名，保持支撑及平移不变条件。`latticeEquivFinite` 给出 `S_L ≃ₗ[ℂ] ((Fin n → 𝒪/2𝒪) → ℂ)`；正向是限制到整数格并下降到商，逆向是按剩余类取值、格外取零，已验证局部常值、紧支撑及互逆性。 |
| 格子紧开性和 delta 基 | [DyadicLatticeModel.lean](Char2Theta/Section1/DyadicLatticeModel.lean) 证明 `𝒪^n`、非零有理整数倍 `r𝒪^n` 及 `x+2𝒪^n` 均紧开。`latticeDeltaBasis` 由 mathlib 标准函数基传递而来；`latticeDelta_reduceVector_eq_indicator` 对任意整数代表元证明 `δ_[x]=1_(x+2𝒪^n)`，普通支撑和拓扑支撑均恰为该陪集。`latticeDeltaBasis_repr` 和 `latticeDelta_expansion` 给出取值坐标与有限 delta 展开。以上结果对所有 `n : ℕ`（含 0）成立，也适用于分歧扩张。 |
| 式 (2.2) 的上根算子与 `S_L` 稳定性 | **已构造并证明**：[DyadicLatticeModel.lean](Char2Theta/Section1/DyadicLatticeModel.lean) 先在整个 `SchwartzBruhat (Fin n → F)` 上构造坐标剪切、`ψ(t yᵢ²)` 和 `ψ(2t yᵢyⱼ)` 乘法算子，再证明它们保持原有的支撑和 `2𝒪^n` 平移不变条件。限制为 `S_L` 的线性自同构并给出有限坐标公式；`CanonicalRoots` 的实际规范根同态及 `tauL_*Root` 公式证明参数群律和 metaplectic 作用的相容性。 |
| 式 (2.3) 的有限 Fourier 配对和同构 | **已构造并证明**：[DyadicLatticeModel.lean](Char2Theta/Section1/DyadicLatticeModel.lean) 从 (1.2) 证明 `x mod 2 ↦ ψ(2x)` 的本原性和配对非退化，再复用 mathlib 的特征线性无关定理构造 `finiteFourier`。`fourierPairingChar_integral` 验证其核为 `ψ(2x·y)`；`latticeFiniteFourier` 经原有同构传回实际 `S_L`，保留显式非零标量参数。已证明它在 `c=1/√N` 时等于指定 Haar 测度下的局部 Fourier 限制，其中 `N=q^(en)`；`omegaPsi_canonicalWeyl` 与 `derivedIntertwinerWeyl_operator` 给出规范 Weyl 根词的额外 Weil 指数，未将它省略。 |
| 局部 Fourier 算子和 `S_L` 稳定性 | **已构造并证明**：[DyadicFourier.lean](Char2Theta/Section1/DyadicFourier.lean) 用 Borel Haar 测度上的 Bochner 积分定义正号变换 `∫ψ(2x·y)f(x) dμ(x)`，并证明任意局部测试函数的变换仍局部常值、紧支撑，封装为原有 `SchwartzBruhat` 空间的复线性自映射。`localFourierOperator_stable` 证明归一化算子保持原有 `S_L`。 |
| Haar 归一化与准确的有限限制 | **已证明**：[DyadicFourier.lean](Char2Theta/Section1/DyadicFourier.lean) 先令 `vol(2𝒪ⁿ)=1`，缩放后给出 `vol(2𝒪ⁿ)=1/√N`、`vol(𝒪ⁿ)=√N`，并证明此归一化唯一。`localFourierOperator_lattice_eq` 是实际局部算子与 `latticeFiniteFourier (latticeFourierUnit F n)` 在整个 `Fⁿ` 上的等式；系数为 `1/√(q^(en))`。没有假设该限制等式。 |
| 格模型上的 Fourier 反演 | [DyadicFourier.lean](Char2Theta/Section1/DyadicFourier.lean) 复用 mathlib 的特征和正交关系，证明未归一化有限变换的平方为 `N` 乘反射。模 2 标签上的反射是恒等，故 `normalizedLatticeFourier_involutive` 及 `localFourierOperator_sq_on_lattice` 证明归一化有限变换和实际局部算子在 `S_L` 上均平方为恒等。这是下面全空间反演证明的起点；全空间中保留反射 `f(-x)`。 |
| 全 Schwartz–Bruhat 空间的 Fourier 反演 | **已证明**：[DyadicFourier.lean](Char2Theta/Section1/DyadicFourier.lean) 的 `localFourierOperator_sq` 对任意测试函数和任意 `x∈Fⁿ` 证明 `𝓕ψ²f(x)=f(-x)`。`localFourierEquiv` 将实际积分算子封装为整个原有空间的线性同构，`localFourierEquiv_symm_apply` 给出逆变换 `𝓕ψf(-x)`。 |
| Parseval 与 Plancherel | **已证明**：[DyadicFourier.lean](Char2Theta/Section1/DyadicFourier.lean) 从导子推出 `ψ` 取值模长为 1，证明复共轭与 Fourier 的符号关系，再给出任意两测试函数的 Hermitian 积分等式 `localFourierOperator_parseval`，以及平方范数积分保持 `localFourierOperator_plancherel`。平方范数的可积性单独证明；这些积分等式先在整个 Schwartz–Bruhat 空间成立，再用于下述 `L²` 延拓。 |
| Haar 测度的自对偶归一化 | **已验证并证明唯一性**：[DyadicFourier.lean](Char2Theta/Section1/DyadicFourier.lean) 的 `IsSelfDualFourierMeasure` 要求同一 Haar 测度下的两次 Fourier 积分对全部测试函数给出反射。`latticeFourierHaar_isSelfDual` 验证已选测度；`isSelfDualFourierMeasure_iff` 证明任意 Haar 测度满足此条件当且仅当等于所选测度。 |
| 完整 `L²(Fⁿ,μ)` 上的 Fourier 酉算子 | **已构造并证明**：[DyadicWeil.lean](Char2Theta/Section1/DyadicWeil.lean) 的 `LocalL2` 是 mathlib 的 `Lp ℂ 2 μ`，测度仍为 `latticeFourierHaar F n`。`schwartzToL2` 将原有测试函数送到其几乎处处等价类，且单射、稠密；`localFourierL2` 是满射复线性等距同构，`localFourierL2Unitary` 将它封装为有界算子代数的酉元。`localFourierL2_apply_test`、`localFourierL2_coeFn_test` 给出与原算子的类等式和几乎处处积分公式；另证明全 `L²` 上的范数、内积保持，伴随等于逆，连续延拓唯一，以及测试函数逼近下的极限相容性。 |
| 完整 `L²` 上的相位与线性换元 | **已构造并证明**：[DyadicWeil.lean](Char2Theta/Section1/DyadicWeil.lean) 的 `quadraticPhaseL2 Q` 接受任意 mathlib `QuadraticForm F (Fin n → F)`；`linearChangeL2 e` 接受任意 `F`-线性自同构。两者是满射复线性等距同构，并有 `unitary` 封装、全 `L²` 几乎处处代表元公式、参数加法／换元复合律及伴随公式。`localFourierL2_linearChange` 证明 Fourier 的逆转置换元律，`linearChangeL2_quadraticPhase` 证明二次型拉回律。`lowerQuadraticPhaseL2` 定义为 `𝓕ψ⁻¹ M_Q 𝓕ψ`，证明其酉性、加法律及测试函数相容性；利用 `Q(-x)=Q(x)` 证明 `𝓕ψ²` 与上相位可交换，进而得到相反方向的 Fourier 交织公式。 |
| 局部 Heisenberg 群与光滑 Schrödinger 表示 | **已构造并证明**：[DyadicWeil.lean](Char2Theta/Section1/DyadicWeil.lean) 的 `LocalHeisenberg` 复用 `BilinearExtension`，中心 cocycle 为原文 `pairing`，不含 `1/2`。`localHeisenbergHomeomorph` 指定乘积拓扑，并提供 Hausdorff、局部紧、全不连通及拓扑群实例。`localSchrodingerRepresentation` 严格实现式 (2.1)，证明乘法律和中心特征；`localSchrodingerRepresentation_smooth` 证明每个测试向量的稳定子开。 |
| Schrödinger 的完整 L² 酉延拓与 Weil 算子协变 | **已构造并证明**：`localSchrodingerL2Unitary` 是到 mathlib 酉群的群同态，与测试函数表示相容；`localSchrodingerL2_coeFn` 给出任意 L² 元素的几乎处处公式，`localSchrodingerL2_stronglyContinuous` 证明强连续性。`heisenbergWeyl`、`heisenbergLinearChange`、`heisenbergQuadraticShear` 是中心固定群自同构；`localFourierL2_schrodinger`、`linearChangeL2_schrodinger`、`quadraticPhaseL2_schrodinger` 证明相应交织等式，并有测试函数版本。二次型允许退化。没有断言完整 L² 的每个向量光滑；这些自同构与完整辛群作用的连接见下一项。 |
| 完整辛群的 Heisenberg 作用 | **已构造并证明**：`heisenbergSymplecticAction : K O n →* MulAut (LocalHeisenberg O n)` 在任意交换环上按 `(v,t) ↦ (gv,t)` 作用，固定中心坐标子群 `{(0,t)}` 且忠实；在无零因子且 `2 ≠ 0` 时证明中心恰为零标签元素，因而整个中心固定；在赋范域的矩阵／坐标拓扑下联合连续。`symplecticWeyl`、`symplecticLinearChange`、`symplecticQuadraticShear` 是实际辛矩阵，并证明其作用与此前三个自同构相同。另证明换元反向复合律、剪切加法律，以及三条 `*_symplectic_covariance` 全 L² 协变公式。任意辛元素交织算子的存在性由下述导出投影满射性给出；尚未选择全部规范提升。 |
| 局部 Gaussian 积分与 Weil 指数 | **已构造并证明**：[DyadicWeil.lean](Char2Theta/Section1/DyadicWeil.lean) 的 `LocalQuadraticDatum.ofNondegenerate` 从 mathlib 的 `Q.Nondegenerate` 构造可逆极化映射。`gaussianTruncation_stabilizes`、`localGaussianIntegral_eventually_eq`、`tendsto_gaussianIntegral` 证明紧开球积分最终等于 `localGaussianIntegral`；`gaussian_fourier_duality` 给出分布公式。`localWeilIndex` 取该值乘 `√δ(B)`，已证明模长为 1，且原 Gaussian 积分模长为 `1/√δ(B)`。 |
| Weil 指数基础恒等式与对角乘法性 | **已证明**：`localGaussianIntegral_neg`、`localWeilIndex_neg` 给出负二次型的共轭公式；`localGaussianIntegral_congr` 使用完整 Haar 模数，`localWeilIndex_congr` 证明可逆线性换元不变性。`latticeFourierHaar_rankOnePi_map` 识别自对偶坐标乘积测度；`localGaussianIntegral_diagonal`、`localWeilIndex_diagonal` 给出对角非退化型的乘法性，`localWeilIndex_hyperbolic_diagonal` 给出双曲平面指数为一。没有新增 Lean 模块。任意型的平方公式、实际交织群特征及导出核二阶约束现已在 `DyadicMetaplectic` 证明；本行基础恒等式的范围及验收见 [记录](docs/tasks/weil-index-identities/STATUS.md) 与 [独立审查](docs/tasks/weil-index-identities/REVIEW.md)。 |
| 秩一平方指数的乘法性与二符号 cocycle | **已证明**：`localWeilIndex_pfister_sq` 对任意 `a,b : Fˣ` 证明 `γ(⟨1,-a,-b,ab⟩)²=1`；`rankOneWeilSquare_mul` 因而证明 `h(ab)=h(a)h(b)`，没有各向异性或分裂性假设。`rankOneWeilSquareHom` 是单位圆值群同态；另证明 `h(a)²=1`、归一化秩一指数四次方为一，以及 `rankOneWeilDefect` 总取值 `±1`。`localWeilIndex_diagonal_sq` 给出维数与行列式系数控制的平方公式。`linearChangeWeilSquare` 的定义域是线性换元群；完整实际交织群上的平方特征及导出核 `c²=1` 已由下行的新结果补齐。秩一算术见 [记录](docs/tasks/pfister-residue/STATUS.md) 与 [独立审查](docs/tasks/pfister-residue/REVIEW.md)。 |
| 实际交织群平方特征与导出核二阶约束 | **已证明**：`localWeilIndex_sq_det` 给出任意非退化型的平方公式；同时对称主元和正规分解提供可逆下左分块区域，`localIntertwinerBruhatWord_mul` 验证准确的 Gaussian 标量。`localIntertwinerSquareCharacter` 是原 `LocalIntertwiner` 上的群同态，标量限制为 `c²`，并由 `localIntertwinerSquareCharacter_unique` 证明唯一。`localIntertwinerDerived_scalar_sq`、`derivedIntertwinerKernel_eq_one_or_neg_one` 证明实际导出核包含于两符号，未新增域或算术假设。反向包含由下行的正秩结果补齐。 见 [记录](docs/tasks/square-character/STATUS.md) 与 [独立审查](docs/tasks/square-character/REVIEW.md)。 |
| Pfister 公式的局部算术证明 | [DyadicPfister.lean](Char2Theta/Section1/DyadicPfister.lean) 复用 mathlib 的 Chevalley–Warning 定理，证明有限域各向异性型维数至多 2（含特征 2）。由整数单位球的有限格性质和两个剩余层，证明 dyadic 域各向异性型维数至多 4；进而证明每个双 Pfister 型表示 −1。复用 mathlib 的四元数代数，构造该型与其负型的等距换元，再由既有 Weil 指数换元不变性与负型乘积公式推出平方为一。所需极化与非阿基米德估计沿用 [前次算术证明](docs/tasks/pfister-local-arithmetic/STATUS.md)。 |
| 正秩实际导出群的精确核 | **已证明**：`exists_rankOneWeilDefect_neg_one` 从剩余域各向异性二元 Gauss 和构造负乘法缺陷；`localIntertwiner_diagonal_defect_mem_derived` 将其送入原导出群，得到 `localIntertwiner_neg_one_mem_derived`。`derivedIntertwinerProjection_ker_eq_pair` 将核写成 `{1, ε}`，`derivedIntertwinerEpsilon_ne_one` 区分两元，`derivedIntertwinerEpsilon_apply` 证明 `ε` 在完整 L² 上作用为 `−Id`。唯一新增的最终条件是原文已有的 `0<n`；没有增加算术假设。见 [记录](docs/tasks/derived-sign/STATUS.md) 与 [独立审查](docs/tasks/derived-sign/REVIEW.md)。 |
| 带准确标量的 Weil 算子关系 | `localFourier_quadratic_bruhat` 与 `localFourierL2_quadratic_bruhat` 给出同一 Bruhat 公式在测试函数和完整 `L²` 上的版本；`localFourierL2Unitary_quadratic_bruhat` 是 mathlib 酉群中的等式。`localFourierL2Unitary_standard_cubic` 证明标准型 `q=∑xᵢ²` 的 `(𝓕ψ M_q)³=γ(q)·Id`；`localFourierL2Unitary_pow_four` 证明 `𝓕ψ⁴=Id`。不将这些关系表述为完整 metaplectic 群的构造。 |
| 秩一归一化 Weil 指数 | `normalizedRankOneWeilIndex a` 定义为 `γ(a x²)/γ(x²)`，适用于任意 `a : Fˣ`；证明模长为 1，且 `a=1` 时等于 1。`normalizedRankOneWeilIndex_mul_sq` 证明平方类不变性，`normalizedRankOneWeilIndex_sq` 证明平方系数时等于 1。`normalizedRankOneWeilIndex_pow_four` 已证明四次单位根结论；乘法缺陷取值 ±1 亦已证明，尚未将其识别为 Hilbert 符号。 |
| metaplectic 构造的导出群阶段 | `localIntertwinerGroup` 是原辛矩阵与实际 L² 酉算子的协变对子群；标量单位圆单射且居中。`localIntertwinerDerived` 复用 mathlib 的导出子群；通过伸缩交换子证明所有上二次相位及其下共轭属于其中，得到加法提升和测试函数相容。`derivedIntertwinerWeyl_projection`、`derivedIntertwinerWeyl_operator` 证明标准根词投影为 `(x,y)↦(y,−x)`，其算子为 `γ(∑xᵢ²) 𝓕ψ`。向原有完整 `K F n` 的投影满射性已证明。正秩时核恰为 `{±1}` 已证明，因而得到具体的二元素中心扩张；其拓扑二重覆盖性质现由 `DyadicTopology` 证明。 |
| 导出投影到完整辛群的满射性 | **已证明**：`derivedIntertwinerProjection_surjective` 的余域是原有 `K F n`，不是投影像。`symplectic_mem_of_upper_lower` 对任意域证明对称上下剪切生成整个辛群：使用 mathlib 的秩标准形、Schur 分解及 transvection 归纳。`symplecticQuadraticShear_matrix` 与 `localIntertwinerLower_projection_matrix` 将剪切与实际导出群中的相位提升连接；下根使用负二次型以得到正下块。结果也涵盖 `n=0`。 |
| Schrödinger 核、交织作用忠实性及投影核归约 | **已证明**：`localSchrodingerL2Unitary_eq_one_iff` 给出 `ρ(h)=1 ↔ h.label=0 ∧ ψ(h.central)=1`，保留 (1.2) 的真实导子含义。`localIntertwinerOperator_injective`、`derivedIntertwinerOperator_injective` 证明实际酉作用忠实。`localIntertwinerKernelEquivCommutant` 将环境投影核同构到完整酉中心化子；`derivedIntertwinerKernelOperator_range` 将导出核识别为该中心化子与导出算子像的交。`derivedIntertwinerQuotientEquiv` 给出实际导出群除以实际核与完整辛群的同构。`localSchrodinger_commutant_scalar` 现已从紧支撑 Schrödinger 积分、Fourier 反演、秩一算子和稠密性证明完整 L² 有界中心化子的标量性；`localIntertwinerProjection_ker_eq_scalar_range` 证明环境核恰为单位圆标量像，`derivedIntertwinerKernel_scalar`、`derivedIntertwinerKernel_central` 证明实际导出核为中心标量子群。导出核标量阶数至多 2；正秩下的非平凡核元及精确核见 `DyadicMetaplectic`。 |
| 任意交织算子的测试函数作用及整数原像的格表示 | **已构造并证明**：`localIntertwiner_test_exists` 从完整辛群的剪切生成与标量核定理推出任意实际交织算子保持原 Schwartz–Bruhat 空间；`localIntertwinerSchwartz`、`derivedIntertwinerSchwartz` 给出实际群表示，验证忠实性、标量、Fourier、二次相位和 Schrödinger 协变。`mem_lattice_iff_heisenberg_fixed` 将 `S_L` 刻画为标签在 `2L`、中心坐标为零的 Heisenberg 算子的共同固定向量；`localIntertwiner_lattice_stable` 由此证明整个 `Sp(𝒪)` 原像的稳定性。`integralIntertwinerLatticeRepresentation` 与 `integralDerivedIntertwinerLatticeRepresentation` 是实际环境／导出交织群的格表示，不要求生成元公式作为额外假设。**统一接口 `tauL` 直接沿用此表示；`tauLInclusion` 验证它嵌入 `omegaPsi` 的整数原像限制，`tauL_smooth` 与 `tauL_genuine` 分别证明光滑性与 genuine 性。** 见 [记录](docs/tasks/schwartz-intertwiner/STATUS.md) 与 [独立审查](docs/tasks/schwartz-intertwiner/REVIEW.md)。 |
| `Mp(W),p,ε,ωψ,τ_L`、`K`-type | **已补齐第一章接口**：`Mp`、`metaplecticProjection`、`metaplecticEpsilon`、`omegaPsi`、`metaplecticK`、`tauL` 直接沿用原群及作用，具有既证的二重覆盖、精确核和光滑 genuine 性。`metaplecticKlevel`、`metaplecticKuniformizer` 定义实际同余原像，后者与剩余域约化核相容。`metaplecticK_compact_open`、`metaplectic_locallyProfinite` 证明紧开性和局部 profinite 性。`IsKType` 使用 mathlib 不可约性与单射交织映射；`isKType_iff_nonzero` 给出非零交织映射判据，`isKType_of_tauL_occurrence` 将格表示中出现的不可约表示传到完整 Weil 表示。`τ_L` 的不可约性由第二章的 `tauL_isIrreducible` 证明。 |
| 实际 metaplectic 投影的拓扑二重覆盖 | **已证明**：`derivedIntertwinerTopology` 在原实际导出群上由原辛投影和离散测试向量轨道诱导拓扑；`derivedIntertwinerTopology_group` 证明它是 Hausdorff 拓扑群。`derivedIntertwiner_local_section` 构造 Bruhat 开集上的连续局部截面，`derivedIntertwinerProjection_isOpenMap`、`derivedIntertwinerProjection_isCoveringMap` 证明到标准矩阵拓扑下完整 `K F n` 的开映射与覆盖性质；`derivedIntertwinerProjection_fiber_card` 证明每个纤维恰有两元素。最终覆盖结论仅用原文的正秩条件。 |
| 原 Weil 表示的光滑性 | **已证明**：`derivedIntertwinerSchwartz_smooth` 使用上述群拓扑，证明原 `derivedIntertwinerSchwartz` 在整个 Schwartz–Bruhat 空间上每个向量的稳定子开；`derivedIntertwinerSchwartz_genuine` 证明正秩时 `ε` 作用为 `−Id`。二次相位及归一化换元的参数局部恒定性、平方指数特征的局部恒定性均从既有定义推出，无新增算术或分裂假设。 |

这些拓扑定理显式使用 `letI := derivedIntertwinerTopology F n ψ hψ`。底层实际交织群、导出群、投影及算子保持原定义；新的拓扑没有覆盖原类型自动继承的范数子空间实例。光滑性结论针对 Schwartz–Bruhat 测试函数空间。任务范围及核查记录见 [任务说明](docs/tasks/metaplectic-topology/PLAN.md) 与 [状态](docs/tasks/metaplectic-topology/STATUS.md)。

## 第二章当前覆盖

[CanonicalRoots.lean](Char2Theta/Section2/CanonicalRoots.lean) 使用原实际导出群 `Mp`。规范根公式、积分参数下降及相容性均已证明；`LatticeRepresentation` 给出生成性和不可约性。
同投影的加法群同态 `F → Mp` 唯一，从而固定规范提升的中心符号。差根的换元算子通过交换子进入导出群，Haar 因子严格等于一。三类固定基根矩阵与原文式 (2.2) 一致：

```text
ω(x̃_{εᵢ−εⱼ}(t))f(y) = f(y + t yᵢ eⱼ),
ω(x̃_{εᵢ+εⱼ}(t))f(y) = ψ(2t yᵢ yⱼ) f(y),
ω(x̃_{2εᵢ}(t))f(y)   = ψ(t yᵢ²) f(y).
```

前两类要求 `i ≠ j`。定义与已有完整 L² 酉算子相同；整数参数的三类提升属于原 `metaplecticK`，`tauL_canonical*Root` 将实际格表示与原格算子连接。负二次根为 `𝓕ψ⁻¹ M_{−tQ} 𝓕ψ`，并等于实际标准 Weyl 根词的共轭；其矩阵是正的左下块。Weyl 算子仍带原 Gaussian 积分定义的 `γ(∑xᵢ²)`，未换成无标量 Fourier。

现已证明：长根作用按模 `4𝒪` 下降，和根及差根按模 `2𝒪` 下降；通过 mathlib 商群提升得到五类有限参数表示，并补齐实际负根的积分作用。式 (2.4) 按原根词 `h̃α(a)=w̃α(a)w̃α(−1)` 表达，深单位条件为 `a : 𝒪ˣ` 的模四类等于一。参数同余是 `τ_L` 中的算子等式，不断言原 metaplectic 根元素相等。

`integralCanonicalRoots_generate` 证明正秩时五类积分规范根提升的代数生成子群等于原 `metaplecticK`。证明先在局部整环上用对称上下剪切生成整个积分辛群，再由保留准确标量的单位对角 Gaussian 根词与单位负 Weil 缺陷生成中心 −1，最后使用第一章的精确二符号核。无需非分歧假设。

`tauL_isIrreducible` 直接证明原 `tauL` 的 mathlib 不可约性条件。长根相位分离模二标签，delta 分量抽取和实际 Weyl 算子的非零 Fourier 系数迫使非零不变子空间等于全空间。与已有格稳定性和 `tauL_finrank` 合并，即覆盖命题 2.1；不可约性证明还适用于 `n=0`。

命题 2.2 的 `levelFour_unique_trivial_lift` 给出每个 `g ∈ K(4)` 在原积分覆盖中恰有一个作用为恒等的提升。证明使用 mathlib 的拉回环同时记录两个模四相同的积分辛矩阵，并复用对称剪切生成、根参数同余与已归一化的 Weyl 元素。`levelFourSharpEquiv`、`levelFourSection` 和 `levelFourSharpEquiv_continuous` 给出正规子群 `K♯(4)`、其投影同构和连续逆截面。

`equation_2_6` 证明 `1 → μ₂ → K̃/K♯(4) → Sp₂ₙ(𝒪/4𝒪) → 1` 正合，中间群有限，标量符号嵌入其中心。`levelFourTau` 是原格表示在这个商上的下降，保留真正性与不可约性。见[本次任务记录](docs/tasks/level-four/STATUS.md)和[独立审查](docs/tasks/level-four/REVIEW.md)。

`levelFourSharp_fixed_iff` 证明完整 Schwartz–Bruhat 空间中的 `K♯(4)` 固定向量恰为原 `S_L`。`levelFour_exists_sign_commutator` 在实际有限商中构造中心负符号的交换子；`levelFour_kernel_le_commutator` 与 `levelFour_extension_nonsplit` 证明命题 2.4 的两项结论。见[任务记录](docs/tasks/fixed-vectors/STATUS.md)和[独立审查](docs/tasks/fixed-vectors/REVIEW.md)。前次[积分根生成与格表示](docs/tasks/lattice-irreducibility/STATUS.md)、[积分参数下降](docs/tasks/integral-root-descent/STATUS.md)与[规范根公式](docs/tasks/canonical-roots/STATUS.md)的记录保留。

`levelFourCocycle` 从式 (2.6) 的实际商投影选取归一化集合截面，取值于 `rootsOfUnity 2 ℂ`；`levelFourCocycle_spec`、`levelFourCocycle_normalized` 与 `levelFourCocycle_identity` 证明其乘法缺陷公式、归一化和 2-cocycle 恒等式。`levelFourCohomologyClass` 使用 mathlib 的 `groupCohomology.H2`，系数为平凡作用下的乘法群 `ℂˣ`；`Additive` 与 `ULift` 分别适配整数模记法和宇宙层级。`levelFourCohomologyClass_eq_section` 证明截面无关性，`levelFourCohomologyClass_ne_zero` 用已证的中心负符号交换子排除复系数 coboundary。保持原正秩、dyadic 域和导子条件，不要求非分歧。见[任务记录](docs/tasks/cocycle/STATUS.md)和[独立审查](docs/tasks/cocycle/REVIEW.md)。

## 第三章当前覆盖

`IntegralHeisenberg` 沿用原交替配对乘法，用 `integralHeisenbergInclusion` 忠实嵌入原局部群，像恰为所有整数坐标元素。`heisenbergDeepSubgroup` 直接定义 `N_L=2L×4𝒪`，证明乘法、逆元及共轭封闭。`LatticeHeisenbergQuotient` 是实际群商 `H_L/N_L`；标签映射满射到 `(𝒪/2𝒪)²ⁿ`，其核恰为嵌入的加法群 `A`，而 `latticeHeisenberg_center_eq` 证明这也是整个中心。该商群有限。

`latticeCentralCharacter` 将原 `conductorCharacter` 的值域限制为 `μ₄`，证明满射，并复用第一章结果证明 `d>1` 时不忠实。`heisenbergDeep_fixed_iff` 在完整 Schwartz–Bruhat 空间中识别 `N_L` 固定向量恰为原 `S_L`；正规性推出整数 Heisenberg 作用保持格空间。下降表示 `latticeHeisenbergRepresentation` 与原 Schrödinger 算子逐点相容，中心作用恰为 `χ(t)=ψ(t)`。

`FullPauli` 是式 (3.1) 的实际进一步商群 `(H_L/N_L)/ker χ`。`fullPauliCenter` 与 `fullPauliLabel` 给出 `1→μ₄→P_full→R²ⁿ→1`；`latticeHeisenberg_commutator_detects_label` 复用模二字符配对的非退化性，排除商群出现额外中心。因此 `fullPauliCenterEquiv` 识别整个中心，`card_fullPauli` 证明阶数 `4q^(2en)`。`latticeHeisenbergRepresentation_ker` 识别原格作用的精确核；`fullPauliRepresentation` 是忠实下降，拉回及中心作用分别由 `fullPauliRepresentation_mk` 和 `fullPauliRepresentation_center` 核对。没有要求非分歧或正秩。

`fullPauliEquivPauli` 用 `Rⁿ` 上的二元对偶坐标同构到既有标准 `dn`-qubit Pauli 群。中心修正为 `t+u·v`，与有序算子 `iˢX_vZ_u` 一致；`latticePauliEquiv_intertwines` 核对原格作用与标准矩阵表示。`finitePauliX`、`finitePauliZ` 保留式 (3.2) 的减法及原字符符号，交换关系和坐标相容性均已证明。`tauL_fullPauli_covariance` 与 `latticeWeilImage_le_pauliNormalizer` 证明 §3.1 末尾的实际 Weil 正规化作用；标签作用恰为模二辛约化。

`residueSquareAdjoint` 使用 mathlib 的对偶映射构造引理 3.1 的 `T`。`residueSquare_eq_zero_iff`、`residueIdealLayer_annihilator` 和 `residueSquareAdjoint_range` 分别证明平方零理想为 `ϖ^⌈e/2⌉R`、理想层正交公式及 `im T=J=ϖ^⌊e/2⌋R`，并给出上、下长根的实际有限算子公式。`latticeWeilReduction` 是原 `τ_L` 算子像向完整 `Sp₂ₙ(R)` 的满射，其核由 `latticeWeilReduction_exact` 识别为实际模二同余子群的像。

`pauliJ` 是原积分 Heisenberg 群的缩放坐标子群在 `S_L` 上的实际算子像。`pauliJ_eq_closure` 证明它恰由 `μ_{m_e}I`、`X(Jⁿ)`、`Z(Jⁿ)` 生成，`mem_pauliJ_iff` 给出有序标准形。`latticeWeilLevelTwoOperators_eq_pauliJ` 证明整个实际模二像等于该群；`metaplecticLevelTwo_tauL_image` 接回原 `metaplecticKlevel ... 2`，`latticeWeilLevelTwoOperators_eq` 接回既有实际像中的核。`latticeWeilLevelTwo_scalar_even` 与 `latticeWeilLevelTwo_scalar_odd` 分别刻画标量交集为 `{±I}` 与 `μ₄I`。原文的正秩条件 `n≥1` 用于覆盖负恒等元和奇分歧四阶相位的实现。

证明复用原 Heisenberg 协变、`im T=J` 和第二章的局部环辛群生成定理。奇分歧标量由长根共轭 `X_b` 的准确因子 `ψ(ab²)` 产生；偶分歧标量由平方理想落入 `2𝒪` 控制。当前采用这一证明路线，未另行形式化原文以 Hilbert 符号和迹计算写出的式 (3.3)–(3.5)。

第 6 页 §3.1、第 7 页引理 3.1，以及定理 3.2 的实际像、标量奇偶与群阶均已有证明。实际像的阶为 mₑ q^(2n⌈e/2⌉)，见[群阶证明和验收](docs/tasks/congruence-order/STATUS.md)。定理 3.3 中整个 Weil 像的中心见[证明与验收](docs/tasks/weil-center/STATUS.md)。偶分歧时标签理想平方为零与模二同余像交换的证明见[任务记录](docs/tasks/even-pauli/STATUS.md)。推论 3.4 的三个相对阶数公式见[证明与审查](docs/tasks/relative-orders/STATUS.md)。剩余域辛群的乘积公式和式 (3.7) 的核同构与秩见[推论 3.4 验收](docs/tasks/corollary-3-4/STATUS.md)。定理 3.5 给出原模二同余原像上两两不同构的不可约分量及其维数，并推出限制不可约当且仅当 e=1。非分歧时的重数空间、式 (3.8) 的等变评价同构与正秩时所有分歧指数的射影下降障碍见[证明与验收](docs/tasks/multiplicity/STATUS.md)。见[限制分解与验收](docs/tasks/restriction/STATUS.md)。见[本轮任务记录](docs/tasks/congruence-image/STATUS.md)和[独立审查](docs/tasks/congruence-image/REVIEW.md)。既有 [Pauli 坐标](docs/tasks/pauli-coordinates/STATUS.md)、[首个商群](docs/tasks/heisenberg-quotient/STATUS.md)与[式 (3.1)](docs/tasks/full-pauli/STATUS.md)记录保留。

[68 页专著第 22 页 §6.3](docs/Char2Theta_monograph_68p.pdf#page=22) 的式 (6.7) 已证明。[第六轮](docs/tasks/ramified-eigenspace-labels/STATUS.md)给出原格共同特征空间 $V_\ell$ 的标号和内直和分解。[第七轮](docs/tasks/ramified-inertia-transport/STATUS.md)证明 `metaplecticK` 在这些标签上的作用具有传递性。`mem_inertia_iff` 给出 $V_\ell$ 的稳定子 $I_\ell$ 的坐标判据，`inertia_index` 给出 $[\widetilde K:I_\ell]=q^{2nm}$，其中 $m=\lfloor e/2\rfloor$。

[定理 6.5 的标号分解](Char2Theta/Section3/RamifiedConstituents.lean)使用原文第 6 页的 $n\ge 1$。调用 `RamifiedLabels.weight_constituents` 得到 $\ell\in S^{2n}$ 标记的子表示，底层子空间逐个等于原来的 $V_\ell$。每个子表示向一个既有不可约块的非零投影是同构。中心特征区分不同标签，因此这些分量两两不等价。惯性群上的延拓与诱导同构仍待形式化。

## 式 (1.1) 的证明入口

核心声明是 `Char2Theta.equation_1_1`。`projectivePauli_eq_mk` 核对左箭头确实将 `(a,b)` 送到 `X_a Z_b` 的射影类；`projectiveSymplectic_mk` 核对右箭头来自实际共轭作用，而非仅证明另一条抽象正合列。

证明分成三部分：

1. [Clifford.lean](Char2Theta/Section1/Clifford.lean) 从中心固定自同构构造辛标签作用，并证明其核恰为标签给出的内自同构。同一文件用标准基将该辛群同构到 mathlib 辛矩阵群。
2. [Clifford.lean](Char2Theta/Section1/Clifford.lean) 对任意辛变换构造对称 cocycle 差，复用 mathlib 的可除交换群特征延拓定理及四次单位根计数，证明中心修正存在，从而得到满射性。该构造使用经典选择，没有提供可执行的量子门分解算法。
3. [Clifford.lean](Char2Theta/Section1/Clifford.lean) 证明 Pauli 矩阵的交换子代数只有标量，并复用 mathlib 特征内积与交织空间维数公式取得非零交织算子。随后将其归一化为酉算子，识别共轭作用的核为 `U(1)I`，最后通过 mathlib 商群同构定理得到实际射影商。

## §1.3 的拓扑、测度与算子约定

各主题的证明入口见覆盖表，证明顺序与必要条件见相应 Lean 文件开头及内部小节。
以下保留跨模块必须一致的归一化约定。

拓扑定理适用于任意延拓标准 `ℚ₂` 范数的 `NormedAlgebra ℚ_[2] F`。若尚未选择范数，使用 `open scoped Char2Theta.Dyadic.SpectralTopology` 即可从有限扩张假设引入谱范数。该作用域中的结构实例采用低优先级；已有相容赋范结构可以直接使用，无需开启作用域。当前没有另外封装基于 `ValuativeRel` 的 `IsNonarchimedeanLocalField` 类；已建立光滑特征和局部格函数模型所需的拓扑、紧开子群及有限乘积结果。局部函数模型本身无需另外假设加法特征；相位和 Fourier 构造使用任意满足 (1.2) 的 `ψ`，可取已有的 `conductorFourCharacter`。这些算子结果同样适用于分歧扩张及 `n=0`；根算子的群含义仍限于给定的根方向。

令 `N=q^(en)`，局部 Fourier 变换采用如下约定：

\[
\mathcal F_\psi f(y)=\int_{F^n}\psi(2x\cdot y)f(x)\,d\mu(x),\qquad
\mu(2\mathcal O^n)=N^{-1/2},\quad\mu(\mathcal O^n)=N^{1/2}.
\]

因此在格函数上，`𝓕ψ = N^(-1/2) · finiteFourier`，其中有限变换按计数求和。这两个体积已由全空间反演验证为此核的自对偶归一化，并已证明满足自对偶条件的 Haar 测度唯一。对整个 Schwartz–Bruhat 空间，已证明 `𝓕ψ²f(x)=f(-x)` 和 `∫‖𝓕ψf‖² dμ=∫‖f‖² dμ`，两边均使用上述同一测度。完整 `L²(Fⁿ,μ)` 上的延拓使用相同测度，并保持 Hilbert 范数和内积。对于测试函数，延拓后的类以原 Fourier 积分为几乎处处代表元；一般 `L²` 元素由连续延拓定义，没有断言其积分绝对收敛或对任意代表元逐点成立。尚未另外构造 Pontryagin 对偶空间及其 Haar 测度。

全 L² 算子采用以下约定（等式按几乎处处理解）：

\[
M_Q f(x)=\psi(Q(x))f(x),\qquad
D_e f(x)=\sqrt{\delta(e)}\,f(ex),\qquad
\delta(e)\,e_*\mu=\mu.
\]

因此 `δ(e)` 是像的体积缩放因子，推前测度的因子为其倒数；这里使用 mathlib 的内在 Haar 模量，没有另外证明它与局部绝对值下行列式的公式。换元采用拉回约定，故 `D_e D_a = D_(a∘e)`。已证明 `𝓕ψ D_e = D_(e⁻ᵀ) 𝓕ψ`、`D_e M_Q = M_(Q∘e) D_e`，以及 `N_Q := 𝓕ψ⁻¹ M_Q 𝓕ψ` 的两个交织式 `𝓕ψ N_Q = M_Q 𝓕ψ`、`𝓕ψ M_Q = N_Q 𝓕ψ`。`N_Q` 表示这一明确的酉共轭算子；`omegaPsi_canonicalNegativeQuadraticRoot` 将负根参数 `t` 的作用识别为 `N_(-tQ)`，保留负号。

局部 Heisenberg 群保留 `H(W)=W×F`、中心项 `t+t′+⟨v,v′⟩`，其表示为

```text
ρψ(x,y,t)f(z) = ψ(t + 2x·z − x·y) f(z − y).
```

它在测试函数上满足开稳定子的光滑性条件，在完整 L² 上给出强连续酉表示；后一公式按几乎处处理解。令 `B_Q` 为 mathlib 关联双线性型经坐标对偶构造的极化映射，即 `x·B_Q y=Q.associated y x`，则

```text
𝓕ψ ρψ(x,y,t) = ρψ(y,−x,t) 𝓕ψ,
D_e ρψ(x,y,t) = ρψ(eᵀx,e⁻¹y,t) D_e,
M_Q ρψ(x,y,t) = ρψ(x+B_Q y,y,t) M_Q.
```

这些公式同时在测试函数和完整 L² 上成立。三种标记变换已识别为实际辛矩阵，其 Heisenberg 作用均为 `heisenbergSymplecticAction` 的特例；在此特征零局部域上，完整辛群的作用固定整个中心、忠实且联合连续。此处 `Q` 可退化；下述 Gaussian 积分仍要求非退化。协变性本身不能确定交织算子的中心标量，已补齐原导出群的精确二符号核，原文 `ωψ`、`τ_L` 的统一接口现已补齐；第二章的三类规范提升现由加法提升唯一性及固定基根矩阵识别。

Gaussian 理论使用同一个自对偶测度。对非退化型 `Q`，令 `B` 满足 `Q(x+y)=Q(x)+Q(y)+2x·By`，并令 `Q∨=Q∘B⁻¹`。已证明

```text
C(Q) = ∫_{‖x‖≤r} ψ(Q(x)) dμ(x)       （所有足够大的 r，值完全相同）
γ(Q) = √δ(B) · C(Q),                  |γ(Q)| = 1
𝓕ψ M_Q 𝓕ψ = γ(Q) M_(-Q∨) D_(B⁻¹) 𝓕ψ⁻¹ M_(-Q∨).
```

这里的积分始终在紧集上；没有以全空间 Bochner 积分代替振荡积分。等价的分布公式为 `G_Q(𝓕ψ f)=C(Q)G_(-Q∨)(f)`，其中 `G_Q(f)=∫ψ(Q(x))f(x)dμ(x)` 对任意 Schwartz–Bruhat 函数均可积。它也唯一确定 `C(Q)`。在正号 Fourier 约定下，标准型 `q=∑xᵢ²` 满足 `(𝓕ψ M_q)³=γ(q)·Id`，全空间还满足 `𝓕ψ⁴=Id`；这两式均已封装为酉群等式。秩一归一化指数另定义为 `γ(a x²)/γ(x²)`，不能直接替代 Bruhat 公式中的 `γ(Q)`。已证明归一化秩一指数的四次方为一；另计算特征二各向异性二元 Gauss 和为 `−q`，由此得到局部负指数。尚未给出一般未归一化指数的阶数定理或一般有限 Gauss 和求值。

`scaled_localFourierOperator_lattice_eq` 已证明：若一个提升作用为 `γ·𝓕ψ`，其有限公式系数为 **`γ/√N`**。在具体交织群的导出子群中构造标准 Weyl 根词 `U(q) N(q) U(q)`，`q=∑xᵢ²`，并证明其作用为 `localWeilIndex(q)·𝓕ψ`；该标量由原 Gaussian 积分确定。[Takeda–Wood §1.3](https://arxiv.org/html/1506.05445#S1.SS3) 的规范 Weyl 提升也由根词定义，本项目已将实际导出群和作用接到第一章的 `Mp`、`ωψ`、`τ_L` 接口。第二章式 (2.2) 的三类根公式及负二次根的实际 Weyl 共轭现已证明；积分规范根提升生成 `K̃` 已由 `integralCanonicalRoots_generate` 证明，一般单位根阶数仍属后续工作。

## 两处约定的处理

1. 原文 `H₄` 的 cocycle 是 `2x·y'`，但有序算子 `X_a Z_b` 的乘法产生 `2b·a'`。项目将两者分别命名，群同构明确取 `((x,y),s) ↦ ((y,x),s)`，所以原文的 `H₄` 元素作用为 `i^s X_y Z_x`，没有默默交换公式。
2. 原文辛配对为 `x·y' - x'·y`；本项目 `Dyadic.pairing` 保留此符号。mathlib 的 `Matrix.J` 是其相反数对应的矩阵，保持一个形式与保持其相反数的条件等价。mathlib 同时证明左右转置约定的等价性（`SymplecticGroup.mem_iff'`）。`pairingForm_apply` 已验证有序基下的矩阵为 `-J`；`preserves_pairing_iff_matrix` 和 `symplecticAction_preserves_pairing` 将该符号约定连接到现有矩阵群及其线性作用。

`Pauli.Hilbert` 是有限复函数空间；酉性针对 mathlib 的标准 Hermitian **矩阵**群验证，并未误用普通函数空间的上确界范数作为 Hilbert 范数。`SchwartzBruhat` 指非阿基米德局部常值紧支撑空间，不使用实／复分析中的快速下降 `SchwartzMap`。

## 主要 mathlib 复用

| 主题 | 主要接口 |
|---|---|
| 有限群、正合性与酉实现 | `BilinearForm`、`Matrix.symplecticGroup`、`Matrix.unitaryGroup`、`Function.MulExact`、`QuotientGroup`、`Representation.IntertwiningMap` |
| 整数环、局部环与有限商 | `integralClosure`、`IsDiscreteValuationRing`、`IsLocalRing.ResidueField`、`TruncatedWittVector`、`PadicInt.toZModPow`、`Module.card_eq_pow_finrank` |
| 特征、拓扑与格 | `AddChar.IsPrimitive`、`AddChar.linearIndependent`、`Module.Baer`、`spectralNorm`、`FiniteDimensional.proper`、`IsUltrametricDist`、`LocallyConstant`、`Pi.basisFun` |
| Haar 与 Fourier | `Measure.addHaarMeasure`、`addHaarMeasure_unique`、`integral_add_right_eq_self`、`integral_integral_swap_of_hasCompactSupport`、`distribHaarChar` |
| L²、换元与酉算子 | `Lp`、`MemLp.induction_dense`、`LinearEquiv.extendOfIsometry`、`addEquivAddHaarChar`、`ContinuousLinearMap.holderL`、`Unitary.linearIsometryEquiv` |
| Heisenberg 拓扑、光滑性与协变 | `Representation`、`MulAut`、`Matrix.toLinAlgEquiv`、`Equiv.toHomeomorphOfIsInducing`、`generalized_tube_lemma`、`Lp.compMeasurePreservingₗᵢ`、`QuadraticMap.associated` |
| Gaussian 与非退化性 | `QuadraticMap.Nondegenerate`、`nondegenerate_associated_iff`、`LinearMap.BilinForm.toDual`、`integral_indicator`、`Filter.EventuallyEq`、`unitary` |

## 验证与继续工作

[Audit.lean](Audit.lean) 按声明所属的项目模块检查传递公理依赖，包括私有声明及生成在其他命名空间中的辅助声明；仅允许 Lean/mathlib 的通常基础 `propext`、`Classical.choice`、`Quot.sound`。没有 `sorry`、`admit`、自定义公理或 `native_decide`。这验证已编译声明的证明依赖；它不能代替对数学语义、原文忠实性或上述未完成项的审查。

运行 `./scripts/check.sh` 执行陈述保护、构建覆盖、项目构建、[原文公式检查](harness/SourceContracts.lean)及原有公理审计。公式检查从总入口调用结果，并覆盖真实模二像、标量奇偶、辛配对和局部算子的符号。见[主定理与类型转换审查](docs/tasks/source-semantics/AUDIT.md)。

[第七轮 v3 完整验收](docs/tasks/ramified-inertia-transport/STATUS.md)覆盖 34 个源码模块（含总入口），通过 139/139 条原文契约，完成 3,522 个项目声明的传递公理审计。[独立审查](docs/tasks/ramified-inertia-transport/REVIEW.md)结论为 **PASS**。

[全项目清单](harness/tasks/global-review.json)列出 1,660 项公开声明。查阅[原文覆盖表](docs/tasks/global-review/COVERAGE.md)、[本轮验收](docs/tasks/ramified-constituents/STATUS.md)与[独立审查](docs/tasks/ramified-constituents/REVIEW.md)。[旧版精简记录](docs/tasks/global-review/STATUS.md)及其回执保留原审查日期和范围。

历史任务文档和外部冻结快照保留其当时版本，不用旧的“待完成”记录描述当前状态。
早期审查入口为 [REVIEW.md](REVIEW.md)（对应 [版本哈希](docs/REVIEW_TARGET.sha256)）；
后续记录按 [harness/tasks.json](harness/tasks.json) 中的 evidence 路径查阅。
第一章还保留[辛配对](docs/tasks/symplectic-pairing/REVIEW.md)、
[辛作用](docs/tasks/symplectic-heisenberg/REVIEW.md)、
[导出群](docs/tasks/metaplectic-derived/REVIEW.md)、
[满射性](docs/tasks/metaplectic-surjectivity/REVIEW.md)、
[中心化子](docs/tasks/metaplectic-commutant/REVIEW.md)和
[精确核](docs/tasks/derived-sign/REVIEW.md)等阶段报告。未完成项以当前覆盖表为准。

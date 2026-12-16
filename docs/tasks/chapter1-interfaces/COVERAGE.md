# 第一章逐项覆盖核查

核对原文：`docs/Char2Theta.pdf` 第 2–3 页，2026-10-09 版，第一章 *Notation and conventions*。此表区分原文正文的定义、数学断言和解释性引用；不将第二章起的生成元公式、不可约性或 theta correspondence 计入第一章。

| 原文范围 | Lean 对象或结论 |
|---|---|
| 复表示、局部 profinite 群的光滑表示约定 | 复用 `Representation ℂ`；`SmoothRepresentation` 是逐向量开稳定子条件。实际 `Mp` 的 Hausdorff 拓扑群、局部紧和全不连通性质、`omegaPsi` 的光滑性均已证明。 |
| §1.1 有限函数模型、delta 基、`X_a,Z_b` 及交换律 | `FiniteBasics`、`Clifford` 的原定义及 `X_delta`、`Z_delta`、`Z_mul_X`。全体有限集函数与群代数基模型通过同一 delta 基表达。 |
| Pauli 群、中心、阶数与实际酉算子模型 | `Pauli.card`、`mem_center_iff`、`matrix_ofCenter`、`matrix_unitary`、`matrix_injective`、`pauliCenterEquiv` 及实际算子群同构。 |
| 完整酉 Clifford 群、标量、无限性、射影正合列 (1.1) | 实际正规化子 `Clifford`；`equation_1_1` 的单射／正合／满射和 `projectiveClifford_finite`。 |
| §1.2 `H(B)`、平方记录 `Q`、交换子记录极化 | `BilinearExtension` 与 `Heisenberg₂` 的原群、平方及交换子公式。中心结论保留原文的非退化条件。 |
| 中心固定自同构诱导正交标签作用，故也辛 | `inducedLabelEquiv`、`inducedQuadraticIsometry`、`inducedLabelEquiv_preserves_polar`。 |
| 正交限制一般可严格；二维各向异性例外相等 | 新增 `hyperbolicPlane_symplectic_not_orthogonal`、`anisotropicPlane_orthogonal_eq_symplectic`；两种二元型的极化非退化性也已检查。等式在同一线性自同构空间的子集上表述，未引入不同矩阵坐标。 |
| `H₄`、中心相位、辛变换的 mod-4 修正与 `Aut_Z(P_N)` | `heisenbergEquivPauli`、`twoLift`、`phase`；`exists_correction`、`ofCorrection`、`exists_correction_description`、`toSymplectic_surjective`、`projectiveCliffordEquiv`。修正数据没有另包装一个重复的群，也未断言存在群同态截面。 |
| §1.3 有限 dyadic 扩张、整数环、剩余域、均匀化元、`d,e,f,q,R,A,D` | `DyadicArithmetic` 原对象、DVR／分式域／有限域实例、`valuation_uniformizer`、`dyadic_numerical_identities` 以及 `symplecticDimension`。 |
| 非分歧商、分歧幂零元及模 `ϖ²` 比较 | `unramifiedREquivResidue`、`unramifiedAEquivWittTwo`、`ramified_R_exists_nonzero_nilpotent`、`ramified_A_not_ringEquiv_quotient_uniformizer_sq`。 |
| 光滑加法特征与导子 (1.2)，不能改成相等的核 | `conductorFourCharacter`、`exists_smooth_character_conductor_four`、`HasConductorFour`、`AAddEquivModFour`、`character_kernel_ne_four` 及导子／本原性等价。 |
| `W,L=L_X⊕L_Y`、辛配对及辛秩 | 原 `W,pairing,K`；新增 `integralPolarizedEmbedding` 的单射、像与保配对定理，以及 `symplecticSpace_finrank`。辛秩是坐标参数 `n`，向量空间维数为 `2n`。 |
| 实际二重覆盖 `Mp(W),p,ε` 与 genuine Weil 表示 | 新接口 `Mp,metaplecticProjection,metaplecticEpsilon,omegaPsi` 是原实际导出群及作用的别名；原满射、精确核、拓扑覆盖、二元素纤维、光滑与负恒等作用定理直接适用。 |
| `K=Sp(L)`、`K̃=p⁻¹(K)` 为紧群 | 原实际积分嵌入的像 `integralSymplecticSubgroup` 紧开；新增 `metaplecticProjection_isProperMap`、`metaplecticK_compact_open`、`metaplectic_locallyProfinite`。 |
| `μ_r`，`K(r),K̃(r)`，分开的 `K(ϖ)` | 使用 mathlib `rootsOfUnity`；原 `Klevel,Kuniformizer` 与新增 `metaplecticKlevel,metaplecticKuniformizer`。`mem_metaplecticKlevel_iff` 给出实际原像条件；`metaplecticKuniformizer_eq_residue` 连接剩余域约化核。`r=2,4` 是有理整数生成的理想。 |
| `S_L`、有限商函数模型、delta 基及维数 | 原 `LocalLatticeSpace`、`latticeEquivFinite`、`latticeDeltaBasis`、`latticeDelta_reduceVector_eq_indicator`、`localLatticeSpace_finrank`。新增 `tauL_finrank` 保留 `q^(en)`。 |
| `τ_L=ωψ|_{K̃,S_L}` 与 K-type 用语 | `tauL` 直接沿用已证稳定性的实际格表示；`tauLInclusion` 为单射交织映射，`tauL_smooth`、`tauL_genuine` 为其光滑／genuine 性。`IsKType` 定义紧群限制中的不可约子表示，`isKType_iff_nonzero` 复用 Schur 引理；`isKType_of_tauL_occurrence` 给出与格模型的连接。 |

拓扑参数：所有新增 metaplectic 拓扑结论显式使用 `letI := derivedIntertwinerTopology F n ψ hψ`。底层群、表示和投影没有替换；不声称它与原类型自动继承的算子范数拓扑相同。第一章的 `ωψ` 作用于 Schwartz–Bruhat 空间，不断言每个完整 L² 向量均光滑。

范围边界：第一章关于 Paull、Takeda–Wood、四阶段论证安排，以及“两个像的标量中心不必相同，见 §5.2”的文字是解释或后文指引。本项目沿用其对象区分，不把这些书目／历史说明当作独立 Lean 定理。第一章将 `τ_L` 称为 lattice representation，并未在本章给出或要求证明其不可约性；`IsKType` 的不可约条件不能反过来当作 `tauL` 不可约的证明。全部规范根提升与生成元公式、一般 Weil 指数阶数、积分根提升的生成定理仍属第二章及后续任务。

此表是数学对象与陈述的覆盖映射。当前新增证明的完整机械验收见 `VERIFICATION.json`，隔离上下文独立审查见 `REVIEW.md`；不能用覆盖表替代任一项验收。

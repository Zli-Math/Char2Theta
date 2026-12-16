# §7.2 非分歧 Weil 像的 Clifford 标签与真包含

任务 ID 为 `unramified-clifford-labels`。拟建模块 `Char2Theta/Section4/UnramifiedCliffordLabels.lean`，只需直接导入 `Char2Theta.Section4.UnramifiedSymplecticStrict`。本轮交付一个定义与八个独立命题头的类型检查结果，证明和快照冻结留到下一阶段。

## 原文与断点

第 23 页 §7.2 首段取 $e=1$、$f>1$、$n>0$。在 $Q=nf$ 比特坐标中，短正合列 $1\to P_Q\to G_{F,n}\to\operatorname{Sp}_{2n}(k)\to1$ 给出有限 Weil 群的剩余域标签。要从这条序列读出 Clifford 真包含，需要把最后一箭与同一个 Weil 矩阵对标准 Pauli 群的共轭对应起来。第 22 页 §7.1 还区分有限矩阵群 $G_Q$、酉正规化群 $\mathrm{Cl}_Q=U(1)G_Q$ 及公共射影群 $G_Q/\mu_4\simeq\mathrm{Cl}_Q/U(1)$。[68 页本，第 22–23 页](../../Char2Theta_monograph_68p.pdf#page=22) · [路线图](../monograph-roadmap/ROADMAP.md)

| 现有模块 | 本轮使用的公开接口 |
|---|---|
| [Section4/FiniteImages](../../../Char2Theta/Section4/FiniteImages.lean) | `reduction` 的定义域是实际算子群 `latticeWeilImage`。`pauli_exact` 给出其满射性，`pauli_matrix` 确定坐标中的标准矩阵，`clifford_inclusion` 给出单射、有限像和逐元素的 `weilMatrix` 等式。 |
| [Section4/UnramifiedSymplecticStrict](../../../Char2Theta/Section4/UnramifiedSymplecticStrict.lean) | `residueLabelCoordinates_pauli` 固定平移与调制的次序，`residueLabelCoordinates_pairing` 标识二元配对。`residue_symplectic_strict` 同时给出 `ActsOnResidueLabels`、单射和真像。 |
| [Section1/Clifford](../../../Char2Theta/Section1/Clifford.lean) | `cliffordAut_formula` 表示实际共轭，`projectiveSymplectic_mk` 给出其在商上的辛矩阵。`projectiveSymplectic_surjective` 的定义域是 `ProjectiveClifford Q`，再用商映射的满射性可得到正规化算子。 |
| [Section3/Heisenberg](../../../Char2Theta/Section3/Heisenberg.lean) | `tauL_fullPauli_covariance`、`fullPauliSymplectic_label`、`latticeWeilReduction_spec` 分别确定共轭、模二标签和下降到算子像的约化。`binaryCharacter_annihilator` 用于恢复 $k$ 值配对。 |

## 目标群与相位

用 `cliffordEmbedding` 选择 `clifford_inclusion` 的见证。它的矩阵由 `weilMatrix` 逐项确定。对剩余域同态 $\iota$ 保留量化，因此同一个交换图适用于首轮给出的任意兼容见证。第 2–6 项在酉正规化群及其射影商上工作。第 7–8 项比较 §7.1 取 $\psi_0(1)=i$ 的标准有限群，只对比较侧的 $\mathbf Q_2$ 特征作此归一化。线性有限群的包含需要额外证明精确的矩阵相等；射影满射只负责提供遗漏标签的代表元。

## 拟冻结的定义与八个定理头

`πQ` 是模全部酉标量的商映射，`L` 是商映射后接二元辛投影。下列八个头部与临时检查文件逐项对应。

```lean
import Char2Theta.Section4.UnramifiedSymplecticStrict

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.Unramified
open scoped Char2Theta.Dyadic.BorelTopology

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ) (ψ : AddChar F ℂˣ)
  (hψ : HasConductorFour (Integers F).toSubring ψ)
  (he : ramificationIndex (Integers F) = 1) (hn : 0 < n)
local notation "Q" => n * residueDegree F
local notation "k" => Residue F
local notation "G₀" => latticeWeilImage F n ψ hψ
local notation "C" => residueLabelCoordinates F n ψ hψ he
local notation "πQ" => QuotientGroup.mk' (cliffordScalars Q)

def cliffordEmbedding : G₀ →* Clifford Q :=
  (clifford_inclusion F n ψ hψ he hn).choose

local notation "j" => cliffordEmbedding F n ψ hψ he hn
local notation "L" => MonoidHom.comp (projectiveSymplectic Q) πQ

theorem cliffordEmbedding_spec :
    Function.Injective j ∧ ((j).range : Set (Clifford Q)).Finite ∧
      ∀ g, (j g).val.val = weilMatrix F n ψ hψ he g

theorem projectiveSymplectic_cliffordEmbedding (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) (g : G₀) :
    projectiveSymplectic Q (πQ (j g)) = ι (reduction F n ψ hψ he g)

theorem cliffordEmbedding_label_range (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) :
    ((L).comp j).range = ι.range

theorem mem_residue_label_range_iff (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) (s : K F₂ Q) :
    s ∈ ι.range ↔ ∀ (a : k) (v : W k n),
      (C).symm (symplecticAction F₂ Q s (C (a • v))) =
        a • (C).symm (symplecticAction F₂ Q s (C v))

theorem exists_clifford_lift_outside_weil (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) (s : K F₂ Q) (hs : s ∉ ι.range) :
    ∃ U : Clifford Q, L U = s ∧ U ∉ (j).range ∧ πQ U ∉ ((πQ).comp j).range

theorem cliffordEmbedding_ranges_lt_top (hf : 1 < residueDegree F) :
    (j).range < ⊤ ∧ ((πQ).comp j).range < ⊤

theorem weilMatrix_mem_q2_range (hn : 0 < n) (ψ₀ : AddChar ℚ_[2] ℂˣ)
    (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring ψ₀)
    (hi : (ψ₀ 1 : ℂ) = Complex.I) (g : G₀) :
    weilMatrix F n ψ hψ he g ∈ Set.range (Q2.weilMatrix Q ψ₀ h₀)

theorem cliffordEmbedding_range_lt_q2 (hf : 1 < residueDegree F)
    (ψ₀ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring ψ₀)
    (hi : (ψ₀ 1 : ℂ) = Complex.I) (b : Q2.G Q ψ₀ h₀ →* Clifford Q)
    (hb : ∀ g, (b g).val.val = Q2.weilMatrix Q ψ₀ h₀ g) :
    (j).range < b.range

end Char2Theta.Dyadic.Unramified
```

## 证明与验收依据

| 目标 | 证明路径及验收内容 |
|---|---|
| 1. 实际矩阵嵌入 | 取 `clifford_inclusion` 的 `choose_spec`。后续共轭与有限群比较都对同一个 `j` 使用逐矩阵等式。 |
| 2. 交换图 | 把 $g$ 提升为 `tauL` 的原像，把任意 Pauli 标签取为 Pauli 元素的标签并用 `coordinates` 拉回。对 `tauL_fullPauli_covariance` 取矩阵，代入 `pauli_matrix` 与目标 1。用 `cliffordAut_formula`、`Pauli.matrix_injective` 识别共轭后的 Pauli 元，再用 `fullPauliSymplectic_label`、`latticeWeilReduction_spec` 和 $R\simeq k$ 按坐标运输作用。最后由 `projectiveSymplectic_mk`、`ActsOnResidueLabels` 和 `symplecticAction_matrix` 得到矩阵等式。 |
| 3. 全部标签像 | 正向包含对 $g$ 用目标 2。反向包含对任意剩余域矩阵用 `pauli_exact` 的约化满射性取原像，再用同一交换图。 |
| 4. $k$ 线性判据 | 正向展开 `ActsOnResidueLabels`。反向把二元作用搬回 $W(k)$，利用加性和标量条件组成 $k$ 线性映射。将二元配对恒等式也用于 $av,w$，由 `residueLabelCoordinates_pairing` 和 `binaryCharacter_annihilator` 得到 $k$ 值配对相等。用 `preserves_pairing_iff_matrix` 构造剩余域辛矩阵，比较其在每个标签上的作用。 |
| 5. 指定遗漏标签的提升 | 先用 `projectiveSymplectic_surjective` 提升给定的 $s$，再用 `QuotientGroup.mk'_surjective` 取同一射影类的正规化算子 $U$。若 $U$ 或其射影类在相应 Weil 像中，目标 3 即给出 $s\in\iota.\mathrm{range}$。 |
| 6. 正规化群及射影商的真包含 | 由 `residue_symplectic_strict` 取兼容同态及像外元素，用目标 5 的同一个 $U$ 和 $[U]$ 分别见证两个真包含。目标 4 指明该标签破坏的标量作用。 |
| 7. 落在标准有限矩阵群 | 用 `integralCanonicalRoots_generate` 归约到整根生成元。在二元基上，正长根、正短根的相位是模四二次式，逐个基向量及其两两和求系数，写成 $S_i^{a_i}$ 和 $CZ_{ij}$ 的乘积。差根是可逆二元线性置换，用行消元写成 CNOT 的乘积。负根用 `tauL_negativeLongRoot`、`tauL_negativeShortRoot` 和 `normalizedLatticeFourier_finite` 化为 Fourier 共轭；对偶基变换是二元可逆置换，逐比特用 §7.1 的 $W_i$ 实现 Hadamard 共轭，整体相位在共轭中抵消。用 `Q2.wire_phase_apply`、`Q2.controlled_gates_apply`、`Q2.wire_weyl_apply` 核对精确矩阵，并将 `Q2.standardSpace` 的所选二元基变换同样写成 CNOT。此项需在证明阶段完成这些生成元计算。 |
| 8. 有限群的真包含 | 目标 7 与 $b$ 的矩阵规格给出 $j.\mathrm{range}\le b.\mathrm{range}$。取目标 5 的 $U$，由 `Q2.clifford_eq_scalar_mul` 给出与 $U$ 相差一个酉标量的 $b(g_0)$。二者具有同一遗漏标签，故 $b(g_0)$ 见证严格性。`Q2.exists_clifford_inclusion` 在 $Q>0$ 时提供满足该规格的 $b$。 |

**本轮检查。** 在项目根目录以 `lake env lean -DwarningAsError=true` 检查 `/tmp` 下的独立文件，退出码为 **0**，无诊断。Lean 为 4.32.0，Mathlib 锁定在 `81a5d257c8e410db227a6665ed08f64fea08e997`。文件保留完整定义体，将每个定理头独立编码为 `def … : Prop := …`，局部关闭 `linter.unusedVariables` 以容纳仅在证明中使用的显式假设。检查覆盖导入、定义、命题和实例解析。八个定理的证明与完整 harness 验收属于下一阶段。

## Phase 2 接入与执行

1. 创建 `Char2Theta/Section4/UnramifiedCliffordLabels.lean` 并接入总入口。依上述顺序登记八个任务目标，依赖 `unramified-symplectic-strict`，在新的外部快照中冻结定义与头部。
2. 从总入口编写源文契约。由首轮取 $\iota$，逐点核对交换图和标量判据，并对同一个遗漏标签取正规化算子及射影类。有限群契约由 `Q2.exists_clifford_inclusion` 取 $b$，分别核对实际矩阵成员关系和 $j.\mathrm{range}<b.\mathrm{range}$。
3. 依次证明八项，每项完成后运行进度检查。最终运行 `bash scripts/check.sh`，交付完整构建、源文契约、公理审计及对照第 22–23 页的独立审查结果。

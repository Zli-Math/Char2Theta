# §7.2 二次域的同余像与群阶表

任务 ID 为 `quadratic-field-image-table`，拟建模块为 `Char2Theta/Section4/QuadraticFieldImageTable.lean`。本轮设计三个定义和九个定理，全部使用已有实例。

## 原文与断点

第 23 页的四列依次是格空间的复维数、模四二重覆盖的阶、原格表示实际像的阶及该像中心的阶。同一项目的 `FiniteImages.lean` 还定义了旧表 `Q2.latticeOrderRow`，其末列是表示核的阶。第 3 轮提供具体域、整数坐标与导子，第 4 轮提供整数代表元 `varpiInt`。表格与同余像的结论只用导子条件，对第 23 页取值 $χ(1)=i$ 的特征可直接调用。[原文第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [路线图第 5 行](../monograph-roadmap/ROADMAP.md)

| 域（秩一） | 维数 | 覆盖阶 | 像阶 | 中心阶 |
|---|---:|---:|---:|---:|
| $ℚ₂$ | 2 | 96 | 96 | 4 |
| 非分歧二次扩张 $E$ | 4 | 7680 | 3840 | 4 |
| $ℚ₂(√2)$ | 4 | 6144 | 384 | 2 |

## 具体域、坐标与算子

取 $ε=ϖ\bmod 2$。第一目标给出主理想、基数与生成元非零，故 $J=\{0,ε\}$。三个生成元都在原格空间的单位群中。`latticeScalar_apply` 将标量 −1 识别为负恒等，`tauL_epsilon_unit` 给出其在二重覆盖中的原像。`latticePauliX` 使用整 Heisenberg 标签的第二分量，`latticePauliZ` 使用第一分量。在有限函数模型中，两者分别作用为 $f(y-ε)$ 与 $(-1)^{λ(εy)}f(y)$，由 `latticePauliX_finite`、`latticePauliZ_finite` 搬回原格。`latticeWeilLevelTwoOperators_eq_pauliJ` 在正秩处识别同余像。下面的逆坐标公式指定全部八个元素，含三个标准基向量各自对应的生成元。逆映射的单射性给出独立性。[实际算子](../../../Char2Theta/Section3/CongruenceImage.lean) · [群的乘法记号](../../../Char2Theta/Section3/GroupOrders.lean)

## 拟冻结的三个定义与九个定理头

```lean
import Char2Theta.Section4.RamifiedQuadraticOperators
import Char2Theta.Section4.FiniteImages

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.QuadraticFieldImageTable
open scoped Char2Theta.Dyadic.BorelTopology
open RamifiedQuadratic

def epsilon : R (Integers F) := Ideal.Quotient.mk (rationalIdeal (Integers F) 2) varpiInt

local notation "J₀" => residueIdealLayer F (ramificationIndex (Integers F) / 2)
local notation "U" => (Module.End ℂ (LocalLatticeSpace F 1))ˣ

theorem epsilon_layer :
    J₀ = Ideal.span {epsilon} ∧ Nat.card J₀ = 2 ∧ epsilon ≠ 0 := by done

section
variable (χ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring χ)
local notation "P" => latticeWeilLevelTwoOperators F 1 (psi χ) (psi_conductor χ h₀)
local notation "S" => latticeScalar F 1 (-1)
local notation "X" => latticePauliX F 1 (psi χ) (psi_conductor χ h₀) (fun _ ↦ epsilon)
local notation "Z" => latticePauliZ F 1 (psi χ) (psi_conductor χ h₀) (fun _ ↦ epsilon)

theorem levelTwo_generators :
    P = Subgroup.closure ({S, X, Z} : Set U) := by done

theorem generator_relations :
    Commute S X ∧ Commute S Z ∧ Commute X Z ∧
      S ^ 2 = 1 ∧ X ^ 2 = 1 ∧ Z ^ 2 = 1 := by done

def generatorWord (b : Fin 3 → ZMod 2) : U :=
  S ^ (b 0).val * X ^ (b 1).val * Z ^ (b 2).val

theorem levelTwo_coordinates :
    ∃ e : P ≃* Multiplicative (Fin 3 → ZMod 2),
      ∀ b : Fin 3 → ZMod 2, (e.symm (Multiplicative.ofAdd b)).val = generatorWord χ h₀ b := by done

end

variable (E : Type*) [NormedField E] [NormedAlgebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E]
  (ψ : AddChar E ℂˣ) (hψ : HasConductorFour (Integers E).toSubring ψ)

def imageRow : ℕ × ℕ × ℕ × ℕ :=
  (Module.finrank ℂ (LocalLatticeSpace E 1), Nat.card (levelFourExtension E 1 ψ hψ),
    Nat.card (latticeWeilImage E 1 ψ hψ), Nat.card (Subgroup.center (latticeWeilImage E 1 ψ hψ)))

theorem rankOne_row_formula :
    let e := ramificationIndex (Integers E)
    let q := residueCard E
    let s := q * (q ^ 2 - 1)
    let m := congruenceScalarOrder E
    imageRow E ψ hψ =
      (q ^ e, 2 * q ^ ((2 * e - 1) * 3) * s,
       m * q ^ (2 * ((e + 1) / 2) + (e - 1) * 3) * s, m) := by done

variable (χ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring χ)

theorem q2_row : imageRow ℚ_[2] χ h₀ = (2, 96, 96, 4) := by done

theorem unramified_row (_he : ramificationIndex (Integers E) = 1) (_hf : residueDegree E = 2) :
    imageRow E ψ hψ = (4, 7680, 3840, 4) := by done

theorem ramified_row :
    imageRow F (psi χ) (psi_conductor χ h₀) = (4, 6144, 384, 2) := by done

local notation "Gᵣ" => latticeWeilImage F 1 (psi χ) (psi_conductor χ h₀)
local notation "Gᵤ" => latticeWeilImage E 1 ψ hψ

theorem quadratic_nonisomorphisms
    (_he : ramificationIndex (Integers E) = 1) (_hf : residueDegree E = 2) :
    IsEmpty (levelFourExtension E 1 ψ hψ ≃* levelFourExtension F 1 (psi χ) (psi_conductor χ h₀)) ∧
      IsEmpty (Gᵤ ≃* Gᵣ) ∧ IsEmpty (Subgroup.center Gᵤ ≃* Subgroup.center Gᵣ) := by done

end Char2Theta.Dyadic.QuadraticFieldImageTable
```

## 证明与验收依据

| 目标 | 证明依据 |
|---|---|
| 1. 标签理想 | 用 `varpi_uniformizer` 取均匀化元，按整数子类型外延与 `varpiInt` 对齐。用 `local_parameters`、`residueIdealLayer_uniformizer`、`residueIdealLayer_card` 化简；`mod_two_coordinates` 将 $ε$ 送至 $(0,1)$。 |
| 2. 生成 | 先用 `latticeWeilLevelTwoOperators_eq_pauliJ`。由 `pauliJ_eq_closure`，标量平方为一，故为 ±1；标签在单点指标上恒取 0 或 $ε$。用 X、Z 的零标签等式和闭包的单位成员资格做正向包含。反向用 `latticeScalar_two_mem_levelTwo`、`latticePauliX_mem_levelTwo` 和 `latticePauliZ_mem_levelTwo`，再用 `Subgroup.closure_le`。 |
| 3. 关系 | 从第 2 项取三个成员；以 `pauliJ_isMulCommutative_of_even` 对子类型取交换等式后投影。标量平方用同态保幂；其余两项分别用 `latticePauliX_add`、`latticePauliZ_add`、特征二与零标签。 |
| 4. 坐标同构 | 以第 2 项把 `generatorWord` 限制到同余像。先对任意平方为一的单位证明二元指数加法对应乘法（只分两个指数的 0、1 四种取值），再用第 3 项换序，得从三位到同余像的同态。三个单位向量给出三个生成元，故同态的像覆盖第 2 项的闭包。用 `pauliJ_card` 算得目标阶 8，与三位的阶相同；用 `Nat.bijective_iff_surjective_and_card` 得到双射，取 `MulEquiv.ofBijective` 的逆。逆坐标公式按构造成立。 |
| 5. 通式 | 用 `localLatticeSpace_finrank`、`corollary_3_4_relative_orders` 与 `symplectic_card_finite_field` 在秩一化简。对 `latticeWeilImage_center` 的子群等式取阶，两边用 `equivMapOfInjective`。包含映射是单射，标量映射的单射由 `latticePauli_normalForm_injective` 固定两个零标签得到；按奇偶拆开 $m=2,4$ 再用 `Complex.card_rootsOfUnity`。 |
| 6–8. 三行 | 将第 5 项分别代入 `Q2.parameters`、任意给定的 $e=1,f=2$、`RamifiedQuadratic.local_parameters`。用 `residueCard_eq_two_pow` 化为自然数等式；三个剩余域辛群的阶依次为 6、60、6。 |
| 9. 三对群 | 对两个二次域的行等式分别投影第二、三、四列。对每个假设的乘法同构用 `Nat.card_congr`，分别与 $7680≠6144$、$3840≠384$、$4≠2$ 矛盾。 |

## 头部预检与实例相容性

```sh
cd /Users/zheli/科研/AI4MATH/Char2Theta
lake env lean -DwarningAsError=true /tmp/r5_header_check.lean
```

上述命令退出码为 **0**，无诊断。计划中的三个定义与九个头部已同临时文件逐字比对。新增全局及 scoped 实例均为 **0**。预检宏匹配完整的 `:= by done` 声明并精化其命题，三个定义按原体精化。文件末尾检查本模块实例扩展的新增条目为空。另外两个 `example` 已通过。第一个在任意格向量 $v$ 上核对 $(−I)v=−v$。第二个将三个标准基向量代入 `generatorWord`，依次得到 $−I,X_ε,Z_ε$。九个目标的证明与默认 200,000 心跳用量留待冻结后逐项验证。

## Phase 2 接入与执行

1. 从总入口导入模块，登记九个目标。源文契约直接调用三行、三对非同构及原格同余像的闭包与坐标公式，以三个标准向量复核标量、平移、调制的顺序。
2. 在新外部目录建立 `init --freeze-headers` 快照，逐目标运行 `bash scripts/check.sh --stage progress`。先证明坐标构造所需的一坐标指数公式，再组合三个坐标，避免展开八乘八个乘积。
3. 最后运行完整 harness、公理审计与独立审查。本轮只进行单人规划。

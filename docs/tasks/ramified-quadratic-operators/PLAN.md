# §7.2 分歧二次域的秩一格算子

任务 ID 为 `ramified-quadratic-operators`，拟建模块为 `Char2Theta/Section4/RamifiedQuadraticOperators.lean`。九个目标沿用第三轮的具体域与导子，在原格空间的可逆自映射群中陈述生成等式。

## 原文与断点

第 23 页依次取指标 $(0,0),(0,1),(1,0),(1,1)$，即 $0,ϖ,1,1+ϖ$。在此顺序下，$D_1$ 的对角项为 $(1,1,1,-1)$，$D_ϖ$ 的对角项为 $(1,-1,i,-i)$，Fourier 核为 $H_{(a,b),(c,d)}=2^{-1}(-1)^{ad+bc}$。同页写明 $H^2=I$、$D_1HD_1HD_1=H$、规范 Weyl 算子的相位为一以及三个算子生成实际像。原页以算子名称给出 Weyl 结论，参数由项目的秩一正负根词约定确定为单位 1，中间负根的参数为 −1。第五轮可直接使用本轮的基、矩阵与像等式处理 $P_J$ 和群阶表。[原文第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [路线图](../monograph-roadmap/ROADMAP.md)

## 具体域、坐标与算子

`finProdFinEquiv` 以 $2a+b$ 编号，随后按第三轮模二坐标同构的逆取剩余类。指标空间与矩阵化沿用 `Q2.qubitSpace` 所用的函数重标号及共轭方式。Fourier 单位直接来自归一化线性等价，正根单位直接来自实际表示。局部打开项目的 Borel 实例。[系数模块](../../../Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) · [秩一矩阵惯例](../../../Char2Theta/Section4/Q2Weyl.lean) · [生成元的单位类型](../../../Char2Theta/Section4/Q2Gates.lean)

## 拟冻结的六个定义与九个定理头

```lean
import Char2Theta.Section4.RamifiedQuadraticCoefficients

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.RamifiedQuadratic
open scoped Char2Theta.Dyadic.BorelTopology Matrix Classical
local notation "O" => Integers F
local notation "L" => LocalLatticeSpace F 1
local notation "U" => (Module.End ℂ L)ˣ

def varpiInt : O := ⟨varpi, (integral_basis.1 _).mpr (by simp [varpi])⟩

def orderedPoint : Fin 4 ≃ (Fin 1 → R O) :=
  let bits : Fin 4 ≃ DualNumber F₂ := (finProdFinEquiv (m := 2) (n := 2)).symm
  (bits.trans mod_two_coordinates.choose.symm.toEquiv).trans (Equiv.funUnique _ _).symm

def orderedSpace : L ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  (latticeEquivFinite F 1).trans (LinearEquiv.funCongrLeft ℂ ℂ orderedPoint)

def orderedMatrix : Module.End ℂ L ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (orderedSpace.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

variable (χ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring χ)
local notation "τ" => Representation.asGroupHom (tauL F 1 (psi χ) (psi_conductor χ h₀))
local notation "x₊" => integralCanonicalLongRootHom F 1 (psi χ) (psi_conductor χ h₀) 0
local notation "x₋" => integralCanonicalNegativeLongRootHom F 1 (psi χ) (psi_conductor χ h₀) 0

def longGate (t : O) : U :=
  τ (integralCanonicalLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 t)

def fourierGate : U := LinearMap.GeneralLinearGroup.ofLinearEquiv
  (normalizedLatticeFourier F 1 (psi χ) (psi_conductor χ h₀))

local notation "D" => longGate χ h₀
local notation "H" => fourierGate χ h₀
local notation "q₄" => Ideal.Quotient.mk (rationalIdeal O 4)

theorem orderedPoint_spec (i : Fin 4) :
    orderedPoint i = reduceVector F 1 (fun _ ↦ ![0, varpiInt, 1, 1 + varpiInt] i) := by done

theorem long_one_matrix (hi : (χ 1 : ℂ) = Complex.I) :
    orderedMatrix (D 1 : Module.End ℂ L) = Matrix.diagonal ![1, 1, 1, -1] := by done

theorem long_varpi_matrix (hi : (χ 1 : ℂ) = Complex.I) :
    orderedMatrix (D varpiInt : Module.End ℂ L) =
      Matrix.diagonal ![1, -1, Complex.I, -Complex.I] := by done

theorem fourier_matrix :
    orderedMatrix (H : Module.End ℂ L) =
      (2 : ℂ)⁻¹ • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1] := by done

theorem gate_relations (hi : (χ 1 : ℂ) = Complex.I) :
    H ^ 2 = 1 ∧ D 1 * H * D 1 * H * D 1 = H := by done

theorem lower_gate (t : O) :
    τ (integralCanonicalNegativeLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 t) =
      H⁻¹ * D (-t) * H := by done

theorem canonical_weyl_gate (hi : (χ 1 : ℂ) = Complex.I) :
    integralCanonicalWeyl F 1 (psi χ) (psi_conductor χ h₀) = canonicalRootWeylWord x₊ x₋ 1 ∧
      τ (canonicalRootWeylWord x₊ x₋ 1) = H := by done

theorem long_gate_coordinates (t : O) :
    ∃ a b : Fin 4, q₄ t = q₄ ((a.val : O) + (b.val : O) * varpiInt) ∧
      D t = D 1 ^ a.val * D varpiInt ^ b.val := by done

theorem latticeWeilImage_eq_closure (hi : (χ 1 : ℂ) = Complex.I) :
    latticeWeilImage F 1 (psi χ) (psi_conductor χ h₀) =
      Subgroup.closure ({D 1, D varpiInt, H} : Set U) := by done

end Char2Theta.Dyadic.RamifiedQuadratic
```

## 证明与验收依据

| 目标 | 证明依据 |
|---|---|
| 1. 指标规格 | 用 `mod_two_coordinates.choose_spec` 计算四个整数代表元的像；用同构的单射性与 `Fin 1` 的唯一坐标还原。 |
| 2–3. 两个对角矩阵 | 在第 $j$ 个 delta 函数上用 `tauL_canonicalLongRoot`、`latticeLongRoot_finite`。对代表元 $x=a+bϖ$，$x^2$ 和 $ϖx^2$ 的第二坐标分别为 $2ab$、$a^2+2b^2$；以 $χ(1)=i$ 算出相位。delta 的取值同时给出全部非对角零项。 |
| 4. Fourier 核 | `normalizedLatticeFourier_finite` 对 delta 求和仅留一项。用指标等价给出标签数 4、正归一化因子 1/2；乘积第二坐标为 $ad+bc$，用 `binary_second_coordinate` 取其奇偶，再用 `binaryCharacterValue_spec` 将二元值转为复数符号。 |
| 5. 算子关系 | 用 `normalizedLatticeFourier_involutive` 取得平方关系。将 braid 的两个端点用 `Units.ext` 与矩阵同构送入矩阵环。先算稀疏对角乘，再按单个行列对求四项和，避免一次展开五重乘积。 |
| 6. 负根 | 对任意 $t$ 使用 `tauL_negativeLongRoot`，以 `tauL_canonicalLongRoot` 替换中间格算子。复合顺序是 $H^{-1}D_{-t}H$。 |
| 7. Weyl 相位 | 沿 `Q2.weyl_rank_one_word` 的秩一展开识别同步提升。把词 $x_+(1)x_-(-1)x_+(1)$ 送入单位群，用第 5、6 项得到 $H$。这个词本身是 $H$ 属于像的具体原像。 |
| 8. 正根参数 | 用 `mod_four_coordinates.2` 的同构把 $t$ 的两个坐标各取 `ZMod.val` 为 $a,b<4$。由代表元规格、保加乘及单射性得模四等式。以 `tauL_longRoot_congr` 搬运，再对 `integralCanonicalLongRootHom` 与表示的复合使用加法对应乘法及自然数幂。 |
| 9. 实际像 | 一个包含方向以第 7 项和两个正根原像应用 `Subgroup.closure_le`。反向把生成子群沿表示取逆像，用 `integralCanonicalRoots_generate` 在 $n=1$ 的结论。正根用第 8 项，负根用第 6、8 项及子群封闭性；其余三族的 $i≠j$ 与 `Fin 1` 相矛盾。 |

## 头部预检与实例相容性

在项目根目录运行下列命令，退出码为 **0**，无警告、无错误。

```sh
cd /Users/zheli/科研/AI4MATH/Char2Theta
lake env lean -DwarningAsError=true /tmp/r4_header_check.lean
```

- **六个定义与九个命题。** Lean 精化全部定义体。`check_header` 读取以 `:= by done` 结尾的声明并精化其命题，沿用第三轮的预检方式。计划中的 Lean 块与预检源码按声明逐字比对，差异仅为预检专用的宏及检查命令。九个证明体和各自的心跳用量留待证明阶段验收。
- **实例注册。** 在所有声明之后，以 `run_cmd` 断言 `Lean.Meta.instanceExtension.ext` 在当前模块的 `newEntries` 为空。Lean 接受该断言。Round 4 新增全局实例 0 个、新增 scoped 实例 0 个，由本模块实例注册引入的菱形为 0 个。
- **实例路径。** Lean 以 `rfl` 核对了域结构与范数域投影、ℚ₂ 代数与范数代数投影，以及整数环嵌入前后的 ℤ₂ 标量作用。格算子所用的 `Fin 1 → F` 可测结构由 `BorelSpace.measurable_eq` 识别为 Borel σ 代数。
- **实际算子入口。** 两个 `rfl` 用例分别把 `longGate χ h₀ t` 的底层自映射识别为参数 $t$ 的 `tauL` 作用，把 `fourierGate χ h₀` 的底层自映射识别为 `normalizedLatticeFourier` 的线性映射。两者均使用同一个 `psi_conductor χ h₀`。

## Phase 2 接入与执行

1. 从总入口导入新模块，在任务清单登记九个目标。源文契约从基域导子及 $χ(1)=i$ 调用有序基、两张对角矩阵、Fourier 矩阵、算子关系和像等式。以 `canonicalRootWeylWord x₊ x₋ 1` 为原像见证，在真实的 `latticeWeilImage` 中检验 $H$ 的成员资格。
2. 核对契约后，在新的外部目录执行 `init --freeze-headers`。按序完成证明并逐项运行 `bash scripts/check.sh --stage progress`，以默认 200,000 心跳检查各证明。
3. 完成后运行完整 harness、公理审计与独立审查。本轮为单人规划，独立审查待后续执行。

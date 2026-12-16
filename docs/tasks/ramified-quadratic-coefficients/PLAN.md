# §7.2 分歧二次域的整数坐标、迹与导子

任务 ID 为 `ramified-quadratic-coefficients`，模块为 `Char2Theta/Section4/RamifiedQuadraticCoefficients.lean`。九个目标使用同一个具体域、项目的整数环和原格表示。

## 原文与断点

第 23 页 §7.2 第二段取 ϖ² = 2，基特征的核为 4ℤ₂ 且 ψ₀(1) = i。式 (8.1) 在这里取 δ = 2ϖ、u = 1。第 3 轮给出系数，第四轮使用顺序 0、ϖ、1、1+ϖ 及上述相位，第五轮代入群阶公式。[原文第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [路线图](../monograph-roadmap/ROADMAP.md)

## 具体域、整数环与相位

`Char2Theta.Dyadic.Integers F` 在 `DyadicArithmetic.lean` 中定义为 ℤ₂ 在 F 中的整闭包。`integers_eq_closedBall` 将它识别为闭单位球。`QuadraticAlgebra` 提供两个域坐标、二次乘法、代数范数及有限基。如果 $r^2=2$，取二进赋值得 $2v_2(r)=1$。这个矛盾给出 Mathlib 的域实例所需的无根条件，并可用 `QuadraticAlgebra.norm_eq_zero_iff_eq_zero` 得到代数范数非退化。解析范数取 Mathlib 的谱范数。

该模型以坐标实现 Eisenstein 多项式 $X^2-2$ 的二次代数。在 $F$ 上乘法为 $(a,b)(c,d)=(ac+2bd,ad+bc)$，代数范数为 $a^2-2b^2$。由 $v_2(2)=1$ 与平方的赋值为偶数，非零 $a,b$ 时 $a^2$ 与 $2b^2$ 的赋值不同。由此可读出 $\sqrt{\lVert a^2-2b^2\rVert_2}=\max(\lVert a\rVert_2,\lVert b\rVert_2/\sqrt{2})$。第 1 项直接从所选谱范数算得同一公式。`F` 使用普通的 `def`。在 `F` 上显式继承二次代数的域结构、ℚ₂ 代数结构和有限维实例。实例搜索通过项目的 `integersAlgebra F` 取得 ℤ₂ 标量作用；整数环的作用经自然嵌入与域上的作用定义相等。

`HasConductorFour` 比较乘法湮灭子 $\{x\mid \forall y\in\mathcal O,\ \psi(xy)=1\}$ 与 $4\mathcal O$。例如 $\psi(1)=1$，而 $1$ 是单位。第 8 项对每个给定的基域导子四特征成立。第 4 轮按原文选 $\psi_0(1)=i$，于是 $\psi(\varpi)=i$；此归一化保留模四相位，二元泛函的符号则由导子确定。[DyadicArithmetic](../../../Char2Theta/Section1/DyadicArithmetic.lean) · [DyadicCharacter](../../../Char2Theta/Section1/DyadicCharacter.lean) · [Heisenberg](../../../Char2Theta/Section3/Heisenberg.lean)

## v3 冻结的定义与九个定理头

`ell` 是第二坐标，`scaled_trace` 给出它在整个域上的迹公式。两个环同构在每个整数代表元上规定取值，第四轮可由规格取出确定的坐标映射。

```lean
import Char2Theta.Section3.GroupOrders
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Trace.Basic

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.RamifiedQuadratic

def F : Type := QuadraticAlgebra ℚ_[2] 2 0

section
-- The frozen-header inspector elaborates definitions while establishing its parser context.
set_option linter.defProp false

@[implicit_reducible, instance]
def noRoot : Fact (∀ r : ℚ_[2], r ^ 2 ≠ 2 + 0 * r) := by
  constructor
  intro r hr
  have h : r ^ 2 = (2 : ℚ_[2]) := by simpa using hr
  have hv := congrArg Padic.valuation h
  rw [Padic.valuation_pow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl,
    Padic.valuation_p] at hv
  omega

@[implicit_reducible, instance]
def fieldF : Field F := inferInstanceAs (Field (QuadraticAlgebra ℚ_[2] 2 0))
@[implicit_reducible, instance]
def algebraF : Algebra ℚ_[2] F := inferInstanceAs (Algebra ℚ_[2] (QuadraticAlgebra ℚ_[2] 2 0))
@[implicit_reducible, instance]
def finiteF : FiniteDimensional ℚ_[2] F :=
  inferInstanceAs (FiniteDimensional ℚ_[2] (QuadraticAlgebra ℚ_[2] 2 0))

@[implicit_reducible, instance]
def normedF : NormedField F := (spectralNorm.nontriviallyNormedField ℚ_[2] F).toNormedField
@[implicit_reducible, instance]
def normedAlg : NormedAlgebra ℚ_[2] F := spectralNorm.normedAlgebra ℚ_[2] F

end

def varpi : F := ⟨0, 1⟩
def ell : F →ₗ[ℚ_[2]] ℚ_[2] := QuadraticAlgebra.imₗ 2 0
def psi (ψ₀ : AddChar ℚ_[2] ℂˣ) : AddChar F ℂˣ := ψ₀.compAddMonoidHom ell.toAddMonoidHom

local notation "O" => Integers F
local notation "q₂" => Ideal.Quotient.mk (rationalIdeal O 2)
local notation "q₄" => Ideal.Quotient.mk (rationalIdeal O 4)

theorem integral_basis :
    (∀ x : F, x ∈ O ↔ ‖x.re‖ ≤ 1 ∧ ‖x.im‖ ≤ 1) ∧
    ∃ B : Module.Basis (Fin 2) ℤ_[2] O, (B 0 : F) = 1 ∧ (B 1 : F) = varpi := by done

theorem varpi_uniformizer :
    varpi ^ 2 = 2 ∧ ∃ π : Uniformizer O, (π.val : F) = varpi := by done

theorem local_parameters :
    Module.finrank ℚ_[2] F = 2 ∧ ramificationIndex O = 2 ∧ residueDegree F = 1 := by done

theorem scaled_trace (x : F) :
    Algebra.trace ℚ_[2] F (x / (2 * varpi)) = ell x := by done

theorem trace_dual_integers (x : F) :
    x ∈ O ↔ ∀ y : O, ‖Algebra.trace ℚ_[2] F (x * (y : F) / (2 * varpi))‖ ≤ 1 := by done

theorem mod_two_coordinates :
    ∃ E : R O ≃+* DualNumber F₂, ∀ (a b : ℤ_[2]) (z : O),
      (z : F) = (⟨a, b⟩ : F) → E (q₂ z) = ⟨PadicInt.toZMod a, PadicInt.toZMod b⟩ := by done

theorem mod_four_coordinates :
    Nat.card (A O) = 16 ∧ ∃ E : A O ≃+* QuadraticAlgebra (ZMod 4) 2 0,
      ∀ (a b : ℤ_[2]) (z : O), (z : F) = (⟨a, b⟩ : F) →
        E (q₄ z) = ⟨padicToModFour a, padicToModFour b⟩ := by done

theorem psi_conductor (χ : AddChar ℚ_[2] ℂˣ) :
    HasConductorFour (Integers ℚ_[2]).toSubring χ → HasConductorFour (Integers F).toSubring (psi χ) := by done

theorem binary_second_coordinate (χ : AddChar ℚ_[2] ℂˣ)
    (h : HasConductorFour (Integers F).toSubring (psi χ)) (a b : ℤ_[2]) (z : O) :
    (z : F) = (⟨a, b⟩ : F) → binaryCharacter F (psi χ) h (q₂ z) = PadicInt.toZMod b := by done

end Char2Theta.Dyadic.RamifiedQuadratic
```

## 证明与验收依据

| 目标 | 证明路径 |
|---|---|
| 1. 整数基 | 由 ϖ² = 2 得 ‖ϖ‖ = 1/√2。非零项 a 与 bϖ 的范数分别为 2 的整数与半整数次幂，超度量加法给出两者的最大值。单项为零时直接计算。应用闭单位球刻画与 ℚ₂ 范数的离散性，得到两个系数均属 ℤ₂。把逐坐标线性等价搬运为基。平方关系直接由坐标乘法证明，供前两项共用。 |
| 2. 素元 | 整数坐标中的映射 a+bϖ ↦ a mod 2 满射到 𝔽₂。核是 (ϖ)，因为 a=2c 时原元等于 ϖ(b+cϖ)。故 (ϖ) 极大，其非零生成元不可约。 |
| 3. 局部次数 | 用 QuadraticAlgebra.finrank_eq_two；由 2=ϖ² 的 DVR 加法赋值得 e=2，再用 degree_eq_ramificationIndex_mul_residueDegree 得 f=1。 |
| 4. 迹 | 在域基 (1,ϖ) 上，左乘 a+bϖ 的矩阵两行是 (a,2b)、(b,a)。迹为 2a，除以 2ϖ 后常数项为 b/2。 |
| 5. 逆不同 | 对 x=a+bϖ、y=c+dϖ，缩放迹为 ad+bc。分别取 y=1、ϖ 检出 b、a 的整性，反向由整系数封闭推出。换元即得普通迹的对偶格 (2ϖ)⁻¹O。 |
| 6. 模二 | 在整数基逐坐标约化，乘法中的 2bd 消失。约化满射，核由两坐标同时被 2 整除刻画。商环同构把 ϖ 送到 DualNumber.eps。 |
| 7. 模四 | 对 padicToModFour 使用同一代表元计算，核为 4O，乘法保留 2bd。底集与 (ZMod 4)² 等势，基数为 16。 |
| 8. 导子 | 对所有 y=c+dϖ 检验 ψ₀(ad+bc)。依次令 c 或 d 为零，另一坐标遍历 ℤ₂，用基域 conductor_mem_iff 分别得 a,b∈4ℤ₂。反向用 trivial_on_four。 |
| 9. 二元泛函 | characterModTwo_mk 在代表元处给出 ψ₀(2b)。在模二商上它在常数方向恒为 1；若在 ϖ 方向也为 1，则 ψ 在 2O 恒为 1，故 2 属于导子；模四环中 2 非零给出矛盾。由二元线性得第二坐标。原文的 i 归一化留给第四轮精确矩阵使用。 |

**初版头部预检。** 在项目根目录运行下列命令，最终退出码为 **0**，无错误或警告。Lean 为 `4.32.0`，Mathlib 为 `81a5d257c8e410db227a6665ed08f64fea08e997`。

```sh
cd /Users/zheli/科研/AI4MATH/Char2Theta
lake env lean -DwarningAsError=true /tmp/r3_header_check.lean
```

- **定义与命题。** Lean 检查了全部定义体和实例体。临时文件的 `check_header` 读取以 `:= by done` 结尾的声明，按 harness 冻结头部的方式将每个结论展开为 `Prop` 定义。上面的九个签名已与通过检查的文件逐项比对。另有可独立编译的证明验证了 ϖ² = 2、域次数为 2、代数范数的零点、ψ(a+bϖ) = ψ₀(b)，以及在 ψ₀(1) = i 时 ψ(ϖ) = i。
- **实例。** `#synth` 成功解析 `Field F`、`NormedField F`、`NormedAlgebra ℚ_[2] F`、`FiniteDimensional ℚ_[2] F`、`IsUltrametricDist F`、`ProperSpace F`、`CompleteSpace F`、`IsDiscreteValuationRing (Integers F)` 以及两个商环的 `CharP`（分别为 2 和 4）。打开 `Char2Theta.Dyadic.BorelTopology` 后，`Fin 1 → F` 的可测空间和 Borel 实例均可合成。
- **下游调用。** 取基域导子证明 `h₀`，并以局部参数 `transfer` 表示第 8 项的待证结论。`hc := transfer h₀` 能直接供给下列五个项目入口。长根的系数取整数环中的 1，应用 `tauL` 后得到原格空间上的复线性自映射。Fourier 定理的结论在同一空间中给出带 `latticeFourierScale F 1` 的有限和。第 4 轮的显式矩阵计算和第 5 轮的群阶求值留在各自任务中。

```lean
#check binaryCharacter F (psi ψ₀) hc
#check tauL F 1 (psi ψ₀) hc (integralCanonicalLongRoot F 1 (psi ψ₀) hc 0 1)
#check normalizedLatticeFourier_finite F 1 (psi ψ₀) hc
#check latticeWeilImage F 1 (psi ψ₀) hc
#check corollary_3_4_relative_orders F 1 (psi ψ₀) hc (by decide)
```

## v3 标量相容性

六个实例均用带 `@[implicit_reducible, instance]` 的定义注册，以便 `Inspect.lean` 在读取定理头部时依次精化它们。实例所在的局部节关闭 `linter.defProp`，允许命题值实例 `noRoot` 和 `finiteF` 采用同一声明形式。

在仅载入总入口的独立文件中，Lean 以 `-DwarningAsError=true` 检查了以下两式，退出码为 0。第一式检验记号 `•` 与代数结构给出的作用一致，第二式检验整数环嵌入在定义上保持该作用。两式也列入本轮源文契约。

```lean
import Char2Theta
open Char2Theta.Dyadic Char2Theta.Dyadic.RamifiedQuadratic

example (r : ℤ_[2]) (x : F) : r • x = algebraMap ℤ_[2] F r * x := Algebra.smul_def r x
example (r : ℤ_[2]) (x : Integers F) : ((r • x : Integers F) : F) = r • (x : F) := rfl
```

## Phase 2 接入与执行

1. 创建系数模块并从总入口导入，登记九个目标。按 `--freeze-headers` 工作流在新的外部目录冻结经核对的定义与头部。
2. 编写源文契约。从基特征导子调用第 8 项，向第 9 项与秩一算子传递所得证明。在 1、ϖ 两点检查二元值 0、1，检查模四的 ϖ²=2，向群阶公式传入正秩见证。
3. 按顺序完成九个证明，每项完成后运行 `bash scripts/check.sh --stage progress`。最终运行完整 harness，重放源文契约并完成公理审计与独立审查。v3 形式化阶段以九个待证目标冻结，首次进度检查的预期结果为 `0/9 IN_PROGRESS`。

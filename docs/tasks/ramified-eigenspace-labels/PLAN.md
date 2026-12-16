# §6.3 分歧情形的中心特征与格特征空间

任务 ID 为 `ramified-eigenspace-labels`，拟建模块为 `Char2Theta/Section3/RamifiedEigenspaceLabels.lean`，承接 `Restriction.lean`。八个目标共用既有实例。

## 原文与断点

第 21 页定理 6.5 取 $J=ϖ^mR$，$B=J^⊥=ϖ^hR⊆J$。中心初等阿贝尔子群由 $X(B^n),Z(B^n)$ 生成，阶为 $q^{2nm}$。奇数分歧指数时整个 $P_J$ 可以非交换。第 22 页在 $e>1$ 下以 $S^{2n}$ 标记这些中心特征。计划用坐标加法群 $B^{2n}$ 和它到原格算子群的忠实映射实现该子群。标量由原格标量作用决定。第 7 轮从这个作用计算运输，第 8 轮在同一子模上限制惯性群作用。[原文第 21–22 页](../../Char2Theta_monograph_68p.pdf#page=21) · [路线图](../monograph-roadmap/ROADMAP.md)

## 具体商环、坐标与算子

$R=𝒪/(2)$，$S=𝒪/𝔪^m$。由 `residueIdealLayer_uniformizer` 及均匀化元生成极大理想，$B$ 是 $ϖ^hR$。对整数坐标 $w=(u,v)$ 取 $z=ϖ^h w$ 模二，位移按 $Z_{z_1}X_{z_2}$ 排列。代入任意整数提升 $a$，特征值为 $(-1)^{λ(ϖ^h a^T w)}$，两项同序点积。选取提升只用于实现函数，公开公式对每个提升成立。定理 6.5 的现有接口给出无重数分块的数目和维数，块编号是抽象的有限序号。这里直接在实际格空间取共同特征空间。源码的二元泛函为 `binaryCharacter`，由导子四的给定特征确定。定理头允许退化的零秩和 $e=1$，与同余像识别时沿用 `theorem_3_5` 的正秩和可测条件。[算子](../../../Char2Theta/Section3/CongruenceImage.lean) · [既有分块](../../../Char2Theta/Section3/Restriction.lean)

`labelChar` 将已有的 `fourierPairingChar` 分别限制到 $B^n$ 的两个坐标，再逐点相乘。第三个定理对所有整数代表元给出同一符号。`Multiplicity.lean` 中的 `multiplicityIsotype` 用交织映射的像描述等型分量，§6.3 的 $V_ℓ$ 则由每个实际位移的特征方程确定。[有限 Fourier 特征](../../../Char2Theta/Section1/DyadicLatticeModel.lean) · [重数空间](../../../Char2Theta/Section3/Multiplicity.lean)

## 拟冻结的定义与八个定理头

```lean
import Char2Theta.Section3.Restriction
import Mathlib.Algebra.DirectSum.Module

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.RamifiedLabels
open scoped Classical BigOperators
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local notation "O" => Integers F
abbrev m := ramificationIndex (Integers F) / 2
abbrev h := ramificationIndex (Integers F) - m F
abbrev S := Integers F ⧸ (IsLocalRing.maximalIdeal (Integers F)) ^ m F
abbrev B := residueIdealLayer F (h F)
variable (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "β" => binaryCharacter F ψ hψ
local notation "red" => Ideal.Quotient.mk (rationalIdeal O 2)
local notation "proj" => Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ m F)

def displacement (w : W (R O) n) : (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  latticePauliZ F n ψ hψ w.1 * latticePauliX F n ψ hψ w.2

def layerCoordinates (z : W (B F) n) : W (R O) n :=
  (fun i ↦ (z.1 i).val, fun i ↦ (z.2 i).val)

def liftLabel (a : S F) : R O :=
  red ((Ideal.Quotient.mk_surjective (I := (IsLocalRing.maximalIdeal O) ^ m F) a).choose)

def labelChar (l : W (S F) n) : AddChar (W (B F) n) ℂ :=
  let restrictFirst : W (B F) n →+ (Fin n → R O) :=
    { toFun := fun z ↦ (layerCoordinates F n z).1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let restrictSecond : W (B F) n →+ (Fin n → R O) :=
    { toFun := fun z ↦ (layerCoordinates F n z).2, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  ((fourierPairingChar F ψ hψ n (liftLabel F ∘ l.1)).compAddMonoidHom restrictFirst) *
    ((fourierPairingChar F ψ hψ n (liftLabel F ∘ l.2)).compAddMonoidHom restrictSecond)

local notation "D" => displacement F n ψ hψ
local notation "ι" => layerCoordinates F n
def weightSpace (χ : AddChar (W (B F) n) ℂ) : Submodule ℂ (LocalLatticeSpace F n) :=
  ⨅ z : W (B F) n, Module.End.eigenspace (R := ℂ) (M := ↥(LocalLatticeSpace F n)) (D (ι z)).val (χ z)

def V (l : W (S F) n) : Submodule ℂ (LocalLatticeSpace F n) := weightSpace F n ψ hψ (labelChar F n ψ hψ l)

theorem mutual_annihilators (a : R O) :
    ((∀ b ∈ B F, β (a * b) = 0) ↔ a ∈ residueIdealLayer F (m F)) ∧
    ((∀ b ∈ residueIdealLayer F (m F), β (a * b) = 0) ↔ a ∈ B F) := by done

theorem layer_displacement :
    (∀ z t : W (B F) n, D (ι (z + t)) = D (ι z) * D (ι t)) ∧
    Function.Injective (fun w ↦ D (ι w)) ∧
    ∀ z : W (B F) n, D (ι z) ∈ pauliJ F n ψ hψ ∧
      ∀ g ∈ pauliJ F n ψ hψ, Commute (D (ι z)) g := by done

theorem labelChar_of_lift (a : W O n) (z : W (B F) n) :
    labelChar F n ψ hψ (proj ∘ a.1, proj ∘ a.2) z =
      sign (β (dotProduct (red ∘ a.1) (ι z).1 + dotProduct (red ∘ a.2) (ι z).2)) := by done

theorem label_count : Nat.card (W (S F) n) = residueCard F ^ (2 * n * m F) := by done

theorem labelChar_bijective : Function.Bijective (labelChar F n ψ hψ) := by done

theorem weight_finrank (l : W (S F) n) :
    Module.finrank ℂ (V F n ψ hψ l) = residueCard F ^ (n * (h F - m F)) := by done

theorem weight_ne_bot (l : W (S F) n) : V F n ψ hψ l ≠ ⊥ := by done

theorem weights_internal : DirectSum.IsInternal (V F n ψ hψ) := by done

end Char2Theta.Dyadic.RamifiedLabels
```

## 证明与验收依据

| 目标 | 证明依据 |
|---|---|
| 1. 互零化 | 将 `residueIdealLayer_annihilator` 分别用于 $h,m$，用自然数减法消去 $e-h$。 |
| 2. 中心子群 | $BJ=0$ 消去交换相位。用有限模型的 X、Z 公式及加法公式换序，用 `latticePauli_normalForm_injective` 得忠实性；用 `mem_pauliJ_iff` 处理任意群元。 |
| 3. 提升公式 | 用 `binaryCharacterValue_spec`、`sign_add` 和 `map_sum` 将已有 Fourier 特征的乘积化为点积的符号。两个提升的差逐坐标属于 $𝔪^m$，约化后在 $J$，目标 1 消去其与 $B$ 的配对。 |
| 4–5. 计数与完备标号 | 先证标签计数供第 5 项使用。用单坐标 $B$ 元素区分两个标签，利用目标 1 及 `residueIdealLayer_mk_mem`。用 `cardQuot_pow_of_prime` 计算 $S$，用 `residueIdealLayer_card` 计算 $B$。有限复特征对偶的阶等于群阶，从单射得到满射。 |
| 6. 具名子空间维数 | 经 `latticeEquivFinite`，调制条件把函数支集限制到 $a_1+J^n$；平移条件规定同一 $B^n$ 陪集上的全部值。乘以由 $a_2$ 给出的调制特征消除平移权，再按陪集取值，得到函数空间 $J^n/B^n→ℂ$。其维数为 $q^{n(h-m)}$，其中 $h-m=e \bmod 2$，偶数时为 1，奇数时为 $q^n$。 |
| 7–8. 出现和内直和 | 正维数给出每个标签出现。固定支集陪集，在其中每个 $B^n$ 平移轨道用有限阿贝尔 Fourier 基分解，跨支集取直和；或用有限群特征投影正交及维数总和 $q^{en}$。与目标 5 合用得到出现特征的唯一标号。 |

## 头部预检与实例相容性

```sh
cd /Users/zheli/科研/AI4MATH/Char2Theta
lake env lean -DwarningAsError=true /tmp/r6_header_check.lean
```

临时宏仅将八个 `by done` 声明转换为命题定义，四个缩写、六个定义均按原体精化。计划代码块与去除预检专用代码后的临时骨架逐字一致。独立的格向量用例通过了成员资格等价式：对所有 $z$，$Z_{z_1}X_{z_2}v=χ_ℓ(z)v$。新增全局及 scoped 实例均为零。八个命题与定义已通过指定命令，退出码 0，无诊断；当前模块的实例扩展 `newEntries` 为空。证明阶段逐项目标使用默认 200,000 心跳，证明用量在该阶段逐项记录。

## Phase 2 接入与执行

从总入口导入，登记八个目标。源文契约用整数均匀化元代入第 3 项，分别取纯 Z、纯 X 和混合坐标，核对实际格向量的特征方程、两种奇偶维数及内直和。新建外部 `--freeze-headers` 快照后逐目标运行 progress，最后运行完整 harness 和独立审查。

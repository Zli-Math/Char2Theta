# §6.3 分歧惯性群与标签运输

任务 `ramified-inertia-transport`，v3 模块为 `Char2Theta/Section3/RamifiedInertiaTransport.lean`，承接[第六轮](../ramified-eigenspace-labels/PLAN.md)。八个定义与九个定理头共用既有实例。

## 原文与断点

[第 22 页 §6.3，式 (6.7)](../../Char2Theta_monograph_68p.pdf#page=22) 取 $e>1$，$m=⌊e/2⌋$，$h=e-m$，$S=𝒪/ϖ^m𝒪$，$B=ϖ^hR$，$δ=ϖ^{2h}/2$。沿用 `RamifiedLabels` 的 `m`、`h`、`S`、`B`、`displacement`、`layerCoordinates`、`labelChar` 和 `V`。[路线图](../monograph-roadmap/ROADMAP.md) 的下一项在同一个 $V_ℓ$ 上限制惯性群作用，再沿有限指数子群诱导。

## 具体商环、坐标与算子

令 $g=p(\tilde g)=\begin{pmatrix}A&U\\C&D\end{pmatrix}$。按先 $u$ 后 $v$ 的顺序取 $D(z)=Z_uX_v$，$Q_0(z)=u^Tv$。整数坐标在取位移时模二约化。共轭标量为 $ψ(Q_0(z)-Q_0(gz))$。当 $z=ϖ^h w$ 时，取 $d(g)=(\operatorname{diag}(A^TC),\operatorname{diag}(U^TD))^T$，标量化为 $(-1)^{λ(T(δd(g))^Tw)}$。

$τ_L(\tilde g)V_ℓ=V_{ℓ'}$ 当且仅当 $ϖ^h(g^Tℓ'-ℓ)=T(δd(g))$ 在 $R^{2n}$ 成立。用任意整数提升 $a,b$ 表示源、目标标签，转置作用在 $b$ 上。取 $b=a$ 得 (6.7) 的成员判据。$δ$ 由整数等式 $2δ=(ϖ^h)^2$ 指定，`layer_square` 给出存在性。头部沿用第六轮的秩和分歧指数范围，契约按原页取 $e>1$。

## v3 冻结的定义与九个定理头

```lean
import Char2Theta.Section3.RamifiedEigenspaceLabels

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.RamifiedLabels
open scoped BigOperators
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local notation "O" => Integers F
variable (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
local notation "G" => metaplecticK F n ψ hψ
local notation "τ" => tauL F n ψ hψ
local notation "p" => metaplecticIntegralProjection F n ψ hψ
local notation "red" => Ideal.Quotient.mk (rationalIdeal O 2)
local notation "proj" => Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ m F)
local notation "E" => V F n ψ hψ

def Q₀ (w : W O n) : O := dotProduct w.1 w.2

def integralD (w : W O n) :=
  displacement F n ψ hψ (red ∘ w.1, red ∘ w.2)

def diagonals (k : K O n) : W O n :=
  let c := fun j ↦ ∑ i : Fin n, k.val (Sum.inl i) j * k.val (Sum.inr i) j
  (c ∘ Sum.inl, c ∘ Sum.inr)

def linearPhase (δ : O) (k : K O n) : W (R O) n :=
  let t := fun x : O ↦ residueSquareAdjoint F ψ hψ (red (δ * x))
  (t ∘ (diagonals F n k).1, t ∘ (diagonals F n k).2)

def transposeOn (k : K O n) : Module.End O (W O n) :=
  Matrix.toLin (symplecticBasis O n) (symplecticBasis O n) k.val.transpose

def scaled (π : Uniformizer O) (a : W O n) : W (R O) n :=
  red (π.val ^ h F) • (red ∘ a.1, red ∘ a.2)

def transportLabel (g : G) (l : W (S F) n) : W (S F) n :=
  Function.invFun E ((E l).map (τ g))

private noncomputable def subspaceStabilizer {H M : Type*} [Group H] [AddCommMonoid M]
    [Module ℂ M] (ρ : Representation ℂ H M) (U : Submodule ℂ M) : Subgroup H where
  carrier := {g | U.map (ρ g) = U}
  one_mem' := by
    change U.map (ρ 1) = U
    rw [map_one ρ, Module.End.one_eq_id, Submodule.map_id]
  mul_mem' := by
    intro a b ha hb
    change U.map (ρ b) = U at hb
    change U.map (ρ (a * b)) = U
    rw [map_mul ρ a b, Module.End.mul_eq_comp, Submodule.map_comp, hb]
    exact ha
  inv_mem' := by
    intro a ha
    change U.map (ρ a) = U at ha
    change U.map (ρ a⁻¹) = U
    calc
      _ = (U.map (ρ a)).map (ρ a⁻¹) := congrArg (Submodule.map (ρ a⁻¹)) ha.symm
      _ = U := by
        rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul ρ a⁻¹ a,
          inv_mul_cancel, map_one ρ, Module.End.one_eq_id, Submodule.map_id]

def inertiaSubgroup (l : W (S F) n) : Subgroup G :=
  subspaceStabilizer (H := ↥G) (M := ↥(LocalLatticeSpace F n)) τ (E l)

theorem layer_square (π : Uniformizer O) :
    (∀ x y : B F, x.val * y.val = 0) ∧ ∃ δ : O, 2 * δ = (π.val ^ h F) ^ 2 := by done

omit [FiniteDimensional ℚ_[2] F] [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
theorem mixed_vanish (k : K O n) (w : W O n) :
    let d := diagonals F n k
    red (Q₀ F n (symplecticAction O n k w) - Q₀ F n w) =
      red (dotProduct d.1 (fun i ↦ w.1 i ^ 2) + dotProduct d.2 (fun i ↦ w.2 i ^ 2)) := by done

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
theorem phase_sign (π : Uniformizer O) (δ : O) (_hd : 2 * δ = (π.val ^ h F) ^ 2)
    (k : K O n) (w : W O n) :
    let z := π.val ^ h F • w
    let t := linearPhase F n ψ hψ δ k
    (ψ ((Q₀ F n z - Q₀ F n (symplecticAction O n k z) : O) : F) : ℂ) =
      sign (binaryCharacter F ψ hψ
        (dotProduct t.1 (red ∘ w.1) + dotProduct t.2 (red ∘ w.2))) := by done

theorem displacement_conjugate (g : G) (z : W O n) :
    let y := symplecticAction O n (p g) z
    (τ).asGroupHom g * integralD F n ψ hψ z * ((τ).asGroupHom g)⁻¹ =
      latticeScalar F n (ψ ((Q₀ F n z - Q₀ F n y : O) : F)) * integralD F n ψ hψ y := by done

theorem transport_iff (π : Uniformizer O) (δ : O) (_hd : 2 * δ = (π.val ^ h F) ^ 2)
    (g : G) (a b : W O n) :
    (E (proj ∘ a.1, proj ∘ a.2)).map (τ g) = E (proj ∘ b.1, proj ∘ b.2) ↔
      scaled F n π (transposeOn F n (p g) b - a) = linearPhase F n ψ hψ δ (p g) := by done

theorem transport_spec (g : G) (l : W (S F) n) :
    (E l).map (τ g) = E (transportLabel F n ψ hψ g l) := by done

theorem mem_inertia_iff (π : Uniformizer O) (δ : O) (_hd : 2 * δ = (π.val ^ h F) ^ 2)
    (g : G) (a : W O n) :
    g ∈ inertiaSubgroup F n ψ hψ (proj ∘ a.1, proj ∘ a.2) ↔
      scaled F n π (transposeOn F n (p g) a - a) = linearPhase F n ψ hψ δ (p g) := by done

theorem transport_transitive (l l' : W (S F) n) :
    ∃ g : G, transportLabel F n ψ hψ g l = l' := by done

theorem inertia_index (l : W (S F) n) :
    (inertiaSubgroup F n ψ hψ l).index = residueCard F ^ (2 * n * m F) := by done

end Char2Theta.Dyadic.RamifiedLabels
```

## 证明与验收依据

| 目标 | 证明依据 |
|---|---|
| 1–3. 消去混合项并线性化 | $2h≥e$ 给出 $B^2=0$ 及 $δ$ 存在性。由辛配对不变性，$Q_0(gw)-Q_0(w)$ 模二的极化为零，逐基向量取两块对角。乘 $2δ$ 后混合项模四消失。模二时负号消去，逐项用 `residueSquareAdjoint_spec`。 |
| 4. 位移共轭 | 由 Heisenberg 余循环得 $Z_uX_v=ρ_ψ(z,Q_0(z))$。用 `tauL_heisenberg_conjugate` 运输标签，分离中心坐标 $Q_0(z)-Q_0(gz)$，再用 `heisenbergLattice_unit_factor` 识别标量。 |
| 5. 两标签判据 | 用 `layerCoordinates` 参数化 $ϖ^hw$，以 `labelChar_of_lift` 计算源、目标的特征值。利用 `weight_ne_bot` 及 `binaryCharacter_annihilator` 逐坐标比较。逆向先证子模包含，再用可逆性和 `weight_finrank` 得到相等。 |
| 6–7. 运输与惯性群 | `residueSquareAdjoint_range` 给出 $J=ϖ^mR$。对 $x∈J$，由 $2δ=ϖ^{2h}$ 及 $m+h=e$ 得 $δx^2=0$ 于 $R$。故 $T(δd(g))$ 逐坐标零化 $J$，由 `mutual_annihilators` 落在 $B$。提出 $ϖ^h$ 后用逆转置解出目标提升。由 `weight_ne_bot` 和 `labelChar_bijective` 得标签唯一，故 `Function.invFun` 取到该标签。第 5 项取 $b=a$ 即得稳定子判据。 |
| 8–9. 传递性与指数 | 用 `tauL_isIrreducible` 使非零轨道和为全空间，`weights_internal` 排除遗漏的标签。两群元给出同一像当且仅当相差右乘一个惯性群元。将左陪集与标签双射，再用 `Subgroup.index_eq_card` 和 `label_count`，无需假设整个群有限。 |

## 头部预检与实例相容性

v3 显式使用 `[MeasurableSpace (Fin n → F)]` 和 `[BorelSpace (Fin n → F)]`，与 `Heisenberg.lean` 的协变定理一致。模块只打开 `BigOperators`，不新增实例。`layer_square` 不含 `n`，无需 `omit`。`mixed_vanish` 局部省略有限维和两个可测空间参数，`phase_sign` 只省略两个可测空间参数。第 4 至 9 条均保留这三个实例参数。前三条按理想层、混合项、平方伴随的顺序证明，第四条首次引入群元。临时检查已验证显式实例下的共轭证明及九个原文用例的类型。冻结时九条证明均从 `by done` 开始。

## Phase 2 接入与执行

从总入口导入，登记九个目标。原文契约核对 ZX 顺序、相位符号、两块对角的顺序、目标标签上的转置及稳定子指数。另建外部 `--freeze-headers` 快照后逐条运行 progress，最后运行完整 harness 和独立审查。

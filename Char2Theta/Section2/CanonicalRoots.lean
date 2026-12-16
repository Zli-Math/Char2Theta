import Char2Theta.Section1.DyadicTopology

/-!
# 规范根提升的算子公式（§2.1，式 (2.2)）

本文件在第一章的实际 metaplectic 导出群中构造三类正根的加法群同态提升。
根子群的可二除性和投影核的中心二阶性质保证提升唯一，因而固定中心符号。
换元根的 Haar 因子严格等于一；三个算子与原 `omegaPsi`、完整 L² 作用及格模型相容。
负二次根通过带负参数的 Fourier 共轭给出；标准 Weyl 根词保留原 Gaussian
积分决定的 Weil 标量。后续部分构造有限参数表示、负根积分接口与式 (2.4) 的
环面根词作用；这些结果不代替积分根生成性、格表示不可约性或深同余分裂。
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Char2Theta.Dyadic
noncomputable section
open scoped Classical

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

/-- The linear equivalence underlying the coordinate shear of (2.2). -/
def rootShearLinear (i j : Fin n) (hij : i ≠ j) (t : F) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  { (rootShear F n i j hij t).toEquiv with
    map_add' := by
      intro x y
      funext k
      by_cases hk : k = j <;> simp [rootShear, hk] <;> ring
    map_smul' := by
      intro a x
      funext k
      by_cases hk : k = j <;> simp [rootShear, hk] <;> ring }

/-- A coordinate dilation, used to express each shear as a commutator. -/
def rootCoordinateDilation (i : Fin n) (a : Fˣ) : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  LinearEquiv.piCongrRight fun k ↦ LinearEquiv.smulOfUnit (if k = i then a else 1)

@[simp] theorem rootShearLinear_zero (i j : Fin n) (hij : i ≠ j) :
    rootShearLinear F n i j hij 0 = LinearEquiv.refl F _ := by
  ext x k
  by_cases hk : k = j <;> simp [rootShearLinear, rootShear, hk]

theorem rootShearLinear_add (i j : Fin n) (hij : i ≠ j) (s t : F) :
    rootShearLinear F n i j hij (s + t) =
      (rootShearLinear F n i j hij s).trans (rootShearLinear F n i j hij t) := by
  ext x k
  by_cases hk : k = j <;> simp [rootShearLinear, rootShear, hk, hij, add_mul]
  ring

theorem rootShearLinear_conjugate (i j : Fin n) (hij : i ≠ j) (a : Fˣ) (t : F) :
    (rootCoordinateDilation F n i a).trans
        ((rootShearLinear F n i j hij t).trans (rootCoordinateDilation F n i a).symm) =
      rootShearLinear F n i j hij ((a : F) * t) := by
  ext x k
  by_cases hk : k = j
  · subst k
    simp [rootShearLinear, rootShear, rootCoordinateDilation, hij.symm,
      LinearEquiv.smulOfUnit, Units.smul_def, smul_eq_mul]
    ring
  · by_cases hki : k = i
    · subst k
      simp [rootShearLinear, rootShear, rootCoordinateDilation, hij]
    · simp [rootShearLinear, rootShear, rootCoordinateDilation, hk, hki]

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- The positive Haar factor of a shear is exactly one, including nonintegral parameters. -/
theorem rootShearLinear_scale (i j : Fin n) (hij : i ≠ j) (t : F) :
    linearChangeScale F n (rootShearLinear F n i j hij t) = 1 := by
  let a : Fˣ := Units.mk0 2 (by norm_num)
  have hc := congrArg (linearChangeScale F n)
    (rootShearLinear_conjugate F n i j hij a t)
  simp only [linearChangeScale_trans, linearChangeScale_symm] at hc
  have hd := (linearChangeScale_pos F n (rootCoordinateDilation F n i a)).ne'
  have he : linearChangeScale F n (rootShearLinear F n i j hij (2 * t)) =
      linearChangeScale F n (rootShearLinear F n i j hij t) := by
    change linearChangeScale F n (rootShearLinear F n i j hij ((a : F) * t)) = _
    rw [← hc]
    field_simp
  have hs := congrArg (linearChangeScale F n) (rootShearLinear_add F n i j hij t t)
  rw [linearChangeScale_trans, show t + t = 2 * t by ring, he] at hs
  have hp := linearChangeScale_pos F n (rootShearLinear F n i j hij t)
  nlinarith

variable (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The square of every element of the actual projection kernel is one. -/
theorem metaplecticKernel_sq (a : Mp F n ψ hψ)
    (ha : metaplecticProjection F n ψ hψ a = 1) : a ^ 2 = 1 := by
  obtain ⟨c, hc⟩ := derivedIntertwinerKernel_scalar F n ψ hψ a ha
  have hs := localIntertwinerDerived_scalar_sq F n ψ hψ c (hc ▸ a.property)
  apply Subtype.ext
  change a.val ^ 2 = 1
  rw [hc, ← map_pow, hs, map_one]

/-- An additive root subgroup has at most one homomorphic lift to the actual double cover. -/
theorem metaplectic_additive_lift_unique (f g : Multiplicative F →* Mp F n ψ hψ)
    (hp : (metaplecticProjection F n ψ hψ).comp f =
      (metaplecticProjection F n ψ hψ).comp g) : f = g := by
  have aux {G H : Type _} [Group G] [Group H] (p : G →* H)
      (hcentral : ∀ a, p a = 1 → ∀ b, Commute a b)
      (hsq : ∀ a, p a = 1 → a ^ 2 = 1)
      (f g : Multiplicative F →* G) (hp : p.comp f = p.comp g) : f = g := by
    apply MonoidHom.ext
    intro t
    let u : Multiplicative F := Multiplicative.ofAdd (t.toAdd / 2)
    have hu : u ^ 2 = t := by
      rw [pow_two]
      apply Multiplicative.toAdd.injective
      change t.toAdd / 2 + t.toAdd / 2 = t.toAdd
      ring
    let a := f u * (g u)⁻¹
    have ha : p a = 1 := by
      have he := DFunLike.congr_fun hp u
      change p (f u) = p (g u) at he
      simp only [a, map_mul, map_inv, he, mul_inv_cancel]
    have hc := hcentral a ha (g u)
    have hs := hsq a ha
    have he : a * g u = f u := by simp only [a, inv_mul_cancel_right]
    rw [← hu, map_pow, map_pow, ← he, hc.mul_pow, hs, one_mul]
  exact aux (metaplecticProjection F n ψ hψ)
    (derivedIntertwinerKernel_central F n ψ hψ) (metaplecticKernel_sq F n ψ hψ) f g hp

/-- Normalized linear pullback at the identity is the identity intertwiner. -/
@[simp] theorem localIntertwinerLinearChange_refl :
    localIntertwinerLinearChange F n ψ hψ (LinearEquiv.refl F _) = 1 := by
  apply localIntertwinerOperator_injective F ψ hψ n
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact linearChangeL2_refl F n

/-- Coordinate shears belong to the original derived group, by a dilation commutator. -/
theorem localIntertwinerRootShear_mem_derived (i j : Fin n) (hij : i ≠ j) (t : F) :
    localIntertwinerLinearChange F n ψ hψ (rootShearLinear F n i j hij t) ∈
      localIntertwinerDerived F n ψ hψ := by
  letI : Bracket (LocalIntertwiner F n ψ hψ) (LocalIntertwiner F n ψ hψ) :=
    commutatorElement
  let d := rootCoordinateDilation F n i (Units.mk0 (2 : F) (by norm_num))
  let A := localIntertwinerLinearChange F n ψ hψ
  have hi : A d.symm = (A d)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← localIntertwinerLinearChange_trans]
    simp
  have hc : A d * A (rootShearLinear F n i j hij t) * (A d)⁻¹ =
      A (rootShearLinear F n i j hij (2 * t)) := by
    rw [← hi, ← localIntertwinerLinearChange_trans, ← localIntertwinerLinearChange_trans]
    congr 1
    exact rootShearLinear_conjugate F n i j hij _ t
  have hh : ⁅A d, A (rootShearLinear F n i j hij t)⁆ =
      A (rootShearLinear F n i j hij t) := by
    change A d * A (rootShearLinear F n i j hij t) * (A d)⁻¹ *
      (A (rootShearLinear F n i j hij t))⁻¹ = _
    rw [hc, show 2 * t = t + t by ring, rootShearLinear_add]
    dsimp only [A]
    rw [localIntertwinerLinearChange_trans]
    simp
  change A (rootShearLinear F n i j hij t) ∈ _
  rw [← hh]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The canonical lift of `εᵢ−εⱼ`, with the parameter convention of (2.2). -/
def canonicalDifferenceRoot (i j : Fin n) (hij : i ≠ j) :
    Multiplicative F →* Mp F n ψ hψ where
  toFun t := ⟨localIntertwinerLinearChange F n ψ hψ
      (rootShearLinear F n i j hij t.toAdd),
    localIntertwinerRootShear_mem_derived F n ψ hψ i j hij t.toAdd⟩
  map_one' := by
    apply Subtype.ext
    change localIntertwinerLinearChange F n ψ hψ (rootShearLinear F n i j hij 0) = 1
    rw [rootShearLinear_zero, localIntertwinerLinearChange_refl]
  map_mul' s t := by
    apply Subtype.ext
    change localIntertwinerLinearChange F n ψ hψ
      (rootShearLinear F n i j hij (s.toAdd + t.toAdd)) = _
    rw [rootShearLinear_add, localIntertwinerLinearChange_trans]
    rfl

/-- Additive scalar multiples of a fixed quadratic form lifted to the actual derived group. -/
def canonicalQuadraticRoot (Q : QuadraticForm F (Fin n → F)) :
    Multiplicative F →* Mp F n ψ hψ :=
  (derivedIntertwinerUpper F n ψ hψ).comp
    { toFun := fun t ↦ Multiplicative.ofAdd (t.toAdd • Q)
      map_one' := by change (0 : F) • Q = 0; simp
      map_mul' := fun s t ↦ by
        change (s.toAdd + t.toAdd) • Q = s.toAdd • Q + t.toAdd • Q
        rw [add_smul] }

/-- The canonical long root `2εᵢ`. -/
abbrev canonicalLongRoot (i : Fin n) : Multiplicative F →* Mp F n ψ hψ :=
  canonicalQuadraticRoot F n ψ hψ (QuadraticMap.proj i i)

/-- The canonical short root `εᵢ+εⱼ` (`i≠j`), including the essential factor two. -/
abbrev canonicalShortRoot (i j : Fin n) (_hij : i ≠ j) :
    Multiplicative F →* Mp F n ψ hψ :=
  canonicalQuadraticRoot F n ψ hψ ((2 : F) • QuadraticMap.proj i j)

/-- Identification of the difference-root projection in the fixed symplectic coordinates. -/
theorem canonicalDifferenceRoot_projection (i j : Fin n) (hij : i ≠ j) (t : F) :
    metaplecticProjection F n ψ hψ
        (canonicalDifferenceRoot F n ψ hψ i j hij (Multiplicative.ofAdd t)) =
      symplecticLinearChange F n (rootShearLinear F n i j hij t) := by
  rfl

/-- Identification of the long-root projection. -/
theorem canonicalLongRoot_projection (i : Fin n) (t : F) :
    metaplecticProjection F n ψ hψ
        (canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd t)) =
      symplecticQuadraticShear F n (t • QuadraticMap.proj i i) := by
  rfl

/-- Identification of the short-root projection with its polarized factor two. -/
theorem canonicalShortRoot_projection (i j : Fin n) (hij : i ≠ j) (t : F) :
    metaplecticProjection F n ψ hψ
        (canonicalShortRoot F n ψ hψ i j hij (Multiplicative.ofAdd t)) =
      symplecticQuadraticShear F n ((2 * t) • QuadraticMap.proj i j) := by
  have he : t • ((2 : F) • QuadraticMap.proj i j) =
      (2 * t) • (QuadraticMap.proj i j : QuadraticForm F (Fin n → F)) := by
    rw [smul_smul, mul_comm t]
  calc
    _ = symplecticQuadraticShear F n (t • ((2 : F) • QuadraticMap.proj i j)) := rfl
    _ = _ := congrArg (symplecticQuadraticShear F n) he

/-- First formula of (2.2): no Jacobian or central sign remains. -/
theorem omegaPsi_canonicalDifferenceRoot (i j : Fin n) (hij : i ≠ j) (t : F)
    (f : SchwartzBruhat (Fin n → F)) (y : Fin n → F) :
    (omegaPsi F n ψ hψ
      (canonicalDifferenceRoot F n ψ hψ i j hij (Multiplicative.ofAdd t)) f).val y =
      f.val (rootShear F n i j hij t y) := by
  change (localIntertwinerSchwartz F n ψ hψ
    (localIntertwinerLinearChange F n ψ hψ (rootShearLinear F n i j hij t)) f).val y = _
  rw [localIntertwinerSchwartz_linearChange, linearChange_apply, rootShearLinear_scale]
  simp only [Complex.ofReal_one, one_mul]
  rfl

/-- Second formula of (2.2). -/
theorem omegaPsi_canonicalShortRoot (i j : Fin n) (hij : i ≠ j) (t : F)
    (f : SchwartzBruhat (Fin n → F)) (y : Fin n → F) :
    (omegaPsi F n ψ hψ
      (canonicalShortRoot F n ψ hψ i j hij (Multiplicative.ofAdd t)) f).val y =
      (ψ (2 * t * y i * y j) : ℂ) * f.val y := by
  calc
    _ = (localIntertwinerSchwartz F n ψ hψ
        (localIntertwinerUpper F n ψ hψ (t • ((2 : F) • QuadraticMap.proj i j))) f).val y := rfl
    _ = (quadraticPhase F n ψ hψ (t • ((2 : F) • QuadraticMap.proj i j)) f).val y :=
      congrArg (fun g : SchwartzBruhat (Fin n → F) ↦ g.val y)
        (localIntertwinerSchwartz_upper F n ψ hψ _ f)
    _ = _ := by
      change (ψ (t * (2 * (y i * y j))) : ℂ) * f.val y = _
      congr 3
      ring

/-- Third formula of (2.2). -/
theorem omegaPsi_canonicalLongRoot (i : Fin n) (t : F)
    (f : SchwartzBruhat (Fin n → F)) (y : Fin n → F) :
    (omegaPsi F n ψ hψ
      (canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd t)) f).val y =
      (ψ (t * y i ^ 2) : ℂ) * f.val y := by
  calc
    _ = (localIntertwinerSchwartz F n ψ hψ
        (localIntertwinerUpper F n ψ hψ (t • QuadraticMap.proj i i)) f).val y := rfl
    _ = (quadraticPhase F n ψ hψ (t • QuadraticMap.proj i i) f).val y :=
      congrArg (fun g : SchwartzBruhat (Fin n → F) ↦ g.val y)
        (localIntertwinerSchwartz_upper F n ψ hψ _ f)
    _ = _ := by
      change (ψ (t * (y i * y i)) : ℂ) * f.val y = _
      rw [pow_two]

/-- The same difference-root lift acts by the existing unitary operator on all of L². -/
theorem canonicalDifferenceRoot_operator (i j : Fin n) (hij : i ≠ j) (t : F) :
    derivedIntertwinerOperator F n ψ hψ
        (canonicalDifferenceRoot F n ψ hψ i j hij (Multiplicative.ofAdd t)) =
      linearChangeL2Unitary F n (rootShearLinear F n i j hij t) := by
  rfl

/-- The quadratic root family uses the existing full L² phase operator. -/
theorem canonicalQuadraticRoot_operator (Q : QuadraticForm F (Fin n → F)) (t : F) :
    derivedIntertwinerOperator F n ψ hψ
        (canonicalQuadraticRoot F n ψ hψ Q (Multiplicative.ofAdd t)) =
      quadraticPhaseL2Unitary F n ψ hψ (t • Q) := by
  rfl

/-- Integral difference roots restrict to the original lattice operator. -/
theorem omegaPsi_canonicalDifferenceRoot_lattice (i j : Fin n) (hij : i ≠ j)
    (t : Integers F) (f : LocalLatticeSpace F n) :
    omegaPsi F n ψ hψ
        (canonicalDifferenceRoot F n ψ hψ i j hij (Multiplicative.ofAdd (t : F))) f.val =
      (latticeShear F n i j hij t f).val := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro y
  exact omegaPsi_canonicalDifferenceRoot F n ψ hψ i j hij t f.val y

/-- Integral short roots restrict to the original lattice operator. -/
theorem omegaPsi_canonicalShortRoot_lattice (i j : Fin n) (hij : i ≠ j)
    (t : Integers F) (f : LocalLatticeSpace F n) :
    omegaPsi F n ψ hψ
        (canonicalShortRoot F n ψ hψ i j hij (Multiplicative.ofAdd (t : F))) f.val =
      (latticeShortRoot F n ψ hψ i j t f).val := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro y
  exact omegaPsi_canonicalShortRoot F n ψ hψ i j hij t f.val y

/-- Integral long roots restrict to the original lattice operator. -/
theorem omegaPsi_canonicalLongRoot_lattice (i : Fin n) (t : Integers F)
    (f : LocalLatticeSpace F n) :
    omegaPsi F n ψ hψ
        (canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd (t : F))) f.val =
      (latticeLongRoot F n ψ hψ i t f).val := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro y
  exact omegaPsi_canonicalLongRoot F n ψ hψ i t f.val y

/-- Lower quadratic roots, with the negative phase required by our positive Fourier convention. -/
def canonicalNegativeQuadraticRoot (Q : QuadraticForm F (Fin n → F)) :
    Multiplicative F →* Mp F n ψ hψ where
  toFun t := ⟨localIntertwinerLower F n ψ hψ (-(t.toAdd • Q)),
    localIntertwinerLower_mem_derived F n ψ hψ _⟩
  map_one' := by
    apply Subtype.ext
    simp [localIntertwinerLower, localIntertwinerUpper_zero]
  map_mul' s t := by
    apply Subtype.ext
    change localIntertwinerLower F n ψ hψ (-((s.toAdd + t.toAdd) • Q)) = _
    rw [add_smul, neg_add, localIntertwinerLower_add]
    rfl

/-- The ambient Fourier lift gives the exact conjugation, including its parameter sign. -/
theorem canonicalNegativeQuadraticRoot_conjugate
    (Q : QuadraticForm F (Fin n → F)) (t : F) :
    (canonicalNegativeQuadraticRoot F n ψ hψ Q (Multiplicative.ofAdd t)).val =
      (localIntertwinerFourier F n ψ hψ)⁻¹ *
        (canonicalQuadraticRoot F n ψ hψ Q (Multiplicative.ofAdd (-t))).val *
        localIntertwinerFourier F n ψ hψ := by
  change localIntertwinerLower F n ψ hψ (-(t • Q)) =
    (localIntertwinerFourier F n ψ hψ)⁻¹ * localIntertwinerUpper F n ψ hψ ((-t) • Q) * _
  unfold localIntertwinerLower
  congr 2
  exact congrArg (localIntertwinerUpper F n ψ hψ) (neg_smul t Q).symm

/-- On Schwartz–Bruhat functions the negative root is `𝓕⁻¹ M₋ₜQ 𝓕`. -/
theorem omegaPsi_canonicalNegativeQuadraticRoot
    (Q : QuadraticForm F (Fin n → F)) (t : F) (f : SchwartzBruhat (Fin n → F)) :
    omegaPsi F n ψ hψ
        (canonicalNegativeQuadraticRoot F n ψ hψ Q (Multiplicative.ofAdd t)) f =
      (localFourierEquiv F n ψ hψ).symm
        (quadraticPhase F n ψ hψ (-(t • Q)) (localFourierEquiv F n ψ hψ f)) := by
  change localIntertwinerSchwartz F n ψ hψ
    ((localIntertwinerFourier F n ψ hψ)⁻¹ *
      localIntertwinerUpper F n ψ hψ (-(t • Q)) * localIntertwinerFourier F n ψ hψ) f = _
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    localIntertwinerSchwartz_fourier, localIntertwinerSchwartz_upper]
  apply (localFourierEquiv F n ψ hψ).injective
  rw [LinearEquiv.apply_symm_apply, ← localIntertwinerSchwartz_fourier,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- The standard Weyl word retains the Gaussian Weil scalar in the existing representation. -/
theorem omegaPsi_canonicalWeyl (f : SchwartzBruhat (Fin n → F)) :
    omegaPsi F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ) f =
      localWeilIndex F n ψ hψ (standardQuadraticDatum F n) •
        localFourierEquiv F n ψ hψ f := by
  apply schwartzToL2_injective (latticeFourierHaar F n)
  change schwartzToL2 (latticeFourierHaar F n)
    (localIntertwinerSchwartzMap F n ψ hψ _ f) = _
  rw [localIntertwinerSchwartzMap_toL2]
  exact derivedIntertwinerWeyl_apply_test F n ψ hψ f

/-! ## 固定基下的根矩阵与实际积分格表示 -/

/-- Coordinate shears written using the standard basis vector. -/
theorem rootShearLinear_apply_single (i j : Fin n) (hij : i ≠ j) (t : F) (x : Fin n → F) :
    rootShearLinear F n i j hij t x = x + Pi.single j (t * x i) := by
  funext k
  by_cases hk : k = j <;> simp [rootShearLinear, rootShear, hk]

/-- Transposition exchanges the two indices of a coordinate shear. -/
theorem rootShearLinear_transpose (i j : Fin n) (hij : i ≠ j) (t : F) :
    linearTranspose F n (rootShearLinear F n i j hij t) =
      rootShearLinear F n j i hij.symm t := by
  apply LinearEquiv.ext
  intro x
  apply dotProduct_eq
  intro y
  rw [dot_linearTranspose_left, rootShearLinear_apply_single, rootShearLinear_apply_single,
    dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct]
  ring

/-- The inverse parameter of a coordinate shear is its negative. -/
theorem rootShearLinear_symm (i j : Fin n) (hij : i ≠ j) (t : F) :
    (rootShearLinear F n i j hij t).symm = rootShearLinear F n i j hij (-t) := by
  ext x k
  rfl

/-- The fixed-basis difference-root matrix; this also identifies the negative difference roots. -/
theorem canonicalDifferenceRoot_matrix (i j : Fin n) (hij : i ≠ j) (t : F) :
    (metaplecticProjection F n ψ hψ
      (canonicalDifferenceRoot F n ψ hψ i j hij (Multiplicative.ofAdd t))).val =
      Matrix.fromBlocks (Matrix.transvection i j t) 0 0 (Matrix.transvection j i (-t)) := by
  rw [canonicalDifferenceRoot_projection]
  change LinearMap.toMatrix (symplecticBasis F n) (symplecticBasis F n)
    ((linearTranspose F n (rootShearLinear F n i j hij t)).toLinearMap.prodMap
      (rootShearLinear F n i j hij t).symm.toLinearMap) = _
  rw [rootShearLinear_transpose, rootShearLinear_symm]
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [LinearMap.toMatrix_apply, symplecticBasis, Matrix.fromBlocks,
      Matrix.transvection, rootShearLinear, rootShear, Matrix.single, Matrix.one_apply,
      Pi.single_apply]
  · by_cases ha : a = i
    · subst a
      simp
    · simp [ha, Ne.symm ha]
  · by_cases ha : a = j
    · subst a
      by_cases hb : i = b <;> simp [hb]
    · simp [ha, Ne.symm ha]

/-- The long root has the single upper-right entry `t`, with no factor two. -/
theorem canonicalLongRoot_matrix (i : Fin n) (t : F) :
    (metaplecticProjection F n ψ hψ
      (canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd t))).val =
      Matrix.fromBlocks 1 (Matrix.single i i t) 0 1 := by
  rw [canonicalLongRoot_projection]
  have hQ : (Matrix.single i i t).toBilin'.toQuadraticMap =
      t • (QuadraticMap.proj i i : QuadraticForm F (Fin n → F)) := by
    ext x
    simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply',
      Matrix.single_mulVec_eq, dotProduct_smul, QuadraticMap.proj_apply, smul_eq_mul]
    ring
  rw [← hQ]
  apply symplecticQuadraticShear_matrix
  simp [Matrix.IsSymm, Matrix.transpose_single]

/-- The short sum root has the two symmetric upper-right entries `t`. -/
theorem canonicalShortRoot_matrix (i j : Fin n) (hij : i ≠ j) (t : F) :
    (metaplecticProjection F n ψ hψ
      (canonicalShortRoot F n ψ hψ i j hij (Multiplicative.ofAdd t))).val =
      Matrix.fromBlocks 1 (Matrix.single i j t + Matrix.single j i t) 0 1 := by
  rw [canonicalShortRoot_projection]
  have hQ : (Matrix.single i j t + Matrix.single j i t).toBilin'.toQuadraticMap =
      (2 * t) • (QuadraticMap.proj i j : QuadraticForm F (Fin n → F)) := by
    ext x
    simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply',
      Matrix.single_mulVec_eq, dotProduct_smul,
      QuadraticMap.proj_apply, smul_eq_mul]
    ring
  rw [← hQ]
  apply symplecticQuadraticShear_matrix
  simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_single, add_comm]

/-- For a symmetric matrix the negative quadratic lift has positive lower-left block. -/
theorem canonicalNegativeQuadraticRoot_matrix
    (S : Matrix (Fin n) (Fin n) F) (hS : S.IsSymm) (t : F) :
    (metaplecticProjection F n ψ hψ (canonicalNegativeQuadraticRoot F n ψ hψ
      S.toBilin'.toQuadraticMap (Multiplicative.ofAdd t))).val =
      Matrix.fromBlocks 1 0 (t • S) 1 := by
  have hQ : (t • S).toBilin'.toQuadraticMap = t • S.toBilin'.toQuadraticMap := by
    ext x
    simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply',
      smul_eq_mul]
  calc
    _ = (localIntertwinerProjection F n ψ hψ
        (localIntertwinerLower F n ψ hψ (-(t • S.toBilin'.toQuadraticMap)))).val := rfl
    _ = _ := by
      rw [← hQ]
      exact localIntertwinerLower_projection_matrix F n ψ hψ (t • S) (hS.smul t)

/-- Integral difference roots lie in the original integral metaplectic preimage. -/
theorem canonicalDifferenceRoot_mem_K (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    canonicalDifferenceRoot F n ψ hψ i j hij (Multiplicative.ofAdd (t : F)) ∈
      metaplecticK F n ψ hψ := by
  change metaplecticProjection F n ψ hψ _ ∈ integralSymplecticSubgroup F n
  rw [mem_integralSymplecticSubgroup_iff, canonicalDifferenceRoot_matrix]
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F) :=
    Matrix.fromBlocks (Matrix.transvection i j t) 0 0 (Matrix.transvection j i (-t))
  have hm : M.map (Integers F).val.toRingHom =
      Matrix.fromBlocks (Matrix.transvection i j (t : F)) 0 0
        (Matrix.transvection j i (-(t : F))) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [M, Matrix.fromBlocks, Matrix.transvection, Matrix.single, Matrix.one_apply]
    all_goals split_ifs <;> simp
  rw [← hm]
  exact fun a b ↦ (M a b).property

/-- Integral long roots lie in the original integral metaplectic preimage. -/
theorem canonicalLongRoot_mem_K (i : Fin n) (t : Integers F) :
    canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd (t : F)) ∈
      metaplecticK F n ψ hψ := by
  change metaplecticProjection F n ψ hψ _ ∈ integralSymplecticSubgroup F n
  rw [mem_integralSymplecticSubgroup_iff, canonicalLongRoot_matrix]
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F) :=
    Matrix.fromBlocks 1 (Matrix.single i i t) 0 1
  have hm : M.map (Integers F).val.toRingHom =
      Matrix.fromBlocks 1 (Matrix.single i i (t : F)) 0 1 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [M, Matrix.fromBlocks, Matrix.single, Matrix.one_apply]
    all_goals split_ifs <;> simp
  rw [← hm]
  exact fun a b ↦ (M a b).property

/-- Integral short roots lie in the original integral metaplectic preimage. -/
theorem canonicalShortRoot_mem_K (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    canonicalShortRoot F n ψ hψ i j hij (Multiplicative.ofAdd (t : F)) ∈
      metaplecticK F n ψ hψ := by
  change metaplecticProjection F n ψ hψ _ ∈ integralSymplecticSubgroup F n
  rw [mem_integralSymplecticSubgroup_iff, canonicalShortRoot_matrix]
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F) :=
    Matrix.fromBlocks 1 (Matrix.single i j t + Matrix.single j i t) 0 1
  have hm : M.map (Integers F).val.toRingHom =
      Matrix.fromBlocks 1 (Matrix.single i j (t : F) + Matrix.single j i (t : F)) 0 1 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [M, Matrix.fromBlocks, Matrix.single, Matrix.one_apply]
    all_goals split_ifs <;> simp
  rw [← hm]
  exact fun a b ↦ (M a b).property

/-- The integral difference-root lift as an element of the group on which `τ_L` acts. -/
def integralCanonicalDifferenceRoot (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    metaplecticK F n ψ hψ :=
  ⟨canonicalDifferenceRoot F n ψ hψ i j hij (Multiplicative.ofAdd (t : F)),
    canonicalDifferenceRoot_mem_K F n ψ hψ i j hij t⟩

/-- The integral long-root lift in the actual compact open subgroup. -/
def integralCanonicalLongRoot (i : Fin n) (t : Integers F) : metaplecticK F n ψ hψ :=
  ⟨canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd (t : F)),
    canonicalLongRoot_mem_K F n ψ hψ i t⟩

/-- The integral short-root lift in the actual compact open subgroup. -/
def integralCanonicalShortRoot (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    metaplecticK F n ψ hψ :=
  ⟨canonicalShortRoot F n ψ hψ i j hij (Multiplicative.ofAdd (t : F)),
    canonicalShortRoot_mem_K F n ψ hψ i j hij t⟩

/-- Compatibility of the actual `τ_L` with the existing difference-root lattice operator. -/
theorem tauL_canonicalDifferenceRoot (i j : Fin n) (hij : i ≠ j) (t : Integers F)
    (f : LocalLatticeSpace F n) :
    tauL F n ψ hψ (integralCanonicalDifferenceRoot F n ψ hψ i j hij t) f =
      latticeShear F n i j hij t f := by
  apply Subtype.ext
  exact omegaPsi_canonicalDifferenceRoot_lattice F n ψ hψ i j hij t f

/-- Compatibility of the actual `τ_L` with the existing long-root lattice operator. -/
theorem tauL_canonicalLongRoot (i : Fin n) (t : Integers F) (f : LocalLatticeSpace F n) :
    tauL F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i t) f =
      latticeLongRoot F n ψ hψ i t f := by
  apply Subtype.ext
  exact omegaPsi_canonicalLongRoot_lattice F n ψ hψ i t f

/-- Compatibility of the actual `τ_L` with the existing short-root lattice operator. -/
theorem tauL_canonicalShortRoot (i j : Fin n) (hij : i ≠ j) (t : Integers F)
    (f : LocalLatticeSpace F n) :
    tauL F n ψ hψ (integralCanonicalShortRoot F n ψ hψ i j hij t) f =
      latticeShortRoot F n ψ hψ i j t f := by
  apply Subtype.ext
  exact omegaPsi_canonicalShortRoot_lattice F n ψ hψ i j hij t f

/-- The scalar relating the actual standard Weyl word to the ambient Fourier lift. -/
theorem canonicalWeyl_eq_scalar_fourier :
    (derivedIntertwinerWeyl F n ψ hψ).val =
      localIntertwinerScalar F n ψ hψ
        (localWeilScalar F n ψ hψ (standardQuadraticDatum F n)) *
        localIntertwinerFourier F n ψ hψ := by
  apply localIntertwinerOperator_injective F ψ hψ n
  exact derivedIntertwinerWeyl_operator F n ψ hψ

/-- Scalar cancellation identifies the lower lift with conjugation by the actual Weyl word. -/
theorem canonicalNegativeQuadraticRoot_weyl
    (Q : QuadraticForm F (Fin n → F)) (t : F) :
    canonicalNegativeQuadraticRoot F n ψ hψ Q (Multiplicative.ofAdd t) =
      (derivedIntertwinerWeyl F n ψ hψ)⁻¹ *
        canonicalQuadraticRoot F n ψ hψ Q (Multiplicative.ofAdd (-t)) *
        derivedIntertwinerWeyl F n ψ hψ := by
  have aux {G : Type _} [Group G] (w c u : G) (hc : Commute c u) :
      w⁻¹ * u * w = (c * w)⁻¹ * u * (c * w) := by
    rw [mul_inv_rev]
    calc
      _ = w⁻¹ * (c⁻¹ * (c * u)) * w := by simp
      _ = w⁻¹ * (c⁻¹ * (u * c)) * w := by rw [hc.eq]
      _ = _ := by group
  apply Subtype.ext
  change (canonicalNegativeQuadraticRoot F n ψ hψ Q (Multiplicative.ofAdd t)).val =
    (derivedIntertwinerWeyl F n ψ hψ).val⁻¹ *
      (canonicalQuadraticRoot F n ψ hψ Q (Multiplicative.ofAdd (-t))).val *
      (derivedIntertwinerWeyl F n ψ hψ).val
  rw [canonicalNegativeQuadraticRoot_conjugate, canonicalWeyl_eq_scalar_fourier]
  exact aux _ _ _ (localIntertwinerScalar_central F n ψ hψ _ _)

end
end Char2Theta.Dyadic


namespace Char2Theta.Dyadic
noncomputable section
open scoped Classical

/-! ## 根参数的商群下降与 Weyl／环面根词 -/

section ParameterQuotient
variable {O : Type*} [CommRing O] {X : Type*}

/-- Periodicity by the principal ideal gives equality on its quotient classes. -/
theorem rootParameter_congr (r : ℕ) (f : O → X)
    (hf : ∀ s u, f (s + r * u) = f s) (s t : O)
    (hst : Ideal.Quotient.mk (rationalIdeal O r) s =
      Ideal.Quotient.mk (rationalIdeal O r) t) : f s = f t := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hst)
  have he : s = t + r * u := by linear_combination hu
  rw [he]
  exact hf t u

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- Descent of a parameter representation, using mathlib's additive quotient universal property. -/
def rootRepresentationMod (r : ℕ) (ρ : Representation ℂ (Multiplicative O) V)
    (hρ : ∀ u : O, ρ (Multiplicative.ofAdd (r * u)) = 1) :
    Representation ℂ (Multiplicative (O ⧸ rationalIdeal O r)) V :=
  (QuotientAddGroup.lift (rationalIdeal O r).toAddSubgroup ρ.toAdditiveRight (by
    intro t ht
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ht
    exact hρ u)).toMultiplicativeLeft

/-- The descended representation is the original action on every representative. -/
theorem rootRepresentationMod_mk (r : ℕ) (ρ : Representation ℂ (Multiplicative O) V)
    (hρ : ∀ u : O, ρ (Multiplicative.ofAdd (r * u)) = 1) (t : O) :
    rootRepresentationMod r ρ hρ
      (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal O r) t)) =
        ρ (Multiplicative.ofAdd t) := by
  rfl

variable {G : Type*} [Group G]

/-- The root word `xα(a) x₋α(-a⁻¹) xα(a)` in §2.2. -/
def canonicalRootWeylWord (x y : Multiplicative O →* G) (a : Oˣ) : G :=
  x (Multiplicative.ofAdd (a : O)) *
    y (Multiplicative.ofAdd (-(↑a⁻¹ : O))) * x (Multiplicative.ofAdd (a : O))

/-- The root word `hα(a)=wα(a)wα(-1)` in §2.2. -/
def canonicalRootTorusWord (x y : Multiplicative O →* G) (a : Oˣ) : G :=
  canonicalRootWeylWord x y a * canonicalRootWeylWord x y (-1)

/-- Additive root relations alone fix the inverse of the unit Weyl word. -/
theorem canonicalRootWeylWord_neg_one (x y : Multiplicative O →* G) :
    canonicalRootWeylWord x y (-1) = (canonicalRootWeylWord x y 1)⁻¹ := by
  simp [canonicalRootWeylWord, map_inv, mul_inv_rev, mul_assoc]

/-- The torus root word at one is the identity. -/
theorem canonicalRootTorusWord_one (x y : Multiplicative O →* G) :
    canonicalRootTorusWord x y 1 = 1 := by
  rw [canonicalRootTorusWord, canonicalRootWeylWord_neg_one, mul_inv_cancel]

/-- Parameter descent makes deep-unit torus words act trivially, without a group splitting. -/
theorem canonicalRootTorusWord_trivial {M : Type*} [Monoid M]
    (ρ : G →* M) (x y : Multiplicative O →* G) (r : ℕ)
    (hx : ∀ s t, Ideal.Quotient.mk (rationalIdeal O r) s =
      Ideal.Quotient.mk (rationalIdeal O r) t →
        ρ (x (Multiplicative.ofAdd s)) = ρ (x (Multiplicative.ofAdd t)))
    (hy : ∀ s t, Ideal.Quotient.mk (rationalIdeal O r) s =
      Ideal.Quotient.mk (rationalIdeal O r) t →
        ρ (y (Multiplicative.ofAdd s)) = ρ (y (Multiplicative.ofAdd t)))
    (a : Oˣ) (ha : Ideal.Quotient.mk (rationalIdeal O r) (a : O) = 1) :
    ρ (canonicalRootTorusWord x y a) = 1 := by
  let q := Ideal.Quotient.mk (rationalIdeal O r)
  have hi : q (↑a⁻¹ : O) = 1 := by
    have hh : q (a : O) * q (↑a⁻¹ : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    change q (a : O) = 1 at ha
    rwa [ha, one_mul] at hh
  have hp := hx (a : O) 1 (by simpa only [map_one] using ha)
  have hn := hy (-(↑a⁻¹ : O)) (-1) (by
    simpa only [map_neg, map_one] using congrArg Neg.neg hi)
  have hw : ρ (canonicalRootWeylWord x y a) = ρ (canonicalRootWeylWord x y 1) := by
    simp only [canonicalRootWeylWord, map_mul, Units.val_one, inv_one, hp, hn]
  rw [canonicalRootTorusWord, map_mul, hw, ← map_mul,
    ← canonicalRootTorusWord, canonicalRootTorusWord_one, map_one]

end ParameterQuotient

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- The operator of the original `tauL`, with its bundled coercion made explicit once. -/
def tauLOperator (g : metaplecticK F n ψ hψ) : Module.End ℂ (LocalLatticeSpace F n) :=
  tauL F n ψ hψ g

/-- This operator interface is definitionally the original lattice action. -/
theorem tauLOperator_apply (g : metaplecticK F n ψ hψ) (f : LocalLatticeSpace F n) :
    tauLOperator F n ψ hψ g f = tauL F n ψ hψ g f := by
  rfl

/-- Long-root lattice operators depend only on the parameter modulo `4𝒪`. -/
theorem latticeLongRoot_add_four (i : Fin n) (s u : Integers F) :
    latticeLongRoot F n ψ hψ i (s + 4 * u) = latticeLongRoot F n ψ hψ i s := by
  apply LinearEquiv.ext
  intro f
  apply (latticeEquivFinite F n).injective
  funext a
  obtain ⟨x, rfl⟩ := reduceVector_surjective F n a
  simp only [latticeLongRoot_finite]
  have he := character_eq_of_sub_eq_four F ψ hψ
    (((s + 4 * u : Integers F) : F) * (x i : F) ^ 2)
    ((s : F) * (x i : F) ^ 2) (u * x i ^ 2) (by
      push_cast
      rw [show ((4 : Integers F) : F) = 4 from rfl]
      ring)
  rw [he]

/-- Sum-root lattice operators already depend only on the parameter modulo `2𝒪`. -/
theorem latticeShortRoot_add_two (i j : Fin n) (s u : Integers F) :
    latticeShortRoot F n ψ hψ i j (s + 2 * u) = latticeShortRoot F n ψ hψ i j s := by
  apply LinearEquiv.ext
  intro f
  apply (latticeEquivFinite F n).injective
  funext a
  obtain ⟨x, rfl⟩ := reduceVector_surjective F n a
  simp only [latticeShortRoot_finite]
  have he := character_eq_of_sub_eq_four F ψ hψ
    (2 * ((s + 2 * u : Integers F) : F) * (x i : F) * (x j : F))
    (2 * (s : F) * (x i : F) * (x j : F)) (u * x i * x j) (by
      push_cast
      rw [show ((2 : Integers F) : F) = 2 from rfl]
      ring)
  rw [he]

/-- Difference-root lattice operators also depend only on the parameter modulo `2𝒪`. -/
theorem latticeShear_add_two (i j : Fin n) (hij : i ≠ j) (s u : Integers F) :
    latticeShear F n i j hij (s + 2 * u) = latticeShear F n i j hij s := by
  apply LinearEquiv.ext
  intro f
  apply (latticeEquivFinite F n).injective
  funext a
  obtain ⟨x, rfl⟩ := reduceVector_surjective F n a
  simp only [latticeShear_finite]
  apply congrArg ((latticeEquivFinite F n) f)
  apply (reduceVector_eq_iff F n _ _).mpr
  refine ⟨fun k ↦ if k = j then u * x i else 0, ?_⟩
  funext k
  by_cases hk : k = j <;>
    simp [integralVector, integralRootShear, hk]
  rw [show ((2 : Integers F) : F) = 2 from rfl]
  ring

/-- The old integral long-root lifts, now packaged as a homomorphism. -/
def integralCanonicalLongRootHom (i : Fin n) :
    Multiplicative (Integers F) →* metaplecticK F n ψ hψ :=
  ((canonicalLongRoot F n ψ hψ i).comp
    (Integers F).val.toRingHom.toAddMonoidHom.toMultiplicative).codRestrict _
      (fun t ↦ canonicalLongRoot_mem_K F n ψ hψ i t.toAdd)

/-- The old integral sum-root lifts as a homomorphism. -/
def integralCanonicalShortRootHom (i j : Fin n) (hij : i ≠ j) :
    Multiplicative (Integers F) →* metaplecticK F n ψ hψ :=
  ((canonicalShortRoot F n ψ hψ i j hij).comp
    (Integers F).val.toRingHom.toAddMonoidHom.toMultiplicative).codRestrict _
      (fun t ↦ canonicalShortRoot_mem_K F n ψ hψ i j hij t.toAdd)

/-- The old integral difference-root lifts as a homomorphism. -/
def integralCanonicalDifferenceRootHom (i j : Fin n) (hij : i ≠ j) :
    Multiplicative (Integers F) →* metaplecticK F n ψ hψ :=
  ((canonicalDifferenceRoot F n ψ hψ i j hij).comp
    (Integers F).val.toRingHom.toAddMonoidHom.toMultiplicative).codRestrict _
      (fun t ↦ canonicalDifferenceRoot_mem_K F n ψ hψ i j hij t.toAdd)

/-- Mod-four dependence for the actual long-root action on the lattice space. -/
theorem tauL_longRoot_congr (i : Fin n) (s t : Integers F)
    (hst : Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t) :
    tauLOperator F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i s) =
      tauLOperator F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i t) := by
  apply rootParameter_congr 4
    (fun t ↦ tauL F n ψ hψ
      (integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd t))) _ s t hst
  intro v u
  apply LinearMap.ext
  intro f
  change tauL F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i (v + 4 * u)) f =
    tauL F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i v) f
  calc
    _ = latticeLongRoot F n ψ hψ i (v + 4 * u) f :=
      tauL_canonicalLongRoot F n ψ hψ i (v + 4 * u) f
    _ = latticeLongRoot F n ψ hψ i v f :=
      congrArg (fun e : LocalLatticeSpace F n ≃ₗ[ℂ] LocalLatticeSpace F n ↦ e f)
        (latticeLongRoot_add_four F n ψ hψ i v u)
    _ = _ := (tauL_canonicalLongRoot F n ψ hψ i v f).symm

/-- Mod-two dependence for the actual sum-root action. -/
theorem tauL_shortRoot_congr (i j : Fin n) (hij : i ≠ j) (s t : Integers F)
    (hst : Ideal.Quotient.mk (rationalIdeal (Integers F) 2) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t) :
    tauLOperator F n ψ hψ (integralCanonicalShortRoot F n ψ hψ i j hij s) =
      tauLOperator F n ψ hψ (integralCanonicalShortRoot F n ψ hψ i j hij t) := by
  apply rootParameter_congr 2
    (fun t ↦ tauL F n ψ hψ
      (integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd t))) _ s t hst
  intro v u
  apply LinearMap.ext
  intro f
  change tauL F n ψ hψ (integralCanonicalShortRoot F n ψ hψ i j hij (v + 2 * u)) f =
    tauL F n ψ hψ (integralCanonicalShortRoot F n ψ hψ i j hij v) f
  calc
    _ = latticeShortRoot F n ψ hψ i j (v + 2 * u) f :=
      tauL_canonicalShortRoot F n ψ hψ i j hij (v + 2 * u) f
    _ = latticeShortRoot F n ψ hψ i j v f :=
      congrArg (fun e : LocalLatticeSpace F n ≃ₗ[ℂ] LocalLatticeSpace F n ↦ e f)
        (latticeShortRoot_add_two F n ψ hψ i j v u)
    _ = _ := (tauL_canonicalShortRoot F n ψ hψ i j hij v f).symm

/-- Mod-two dependence for the actual difference-root action. -/
theorem tauL_differenceRoot_congr (i j : Fin n) (hij : i ≠ j) (s t : Integers F)
    (hst : Ideal.Quotient.mk (rationalIdeal (Integers F) 2) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t) :
    tauLOperator F n ψ hψ
        (integralCanonicalDifferenceRoot F n ψ hψ i j hij s) =
      tauLOperator F n ψ hψ
        (integralCanonicalDifferenceRoot F n ψ hψ i j hij t) := by
  apply rootParameter_congr 2
    (fun t ↦ tauL F n ψ hψ
      (integralCanonicalDifferenceRootHom F n ψ hψ i j hij (Multiplicative.ofAdd t))) _ s t hst
  intro v u
  apply LinearMap.ext
  intro f
  change tauL F n ψ hψ (integralCanonicalDifferenceRoot F n ψ hψ i j hij (v + 2 * u)) f =
    tauL F n ψ hψ (integralCanonicalDifferenceRoot F n ψ hψ i j hij v) f
  calc
    _ = latticeShear F n i j hij (v + 2 * u) f :=
      tauL_canonicalDifferenceRoot F n ψ hψ i j hij (v + 2 * u) f
    _ = latticeShear F n i j hij v f :=
      congrArg (fun e : LocalLatticeSpace F n ≃ₗ[ℂ] LocalLatticeSpace F n ↦ e f)
        (latticeShear_add_two F n i j hij v u)
    _ = _ := (tauL_canonicalDifferenceRoot F n ψ hψ i j hij v f).symm

/-- Congruence modulo four implies congruence modulo two, including ramified extensions. -/
theorem modTwo_eq_of_modFour_eq (s t : Integers F)
    (hst : Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t) :
    Ideal.Quotient.mk (rationalIdeal (Integers F) 2) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hst)
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨2 * u, ?_⟩
  linear_combination hu

/-- The actual standard Weyl word lies over an integral symplectic matrix. -/
theorem canonicalWeyl_mem_K : derivedIntertwinerWeyl F n ψ hψ ∈ metaplecticK F n ψ hψ := by
  change metaplecticProjection F n ψ hψ _ ∈ integralSymplecticSubgroup F n
  rw [mem_integralSymplecticSubgroup_iff, derivedIntertwinerWeyl_projection,
    symplecticWeyl_matrix]
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F) :=
    Matrix.fromBlocks 0 1 (-1) 0
  have hm : M.map (Integers F).val.toRingHom = Matrix.fromBlocks 0 1 (-1) 0 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [M, Matrix.fromBlocks, Matrix.one_apply]
    all_goals split_ifs <;> simp
  rw [← hm]
  exact fun a b ↦ (M a b).property

/-- The standard Weyl word as an element of the actual compact open preimage. -/
def integralCanonicalWeyl : metaplecticK F n ψ hψ :=
  ⟨derivedIntertwinerWeyl F n ψ hψ, canonicalWeyl_mem_K F n ψ hψ⟩

/-- The ambient Fourier equivalence restricts to the existing normalized finite transform. -/
theorem localFourierEquiv_lattice (f : LocalLatticeSpace F n) :
    localFourierEquiv F n ψ hψ f.val = (normalizedLatticeFourier F n ψ hψ f).val := by
  exact localFourierOperator_lattice_eq F n ψ hψ f

/-- The inverse Fourier equivalence has the inverse normalized finite restriction. -/
theorem localFourierEquiv_symm_lattice (f : LocalLatticeSpace F n) :
    (localFourierEquiv F n ψ hψ).symm f.val =
      ((normalizedLatticeFourier F n ψ hψ).symm f).val := by
  apply (localFourierEquiv F n ψ hψ).injective
  rw [LinearEquiv.apply_symm_apply, localFourierEquiv_lattice,
    LinearEquiv.apply_symm_apply]

/-- The lattice Weyl action retains its original Gaussian scalar. -/
theorem tauL_integralCanonicalWeyl (f : LocalLatticeSpace F n) :
    tauLOperator F n ψ hψ (integralCanonicalWeyl F n ψ hψ) f =
      localWeilIndex F n ψ hψ (standardQuadraticDatum F n) •
        normalizedLatticeFourier F n ψ hψ f := by
  apply Subtype.ext
  change omegaPsi F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ) f.val = _
  rw [omegaPsi_canonicalWeyl, localFourierEquiv_lattice]
  rfl

/-- The integral negative long-root homomorphism, with the fixed positive lower-block parameter. -/
def integralCanonicalNegativeLongRootHom (i : Fin n) :
    Multiplicative (Integers F) →* metaplecticK F n ψ hψ :=
  ((MulAut.conj (integralCanonicalWeyl F n ψ hψ)⁻¹).toMonoidHom).comp
    ((integralCanonicalLongRootHom F n ψ hψ i).comp
      (MulEquiv.inv (Multiplicative (Integers F))).toMonoidHom)

/-- The integral negative sum-root homomorphism. -/
def integralCanonicalNegativeShortRootHom (i j : Fin n) (hij : i ≠ j) :
    Multiplicative (Integers F) →* metaplecticK F n ψ hψ :=
  ((MulAut.conj (integralCanonicalWeyl F n ψ hψ)⁻¹).toMonoidHom).comp
    ((integralCanonicalShortRootHom F n ψ hψ i j hij).comp
      (MulEquiv.inv (Multiplicative (Integers F))).toMonoidHom)

/-- The negative long-root element of the original integral preimage. -/
def integralCanonicalNegativeLongRoot (i : Fin n) (t : Integers F) :
    metaplecticK F n ψ hψ :=
  integralCanonicalNegativeLongRootHom F n ψ hψ i (Multiplicative.ofAdd t)

/-- The negative sum-root element of the original integral preimage. -/
def integralCanonicalNegativeShortRoot (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    metaplecticK F n ψ hψ :=
  integralCanonicalNegativeShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd t)

/-- The integral construction is the previously fixed actual negative long-root lift. -/
theorem integralCanonicalNegativeLongRoot_val (i : Fin n) (t : Integers F) :
    (integralCanonicalNegativeLongRoot F n ψ hψ i t).val =
      canonicalNegativeQuadraticRoot F n ψ hψ (QuadraticMap.proj i i)
        (Multiplicative.ofAdd (t : F)) := by
  have aux {G : Type _} [Group G] (w u : G) :
      w⁻¹ * u * (w⁻¹)⁻¹ = w⁻¹ * u * w := by rw [inv_inv]
  calc
    _ = (derivedIntertwinerWeyl F n ψ hψ)⁻¹ *
        canonicalQuadraticRoot F n ψ hψ (QuadraticMap.proj i i) (Multiplicative.ofAdd (-(t : F))) *
        derivedIntertwinerWeyl F n ψ hψ := by
      change (derivedIntertwinerWeyl F n ψ hψ)⁻¹ *
        canonicalQuadraticRoot F n ψ hψ (QuadraticMap.proj i i) (Multiplicative.ofAdd (-(t : F))) *
        ((derivedIntertwinerWeyl F n ψ hψ)⁻¹)⁻¹ = _
      exact aux _ _
    _ = _ := (canonicalNegativeQuadraticRoot_weyl F n ψ hψ (QuadraticMap.proj i i)
      (t : F)).symm

/-- The integral construction is the previously fixed actual negative sum-root lift. -/
theorem integralCanonicalNegativeShortRoot_val (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    (integralCanonicalNegativeShortRoot F n ψ hψ i j hij t).val =
      canonicalNegativeQuadraticRoot F n ψ hψ ((2 : F) • QuadraticMap.proj i j)
        (Multiplicative.ofAdd (t : F)) := by
  have aux {G : Type _} [Group G] (w u : G) :
      w⁻¹ * u * (w⁻¹)⁻¹ = w⁻¹ * u * w := by rw [inv_inv]
  calc
    _ = (derivedIntertwinerWeyl F n ψ hψ)⁻¹ *
        canonicalQuadraticRoot F n ψ hψ ((2 : F) • QuadraticMap.proj i j)
          (Multiplicative.ofAdd (-(t : F))) *
        derivedIntertwinerWeyl F n ψ hψ := by
      change (derivedIntertwinerWeyl F n ψ hψ)⁻¹ *
        canonicalQuadraticRoot F n ψ hψ ((2 : F) • QuadraticMap.proj i j)
          (Multiplicative.ofAdd (-(t : F))) *
        ((derivedIntertwinerWeyl F n ψ hψ)⁻¹)⁻¹ = _
      exact aux _ _
    _ = _ := (canonicalNegativeQuadraticRoot_weyl F n ψ hψ ((2 : F) • QuadraticMap.proj i j)
      (t : F)).symm

/-- Negative long-root lattice action as an exact finite Fourier conjugate. -/
theorem tauL_negativeLongRoot (i : Fin n) (t : Integers F) (f : LocalLatticeSpace F n) :
    tauLOperator F n ψ hψ
        (integralCanonicalNegativeLongRoot F n ψ hψ i t) f =
      (normalizedLatticeFourier F n ψ hψ).symm
        (latticeLongRoot F n ψ hψ i (-t) (normalizedLatticeFourier F n ψ hψ f)) := by
  apply Subtype.ext
  change omegaPsi F n ψ hψ
    (integralCanonicalNegativeLongRootHom F n ψ hψ i
      (Multiplicative.ofAdd t)).val f.val = _
  have hv : (integralCanonicalNegativeLongRootHom F n ψ hψ i
      (Multiplicative.ofAdd t)).val = canonicalNegativeQuadraticRoot F n ψ hψ
        (QuadraticMap.proj i i) (Multiplicative.ofAdd (t : F)) :=
    integralCanonicalNegativeLongRoot_val F n ψ hψ i t
  rw [hv, omegaPsi_canonicalNegativeQuadraticRoot,
    localFourierEquiv_lattice]
  let g := normalizedLatticeFourier F n ψ hψ f
  have hp : quadraticPhase F n ψ hψ (-((t : F) • (QuadraticMap.proj i i))) g.val =
      (latticeLongRoot F n ψ hψ i (-t) g).val := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro z
    change (ψ (-((t : F) * (z i * z i))) : ℂ) * g.val.val z =
      (ψ ((-(t : F)) * z i ^ 2) : ℂ) * g.val.val z
    congr 3
    ring
  rw [hp, localFourierEquiv_symm_lattice]

/-- Negative sum-root lattice action as an exact finite Fourier conjugate. -/
theorem tauL_negativeShortRoot (i j : Fin n) (hij : i ≠ j) (t : Integers F)
    (f : LocalLatticeSpace F n) :
    tauLOperator F n ψ hψ
        (integralCanonicalNegativeShortRoot F n ψ hψ i j hij t) f =
      (normalizedLatticeFourier F n ψ hψ).symm
        (latticeShortRoot F n ψ hψ i j (-t) (normalizedLatticeFourier F n ψ hψ f)) := by
  apply Subtype.ext
  change omegaPsi F n ψ hψ
    (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij
      (Multiplicative.ofAdd t)).val f.val = _
  have hv : (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij
      (Multiplicative.ofAdd t)).val = canonicalNegativeQuadraticRoot F n ψ hψ
        ((2 : F) • QuadraticMap.proj i j) (Multiplicative.ofAdd (t : F)) :=
    integralCanonicalNegativeShortRoot_val F n ψ hψ i j hij t
  rw [hv, omegaPsi_canonicalNegativeQuadraticRoot,
    localFourierEquiv_lattice]
  let g := normalizedLatticeFourier F n ψ hψ f
  have hp : quadraticPhase F n ψ hψ (-((t : F) • ((2 : F) • QuadraticMap.proj i j))) g.val =
      (latticeShortRoot F n ψ hψ i j (-t) g).val := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro z
    change (ψ (-((t : F) * (2 * (z i * z j)))) : ℂ) * g.val.val z =
      (ψ (2 * (-(t : F)) * z i * z j) : ℂ) * g.val.val z
    congr 3
    ring
  rw [hp, localFourierEquiv_symm_lattice]

/-- Negative long roots have the same mod-four parameter descent. -/
theorem tauL_negativeLongRoot_congr (i : Fin n) (s t : Integers F)
    (hst : Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t) :
    tauLOperator F n ψ hψ
        (integralCanonicalNegativeLongRoot F n ψ hψ i s) =
      tauLOperator F n ψ hψ
        (integralCanonicalNegativeLongRoot F n ψ hψ i t) := by
  have he := tauL_longRoot_congr F n ψ hψ i (-s) (-t)
    (by simpa only [map_neg] using congrArg Neg.neg hst)
  change tauL F n ψ hψ
      (integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd (-s))) =
    tauL F n ψ hψ
      (integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd (-t))) at he
  change tauL F n ψ hψ ((integralCanonicalWeyl F n ψ hψ)⁻¹ *
      integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd (-s)) *
      ((integralCanonicalWeyl F n ψ hψ)⁻¹)⁻¹) =
    tauL F n ψ hψ ((integralCanonicalWeyl F n ψ hψ)⁻¹ *
      integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd (-t)) *
      ((integralCanonicalWeyl F n ψ hψ)⁻¹)⁻¹)
  simp only [map_mul, he]

/-- Negative sum roots retain the stronger mod-two parameter descent. -/
theorem tauL_negativeShortRoot_congr (i j : Fin n) (hij : i ≠ j) (s t : Integers F)
    (hst : Ideal.Quotient.mk (rationalIdeal (Integers F) 2) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t) :
    tauLOperator F n ψ hψ
        (integralCanonicalNegativeShortRoot F n ψ hψ i j hij s) =
      tauLOperator F n ψ hψ
        (integralCanonicalNegativeShortRoot F n ψ hψ i j hij t) := by
  have he := tauL_shortRoot_congr F n ψ hψ i j hij (-s) (-t)
    (by simpa only [map_neg] using congrArg Neg.neg hst)
  change tauL F n ψ hψ
      (integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (-s))) =
    tauL F n ψ hψ
      (integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (-t))) at he
  change tauL F n ψ hψ ((integralCanonicalWeyl F n ψ hψ)⁻¹ *
      integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (-s)) *
      ((integralCanonicalWeyl F n ψ hψ)⁻¹)⁻¹) =
    tauL F n ψ hψ ((integralCanonicalWeyl F n ψ hψ)⁻¹ *
      integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (-t)) *
      ((integralCanonicalWeyl F n ψ hψ)⁻¹)⁻¹)
  simp only [map_mul, he]

/-- The parameter ideal is killed by the actual long-root lattice action. -/
theorem tauL_longRoot_parameter_ideal (i : Fin n) (u : Integers F) :
    tauLOperator F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i (4 * u)) = 1 := by
  have he := tauL_longRoot_congr F n ψ hψ i (4 * u) 0 (by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨u, by simp⟩)
  change tauL F n ψ hψ
      (integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd (4 * u))) =
    tauL F n ψ hψ
      (integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd 0)) at he
  change tauL F n ψ hψ
      (integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd (4 * u))) = 1
  simpa only [ofAdd_zero, map_one] using he

/-- The long-root representation with its finite quotient parameter. -/
def longRootRepresentationMod (i : Fin n) :
    Representation ℂ (Multiplicative (A (Integers F))) (LocalLatticeSpace F n) :=
  rootRepresentationMod 4
    ((tauL F n ψ hψ).comp (integralCanonicalLongRootHom F n ψ hψ i))
    (tauL_longRoot_parameter_ideal F n ψ hψ i)

/-- Quotient descent agrees with the original actual action on every integral parameter. -/
theorem longRootRepresentationMod_mk (i : Fin n) (t : Integers F) :
    longRootRepresentationMod F n ψ hψ i
        (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t)) =
      tauLOperator F n ψ hψ
        (integralCanonicalLongRoot F n ψ hψ i t) := by
  rfl

/-- The parameter ideal is killed by the actual short-root lattice action. -/
theorem tauL_shortRoot_parameter_ideal (i j : Fin n) (hij : i ≠ j) (u : Integers F) :
    tauLOperator F n ψ hψ (integralCanonicalShortRoot F n ψ hψ i j hij (2 * u)) = 1 := by
  have he := tauL_shortRoot_congr F n ψ hψ i j hij (2 * u) 0 (by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨u, by simp⟩)
  change tauL F n ψ hψ
      (integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (2 * u))) =
    tauL F n ψ hψ
      (integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd 0)) at he
  change tauL F n ψ hψ
      (integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (2 * u))) = 1
  simpa only [ofAdd_zero, map_one] using he

/-- The short-root representation with its finite quotient parameter. -/
def shortRootRepresentationMod (i j : Fin n) (hij : i ≠ j) :
    Representation ℂ (Multiplicative (R (Integers F))) (LocalLatticeSpace F n) :=
  rootRepresentationMod 2
    ((tauL F n ψ hψ).comp (integralCanonicalShortRootHom F n ψ hψ i j hij))
    (tauL_shortRoot_parameter_ideal F n ψ hψ i j hij)

/-- Quotient descent agrees with the original actual action on every integral parameter. -/
theorem shortRootRepresentationMod_mk (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    shortRootRepresentationMod F n ψ hψ i j hij
        (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t)) =
      tauLOperator F n ψ hψ
        (integralCanonicalShortRoot F n ψ hψ i j hij t) := by
  rfl

/-- The parameter ideal is killed by the actual difference-root lattice action. -/
theorem tauL_differenceRoot_parameter_ideal (i j : Fin n) (hij : i ≠ j) (u : Integers F) :
    tauLOperator F n ψ hψ (integralCanonicalDifferenceRoot F n ψ hψ i j hij (2 * u)) = 1 := by
  have he := tauL_differenceRoot_congr F n ψ hψ i j hij (2 * u) 0 (by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨u, by simp⟩)
  change tauL F n ψ hψ
      (integralCanonicalDifferenceRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (2 * u))) =
    tauL F n ψ hψ
      (integralCanonicalDifferenceRootHom F n ψ hψ i j hij (Multiplicative.ofAdd 0)) at he
  change tauL F n ψ hψ
      (integralCanonicalDifferenceRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (2 * u))) = 1
  simpa only [ofAdd_zero, map_one] using he

/-- The difference-root representation with its finite quotient parameter. -/
def differenceRootRepresentationMod (i j : Fin n) (hij : i ≠ j) :
    Representation ℂ (Multiplicative (R (Integers F))) (LocalLatticeSpace F n) :=
  rootRepresentationMod 2
    ((tauL F n ψ hψ).comp (integralCanonicalDifferenceRootHom F n ψ hψ i j hij))
    (tauL_differenceRoot_parameter_ideal F n ψ hψ i j hij)

/-- Quotient descent agrees with the original actual action on every integral parameter. -/
theorem differenceRootRepresentationMod_mk (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    differenceRootRepresentationMod F n ψ hψ i j hij
        (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t)) =
      tauLOperator F n ψ hψ
        (integralCanonicalDifferenceRoot F n ψ hψ i j hij t) := by
  rfl

/-- The parameter ideal is killed by the actual negative long-root lattice action. -/
theorem tauL_negativeLongRoot_parameter_ideal (i : Fin n) (u : Integers F) :
    tauLOperator F n ψ hψ (integralCanonicalNegativeLongRoot F n ψ hψ i (4 * u)) = 1 := by
  have he := tauL_negativeLongRoot_congr F n ψ hψ i (4 * u) 0 (by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨u, by simp⟩)
  change tauL F n ψ hψ
      (integralCanonicalNegativeLongRootHom F n ψ hψ i (Multiplicative.ofAdd (4 * u))) =
    tauL F n ψ hψ
      (integralCanonicalNegativeLongRootHom F n ψ hψ i (Multiplicative.ofAdd 0)) at he
  change tauL F n ψ hψ
      (integralCanonicalNegativeLongRootHom F n ψ hψ i (Multiplicative.ofAdd (4 * u))) = 1
  simpa only [ofAdd_zero, map_one] using he

/-- The negative long-root representation with its finite quotient parameter. -/
def negativeLongRootRepresentationMod (i : Fin n) :
    Representation ℂ (Multiplicative (A (Integers F))) (LocalLatticeSpace F n) :=
  rootRepresentationMod 4
    ((tauL F n ψ hψ).comp (integralCanonicalNegativeLongRootHom F n ψ hψ i))
    (tauL_negativeLongRoot_parameter_ideal F n ψ hψ i)

/-- Quotient descent agrees with the original actual action on every integral parameter. -/
theorem negativeLongRootRepresentationMod_mk (i : Fin n) (t : Integers F) :
    negativeLongRootRepresentationMod F n ψ hψ i
        (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t)) =
      tauLOperator F n ψ hψ
        (integralCanonicalNegativeLongRoot F n ψ hψ i t) := by
  rfl

/-- The parameter ideal is killed by the actual negative short-root lattice action. -/
theorem tauL_negativeShortRoot_parameter_ideal (i j : Fin n) (hij : i ≠ j) (u : Integers F) :
    tauLOperator F n ψ hψ (integralCanonicalNegativeShortRoot F n ψ hψ i j hij (2 * u)) = 1 := by
  have he := tauL_negativeShortRoot_congr F n ψ hψ i j hij (2 * u) 0 (by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨u, by simp⟩)
  change tauL F n ψ hψ
      (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (2 * u))) =
    tauL F n ψ hψ
      (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd 0)) at he
  change tauL F n ψ hψ
      (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd (2 * u))) = 1
  simpa only [ofAdd_zero, map_one] using he

/-- The negative short-root representation with its finite quotient parameter. -/
def negativeShortRootRepresentationMod (i j : Fin n) (hij : i ≠ j) :
    Representation ℂ (Multiplicative (R (Integers F))) (LocalLatticeSpace F n) :=
  rootRepresentationMod 2
    ((tauL F n ψ hψ).comp (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij))
    (tauL_negativeShortRoot_parameter_ideal F n ψ hψ i j hij)

/-- Quotient descent agrees with the original actual action on every integral parameter. -/
theorem negativeShortRootRepresentationMod_mk (i j : Fin n) (hij : i ≠ j) (t : Integers F) :
    negativeShortRootRepresentationMod F n ψ hψ i j hij
        (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t)) =
      tauLOperator F n ψ hψ
        (integralCanonicalNegativeShortRoot F n ψ hψ i j hij t) := by
  rfl

/-- Equation (2.4) for the long roots, including their opposites. -/
theorem tauL_longRootTorus_deepUnit (i : Fin n) (a : (Integers F)ˣ)
    (ha : Ideal.Quotient.mk (rationalIdeal (Integers F) 4) (a : Integers F) = 1) :
    tauLOperator F n ψ hψ (canonicalRootTorusWord
      (integralCanonicalLongRootHom F n ψ hψ i)
      (integralCanonicalNegativeLongRootHom F n ψ hψ i) a) = 1 ∧
    tauLOperator F n ψ hψ (canonicalRootTorusWord
      (integralCanonicalNegativeLongRootHom F n ψ hψ i)
      (integralCanonicalLongRootHom F n ψ hψ i) a) = 1 := by
  change tauL F n ψ hψ (canonicalRootTorusWord
        (integralCanonicalLongRootHom F n ψ hψ i)
        (integralCanonicalNegativeLongRootHom F n ψ hψ i) a) = 1 ∧
      tauL F n ψ hψ (canonicalRootTorusWord
        (integralCanonicalNegativeLongRootHom F n ψ hψ i)
        (integralCanonicalLongRootHom F n ψ hψ i) a) = 1
  have hp : ∀ s t, Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t →
      tauL F n ψ hψ (integralCanonicalLongRootHom F n ψ hψ i
        (Multiplicative.ofAdd s)) = tauL F n ψ hψ
          (integralCanonicalLongRootHom F n ψ hψ i (Multiplicative.ofAdd t)) := by
    intro s t h
    exact tauL_longRoot_congr F n ψ hψ i s t h
  have hn : ∀ s t, Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t →
      tauL F n ψ hψ (integralCanonicalNegativeLongRootHom F n ψ hψ i
        (Multiplicative.ofAdd s)) = tauL F n ψ hψ
          (integralCanonicalNegativeLongRootHom F n ψ hψ i (Multiplicative.ofAdd t)) := by
    intro s t h
    exact tauL_negativeLongRoot_congr F n ψ hψ i s t h
  constructor
  · exact canonicalRootTorusWord_trivial (tauL F n ψ hψ) _ _ 4
      hp hn a ha
  · exact canonicalRootTorusWord_trivial (tauL F n ψ hψ) _ _ 4
      hn hp a ha

/-- Equation (2.4) for the short roots, including their opposites. -/
theorem tauL_shortRootTorus_deepUnit (i j : Fin n) (hij : i ≠ j) (a : (Integers F)ˣ)
    (ha : Ideal.Quotient.mk (rationalIdeal (Integers F) 4) (a : Integers F) = 1) :
    tauLOperator F n ψ hψ (canonicalRootTorusWord
      (integralCanonicalShortRootHom F n ψ hψ i j hij)
      (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij) a) = 1 ∧
    tauLOperator F n ψ hψ (canonicalRootTorusWord
      (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij)
      (integralCanonicalShortRootHom F n ψ hψ i j hij) a) = 1 := by
  change tauL F n ψ hψ (canonicalRootTorusWord
        (integralCanonicalShortRootHom F n ψ hψ i j hij)
        (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij) a) = 1 ∧
      tauL F n ψ hψ (canonicalRootTorusWord
        (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij)
        (integralCanonicalShortRootHom F n ψ hψ i j hij) a) = 1
  have hp : ∀ s t, Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t →
      tauL F n ψ hψ (integralCanonicalShortRootHom F n ψ hψ i j hij
        (Multiplicative.ofAdd s)) = tauL F n ψ hψ
          (integralCanonicalShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd t)) :=
    fun s t h ↦ tauL_shortRoot_congr F n ψ hψ i j hij s t
      (modTwo_eq_of_modFour_eq F s t h)
  have hn : ∀ s t, Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t →
      tauL F n ψ hψ (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij
        (Multiplicative.ofAdd s)) = tauL F n ψ hψ
          (integralCanonicalNegativeShortRootHom F n ψ hψ i j hij (Multiplicative.ofAdd t)) :=
    fun s t h ↦ tauL_negativeShortRoot_congr F n ψ hψ i j hij s t
      (modTwo_eq_of_modFour_eq F s t h)
  exact ⟨canonicalRootTorusWord_trivial (tauL F n ψ hψ) _ _ 4 hp hn a ha,
    canonicalRootTorusWord_trivial (tauL F n ψ hψ) _ _ 4 hn hp a ha⟩

/-- Equation (2.4) for the difference roots, including their opposites. -/
theorem tauL_differenceRootTorus_deepUnit (i j : Fin n) (hij : i ≠ j) (a : (Integers F)ˣ)
    (ha : Ideal.Quotient.mk (rationalIdeal (Integers F) 4) (a : Integers F) = 1) :
    tauLOperator F n ψ hψ (canonicalRootTorusWord
      (integralCanonicalDifferenceRootHom F n ψ hψ i j hij)
      (integralCanonicalDifferenceRootHom F n ψ hψ j i hij.symm) a) = 1 := by
  change tauL F n ψ hψ (canonicalRootTorusWord
        (integralCanonicalDifferenceRootHom F n ψ hψ i j hij)
        (integralCanonicalDifferenceRootHom F n ψ hψ j i hij.symm) a) = 1
  have hp : ∀ s t, Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t →
      tauL F n ψ hψ (integralCanonicalDifferenceRootHom F n ψ hψ i j hij
        (Multiplicative.ofAdd s)) = tauL F n ψ hψ
          (integralCanonicalDifferenceRootHom F n ψ hψ i j hij (Multiplicative.ofAdd t)) := by
    intro s t h
    exact tauL_differenceRoot_congr F n ψ hψ i j hij s t
      (modTwo_eq_of_modFour_eq F s t h)
  have hn : ∀ s t, Ideal.Quotient.mk (rationalIdeal (Integers F) 4) s =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t →
      tauL F n ψ hψ (integralCanonicalDifferenceRootHom F n ψ hψ j i hij.symm
        (Multiplicative.ofAdd s)) = tauL F n ψ hψ
          (integralCanonicalDifferenceRootHom F n ψ hψ j i hij.symm (Multiplicative.ofAdd t)) := by
    intro s t h
    exact tauL_differenceRoot_congr F n ψ hψ j i hij.symm s t
      (modTwo_eq_of_modFour_eq F s t h)
  exact canonicalRootTorusWord_trivial (tauL F n ψ hψ) _ _ 4 hp hn a ha

end
end Char2Theta.Dyadic

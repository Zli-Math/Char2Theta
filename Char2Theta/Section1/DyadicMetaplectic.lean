import Char2Theta.Section1.DyadicPfister
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Algebra.Polynomial.Roots

/-!
# 实际交织群的平方特征与二符号核（§1.3）

本文件沿用原有实际交织群、振荡 Weil 指数及 Fourier 约定。
由任意非退化二次型的平方指数公式、同时对称主元及 Gaussian 正规词乘法，
在可逆下左分块区域定义平方值，并将其延拓为整个实际交织群的唯一平方特征。
证明标量限制为 c²，因而原导出核包含于两符号。再将 Gaussian 关系映入交换化，
证明对角指数的乘法缺陷属于原导出群；利用取值 −1 的秩一缺陷，得到正秩时
负恒等元的归属、核恰为两元素，以及非平凡核元在完整 L² 上的负恒等作用。
-/

set_option autoImplicit false

namespace Char2Theta.Dyadic
noncomputable section
open scoped BigOperators

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
/-- Coordinate transpose preserves the determinant unit. -/
theorem linearTranspose_det (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    LinearEquiv.det (linearTranspose F n e) = LinearEquiv.det e := by
  have h := LinearEquiv.det_conj e.dualMap (coordinateDual F n).symm
  simp only [LinearEquiv.symm_symm] at h
  rw [linearTranspose, h]
  apply Units.ext
  rw [LinearEquiv.coe_det, LinearEquiv.coe_det]
  change LinearMap.det e.toLinearMap.dualMap = LinearMap.det e.toLinearMap
  exact LinearMap.det_dualMap _

omit [FiniteDimensional ℚ_[2] F] in
/-- Every existing nondegenerate quadratic datum admits diagonal coordinates with unit weights. -/
theorem LocalQuadraticDatum.exists_diagonal_congr (D : LocalQuadraticDatum F n) :
    ∃ (a : Fin n → Fˣ) (e : (Fin n → F) ≃ₗ[F] (Fin n → F)),
      D.congr e = diagonalQuadraticDatum F n a := by
  classical
  letI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  have hp (x y : Fin n → F) :
      D.form.associated x y = ∑ i, x i * D.polarEquiv y i := by
    have h := congrArg (fun B : LinearMap.BilinForm F (Fin n → F) ↦ B x y)
      (QuadraticMap.two_nsmul_associated F D.form)
    change 2 • D.form.associated x y = D.form (x + y) - D.form x - D.form y at h
    rw [D.map_add] at h
    simp only [two_smul] at h
    apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
    linear_combination h
  have hD : D.form.associated.SeparatingLeft := by
    intro x hx
    apply dotProduct_eq_zero
    intro y
    simpa only [hp, LinearEquiv.apply_symm_apply, dotProduct] using hx (D.polarEquiv.symm y)
  have he : ∃ a : Fin n → Fˣ,
      Nonempty (D.form.IsometryEquiv (QuadraticMap.weightedSumSquares F a)) := by
    have h := D.form.equivalent_weightedSumSquares_units_of_nondegenerate' hD
    have hn : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
    rw [hn] at h
    exact h
  obtain ⟨a, ⟨e⟩⟩ := he
  refine ⟨a, e.toLinearEquiv.symm, LocalQuadraticDatum.ext_form F ?_⟩
  ext x
  exact e.symm.map_app x

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
/-- The determinant of the diagonal polar map is the product of its coefficients. -/
theorem diagonalQuadraticDatum_polar_det (a : Fin n → Fˣ) :
    LinearEquiv.det (diagonalQuadraticDatum F n a).polarEquiv = ∏ i, a i := by
  classical
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', Units.coe_prod]
  have hm : LinearMap.toMatrix' (diagonalQuadraticDatum F n a).polarEquiv.toLinearMap =
      Matrix.diagonal (fun i ↦ (a i : F)) := by
    ext i j
    simp [LinearMap.toMatrix'_apply, diagonalQuadraticDatum, Matrix.diagonal_apply,
      Pi.single_apply]
    split_ifs with h
    · change (a i : F) * 1 = a i
      exact mul_one _
    · simp
  rw [hm, Matrix.det_diagonal]

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The square of the actual Weil index depends on dimension and the polar determinant. -/
theorem localWeilIndex_sq_det (D : LocalQuadraticDatum F n) :
    localWeilIndex F n ψ hψ D ^ 2 =
      localWeilIndex F 1 ψ hψ (standardQuadraticDatum F 1) ^ (2 * n) *
        rankOneWeilSquare F ψ hψ (LinearEquiv.det D.polarEquiv) := by
  obtain ⟨a, e, he⟩ := LocalQuadraticDatum.exists_diagonal_congr F n D
  have hd : (∏ i, a i) = LinearEquiv.det D.polarEquiv * LinearEquiv.det e ^ 2 := by
    rw [← diagonalQuadraticDatum_polar_det F n a, ← he]
    simp only [LocalQuadraticDatum.congr, LinearEquiv.det_trans, linearTranspose_det]
    simp [pow_two, mul_comm, mul_left_comm]
  have hs : rankOneWeilSquare F ψ hψ (LinearEquiv.det e ^ 2) = 1 := by
    simp only [rankOneWeilSquare, normalizedRankOneWeilIndex_sq, one_pow]
  have h := localWeilIndex_diagonal_sq F ψ hψ n a
  rw [← he, localWeilIndex_congr] at h
  rw [hd, rankOneWeilSquare_mul, hs, mul_one] at h
  exact h

end

section
variable {F : Type*} [Field F] [Infinite F] {n : ℕ}

/-- Finitely many transverse isotropic block pairs admit one common symmetric pivot. -/
theorem symplectic_exists_simultaneous_symmetric_pivot (s : Finset (K F n)) :
    ∃ X : Matrix (Fin n) (Fin n) F, X.IsSymm ∧
      ∀ g ∈ s, IsUnit (g.val.toBlocks₁₁ + X * g.val.toBlocks₂₁) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Matrix.isSymm_zero, by simp⟩
  | @insert g s hg ih =>
    obtain ⟨X, hX, hx⟩ := ih
    obtain ⟨Y, hY, hy⟩ := symplectic_exists_symmetric_pivot g
    let Z (t : F) := X + t • (Y - X)
    let p (k : K F n) : Polynomial F :=
      Matrix.det ((k.val.toBlocks₁₁ + X * k.val.toBlocks₂₁).map (Polynomial.C : F →+* Polynomial F) +
        (Polynomial.X : Polynomial F) • ((Y - X) * k.val.toBlocks₂₁).map (Polynomial.C : F →+* Polynomial F))
    have he (t : F) (k : K F n) :
        (p k).eval t = (k.val.toBlocks₁₁ + Z t * k.val.toBlocks₂₁).det := by
      change Polynomial.evalRingHom t (Matrix.det _) = _
      rw [(Polynomial.evalRingHom t).map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Z, Matrix.add_mul, Matrix.smul_mul]
      simp only [add_assoc]
    have hp (k : K F n) (hk : k ∈ insert g s) : p k ≠ 0 := by
      rcases Finset.mem_insert.mp hk with hkg | hk
      · subst k
        intro hz
        have h := he 1 g
        rw [hz] at h
        have hu : (g.val.toBlocks₁₁ + Y * g.val.toBlocks₂₁).det ≠ 0 :=
          (Matrix.isUnit_iff_isUnit_det _).mp hy |>.ne_zero
        exact hu (by simpa [Z] using h.symm)
      · intro hz
        have h := he 0 k
        rw [hz] at h
        have hu : (k.val.toBlocks₁₁ + X * k.val.toBlocks₂₁).det ≠ 0 :=
          (Matrix.isUnit_iff_isUnit_det _).mp (hx k hk) |>.ne_zero
        exact hu (by simpa [Z] using h.symm)
    have hprod : (∏ k ∈ insert g s, p k) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
    obtain ⟨t, ht⟩ : ∃ t : F, (∏ k ∈ insert g s, p k).eval t ≠ 0 := by
      by_contra! h
      apply hprod
      exact Polynomial.funext (by simpa using h)
    refine ⟨Z t, hX.add ((hY.sub hX).smul t), ?_⟩
    intro k hk
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← he]
    have hh : (∏ k ∈ insert g s, (p k).eval t) ≠ 0 := by
      change (Polynomial.evalRingHom t) _ ≠ 0 at ht
      simpa only [map_prod, Polynomial.coe_evalRingHom] using ht
    exact Finset.prod_ne_zero_iff.mp hh k hk

end

section
variable {G A : Type*} [Group G] [CommGroup A]

/-- A multiplication law on a subset meeting all finite left-translate intersections
extends to the entire group. The hypotheses are discharged for the actual group below. -/
theorem exists_hom_of_thick_chart (S : Set G)
    (hS : ∀ s : Finset G, ∃ x : G, ∀ g ∈ s, g * x ∈ S)
    (f : G → A) (hf : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S → f (x * y) = f x * f y) :
    ∃ χ : G →* A, ∀ x ∈ S, χ x = f x := by
  classical
  have ht (g : G) : ∃ t : G, t ∈ S ∧ g * t ∈ S := by
    obtain ⟨t, ht⟩ := hS {1, g}
    exact ⟨t, by simpa using ht 1 (by simp), ht g (by simp)⟩
  choose t ht₁ ht₂ using ht
  let c (g : G) := f (g * t g) / f (t g)
  have hc (g u : G) (hu : u ∈ S) (hgu : g * u ∈ S) :
      c g = f (g * u) / f u := by
    obtain ⟨z, hz⟩ := hS {1, g, (t g)⁻¹, u⁻¹}
    have hz₁ : z ∈ S := by simpa using hz 1 (by simp)
    have hz₂ : g * z ∈ S := hz g (by simp)
    have hzt : (t g)⁻¹ * z ∈ S := hz _ (by simp)
    have hzu : u⁻¹ * z ∈ S := hz _ (by simp)
    have h₁ : f (g * z) = f (g * t g) * f ((t g)⁻¹ * z) := by
      simpa [mul_assoc] using hf (g * t g) (ht₂ g) ((t g)⁻¹ * z) hzt
        (by simpa [mul_assoc] using hz₂)
    have h₂ : f z = f (t g) * f ((t g)⁻¹ * z) := by
      simpa [mul_assoc] using hf (t g) (ht₁ g) ((t g)⁻¹ * z) hzt
        (by simpa [mul_assoc] using hz₁)
    have h₃ : f (g * z) = f (g * u) * f (u⁻¹ * z) := by
      simpa [mul_assoc] using hf (g * u) hgu (u⁻¹ * z) hzu
        (by simpa [mul_assoc] using hz₂)
    have h₄ : f z = f u * f (u⁻¹ * z) := by
      simpa [mul_assoc] using hf u hu (u⁻¹ * z) hzu
        (by simpa [mul_assoc] using hz₁)
    calc
      c g = f (g * z) / f z := by rw [h₁, h₂]; simp [c]
      _ = f (g * u) / f u := by rw [h₃, h₄]; simp
  let χ : G →* A :=
    { toFun := c
      map_one' := by simp [c]
      map_mul' := by
        intro g h
        obtain ⟨u, hu⟩ := hS {1, h, g * h}
        have hu₁ : u ∈ S := by simpa using hu 1 (by simp)
        have hu₂ : h * u ∈ S := hu h (by simp)
        have hu₃ : g * (h * u) ∈ S := by simpa [mul_assoc] using hu (g * h) (by simp)
        rw [hc (g * h) u hu₁ (by simpa [mul_assoc] using hu₃),
          hc g (h * u) hu₂ hu₃, hc h u hu₁ hu₂]
        simp only [mul_assoc]
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] }
  refine ⟨χ, ?_⟩
  intro x hx
  change f (x * t x) / f (t x) = f x
  rw [hf x hx (t x) (ht₁ x) (ht₂ x), mul_div_cancel_right]

end

section
variable {F : Type*} [Field F] [Infinite F] {n : ℕ}

/-- The invertible lower-left block region meets every finite family of right translates. -/
theorem symplectic_bigCell_thick (s : Finset (K F n)) :
    ∃ x : K F n, ∀ g ∈ s, IsUnit ((g * x).val.toBlocks₂₁) := by
  classical
  open Matrix in
  obtain ⟨X, hX, hx⟩ := symplectic_exists_simultaneous_symmetric_pivot (s.image Inv.inv)
  let u : K F n := ⟨Matrix.fromBlocks 1 (-X) 0 1, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [hX.eq]⟩
  let w : K F n := ⟨-Matrix.J (Fin n) F,
    SymplecticGroup.neg_mem (SymplecticGroup.J_mem _ _)⟩
  refine ⟨u * w, ?_⟩
  intro g hg
  have hu := hx g⁻¹ (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
  have hi : (g⁻¹).val = Matrix.fromBlocks g.val.toBlocks₂₂.transpose
      (-g.val.toBlocks₁₂.transpose) (-g.val.toBlocks₂₁.transpose) g.val.toBlocks₁₁.transpose := by
    rw [SymplecticGroup.coe_inv]
    nth_rw 1 [← g.val.fromBlocks_toBlocks]
    simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_neg]
  rw [hi] at hu
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₁] at hu
  have ht := (Matrix.isUnit_transpose _).mpr hu
  have hh : IsUnit (g.val.toBlocks₂₂ - g.val.toBlocks₂₁ * X) := by
    simpa [Matrix.transpose_add, Matrix.transpose_mul, hX.eq, sub_eq_add_neg] using ht
  have hm : (g * (u * w)).val.toBlocks₂₁ =
      -(g.val.toBlocks₂₂ - g.val.toBlocks₂₁ * X) := by
    change (g.val * (Matrix.fromBlocks 1 (-X) 0 1 * -Matrix.J (Fin n) F)).toBlocks₂₁ = _
    rw [← g.val.fromBlocks_toBlocks]
    simp [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, sub_eq_add_neg]
  rw [hm]
  exact hh.neg

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Two actual intertwiners over the same symplectic matrix differ by a unique scalar. -/
theorem localIntertwiner_exists_unique_scalar
    (a b : LocalIntertwiner F n ψ hψ)
    (hab : localIntertwinerProjection F n ψ hψ a = localIntertwinerProjection F n ψ hψ b) :
    ∃! c : unitary ℂ, a = localIntertwinerScalar F n ψ hψ c * b := by
  have hk : a * b⁻¹ ∈ (localIntertwinerProjection F n ψ hψ).ker := by
    change localIntertwinerProjection F n ψ hψ (a * b⁻¹) = 1
    simp [hab]
  rw [localIntertwinerProjection_ker_eq_scalar_range] at hk
  obtain ⟨c, hc⟩ := hk
  have ha : a = localIntertwinerScalar F n ψ hψ c * b := by rw [hc]; simp
  refine ⟨c, ha, ?_⟩
  intro d hd
  apply localIntertwinerScalar_injective F n ψ hψ
  exact mul_right_cancel (hd.symm.trans ha)

/-- Composition of normalized pullbacks in the actual intertwining group. -/
theorem localIntertwinerLinearChange_trans
    (e f : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    localIntertwinerLinearChange F n ψ hψ (e.trans f) =
      localIntertwinerLinearChange F n ψ hψ e * localIntertwinerLinearChange F n ψ hψ f := by
  apply localIntertwinerOperator_injective F ψ hψ n
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact linearChangeL2_trans F n e f

/-- Coordinate covariance of the exact upper lift. -/
theorem localIntertwinerLinearChange_upper
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (Q : QuadraticForm F (Fin n → F)) :
    localIntertwinerLinearChange F n ψ hψ e * localIntertwinerUpper F n ψ hψ Q =
      localIntertwinerUpper F n ψ hψ (Q.comp e.toLinearMap) *
        localIntertwinerLinearChange F n ψ hψ e := by
  apply localIntertwinerOperator_injective F ψ hψ n
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact linearChangeL2_quadraticPhase F n ψ hψ e Q

/-- Fourier conjugation of normalized pullback inside the actual intertwining group. -/
theorem localIntertwinerFourier_linearChange
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    localIntertwinerFourier F n ψ hψ * localIntertwinerLinearChange F n ψ hψ e =
      localIntertwinerLinearChange F n ψ hψ (linearTranspose F n e.symm) *
        localIntertwinerFourier F n ψ hψ := by
  apply localIntertwinerOperator_injective F ψ hψ n
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact localFourierL2_linearChange F n ψ hψ e

/-- The Gaussian Bruhat relation holds for the original intertwining pairs. -/
theorem localIntertwinerFourier_quadratic_bruhat (D : LocalQuadraticDatum F n) :
    localIntertwinerFourier F n ψ hψ * localIntertwinerUpper F n ψ hψ D.form *
      localIntertwinerFourier F n ψ hψ =
    localIntertwinerScalar F n ψ hψ (localWeilScalar F n ψ hψ D) *
      localIntertwinerUpper F n ψ hψ (-D.dualForm) *
      localIntertwinerLinearChange F n ψ hψ D.polarEquiv.symm *
      (localIntertwinerFourier F n ψ hψ)⁻¹ * localIntertwinerUpper F n ψ hψ (-D.dualForm) := by
  apply localIntertwinerOperator_injective F ψ hψ n
  simp only [map_mul, map_inv]
  exact localFourierL2Unitary_quadratic_bruhat F n ψ hψ D

/-- The region of the actual intertwining group with invertible lower-left projection block. -/
def localIntertwinerBigCell : Set (LocalIntertwiner F n ψ hψ) :=
  {a | IsUnit (localIntertwinerProjection F n ψ hψ a).val.toBlocks₂₁}

/-- The original surjective projection transfers the finite-intersection property to intertwiners. -/
theorem localIntertwinerBigCell_thick (s : Finset (LocalIntertwiner F n ψ hψ)) :
    ∃ x : LocalIntertwiner F n ψ hψ, ∀ g ∈ s, g * x ∈ localIntertwinerBigCell F n ψ hψ := by
  classical
  obtain ⟨x, hx⟩ := symplectic_bigCell_thick (s.image (localIntertwinerProjection F n ψ hψ))
  obtain ⟨a, ha⟩ := localIntertwinerProjection_surjective F n ψ hψ x
  refine ⟨a, ?_⟩
  intro g hg
  change IsUnit (localIntertwinerProjection F n ψ hψ (g * a)).val.toBlocks₂₁
  rw [map_mul, ha]
  exact hx _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩)

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] (n : ℕ)

omit [NormedAlgebra ℚ_[2] F] in
/-- Coordinate transpose agrees with matrix transpose in the standard basis. -/
theorem linearTranspose_matrix (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    LinearMap.toMatrix' (linearTranspose F n e).toLinearMap =
      (LinearMap.toMatrix' e.toLinearMap).transpose := by
  classical
  ext i j
  have h := dot_linearTranspose F n e (Pi.single i 1) (Pi.single j 1)
  simpa [LinearMap.toMatrix'_apply, Matrix.transpose_apply, Pi.single_apply] using h

omit [NormedAlgebra ℚ_[2] F] in
/-- Matrix blocks of the existing linear-change projection. -/
theorem symplecticLinearChange_matrix (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (symplecticLinearChange F n e).val =
      Matrix.fromBlocks (LinearMap.toMatrix' e.toLinearMap).transpose 0 0
        (LinearMap.toMatrix' e.symm.toLinearMap) := by
  classical
  rw [← linearTranspose_matrix F n e]
  ext i j
  cases i <;> cases j <;>
    simp [symplecticLinearChange, symplecticOfLinear, LinearMap.toMatrix_apply,
      symplecticBasis, LinearMap.toMatrix'_apply, Matrix.fromBlocks]

/-- Matrix blocks of an arbitrary quadratic upper shear. -/
theorem symplecticQuadraticShear_polar_matrix (Q : QuadraticForm F (Fin n → F)) :
    (symplecticQuadraticShear F n Q).val =
      Matrix.fromBlocks 1 (LinearMap.toMatrix' (quadraticPolarMap F n Q)) 0 1 := by
  classical
  ext i j
  cases i <;> cases j <;>
    simp [symplecticQuadraticShear, symplecticOfLinear, LinearMap.toMatrix_apply,
      symplecticBasis, LinearMap.toMatrix'_apply, Matrix.fromBlocks, Matrix.one_apply,
      Pi.single_apply]

/-- The explicit big-cell word, with the existing positive-kernel Fourier convention. -/
theorem symplectic_bruhat_matrix (Q R : QuadraticForm F (Fin n → F))
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (symplecticQuadraticShear F n Q * symplecticLinearChange F n e *
      symplecticWeyl F n * symplecticQuadraticShear F n R).val =
      let P := LinearMap.toMatrix' (quadraticPolarMap F n Q)
      let T := LinearMap.toMatrix' (quadraticPolarMap F n R)
      let E := LinearMap.toMatrix' e.toLinearMap
      let I := LinearMap.toMatrix' e.symm.toLinearMap
      Matrix.fromBlocks (-P * I) (E.transpose - P * I * T) (-I) (-I * T) := by
  simp [Submonoid.coe_mul, symplecticQuadraticShear_polar_matrix,
    symplecticLinearChange_matrix, symplecticWeyl_matrix, Matrix.fromBlocks_multiply,
    sub_eq_add_neg, Matrix.mul_assoc, add_comm]

/-- Every symplectic matrix with invertible lower-left block has a big-cell word. -/
theorem symplectic_bigCell_decomposition (g : K F n) (hg : IsUnit g.val.toBlocks₂₁) :
    ∃ (Q : QuadraticForm F (Fin n → F))
      (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (R : QuadraticForm F (Fin n → F)),
      g = symplecticQuadraticShear F n Q * symplecticLinearChange F n e *
        symplecticWeyl F n * symplecticQuadraticShear F n R := by
  classical
  let A := g.val.toBlocks₁₁
  let B := g.val.toBlocks₁₂
  let C := g.val.toBlocks₂₁
  let D := g.val.toBlocks₂₂
  have hC : IsUnit C := hg
  letI : Invertible C := hC.invertible
  have hm : Matrix.fromBlocks A B C D ∈ K F n := by
    simpa only [A, B, C, D, Matrix.fromBlocks_toBlocks] using g.property
  have hc := SymplecticGroup.fromBlocks_mem_iff.mp hm
  have hr : C * D.transpose = D * C.transpose := by
    have ht := SymplecticGroup.transpose_mem hm
    rw [Matrix.fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at ht
    simpa using ht.2.1
  have hQ : (A * C⁻¹).IsSymm := by
    have h := congrArg (fun M ↦ C.transpose⁻¹ * M * C⁻¹) hc.1
    simpa [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.mul_assoc] using h
  have hR : (C⁻¹ * D).IsSymm := by
    have h := congrArg (fun M ↦ C⁻¹ * M * C.transpose⁻¹) hr
    simpa [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.mul_assoc] using h
  have hB : B = A * C⁻¹ * D - C⁻¹.transpose := by
    have h := congrArg (fun M ↦ C.transpose⁻¹ * M) hc.2.2
    have hq : C.transpose⁻¹ * A.transpose = A * C⁻¹ := by
      simpa [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv] using hQ
    rw [mul_sub, ← mul_assoc, hq, Matrix.inv_mul_cancel_left_of_invertible,
      mul_one, ← Matrix.transpose_nonsing_inv] at h
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm))
  letI : Invertible (-C) := hC.neg.invertible
  let e := (Matrix.toLinearEquiv' (-C) inferInstance).symm
  have he : LinearMap.toMatrix' e.toLinearMap = -C⁻¹ := by
    change LinearMap.toMatrix' (Matrix.toLin' (⅟(-C))) = -C⁻¹
    simp [Matrix.invOf_eq_nonsing_inv]
  have hi : LinearMap.toMatrix' e.symm.toLinearMap = -C := by
    change LinearMap.toMatrix' (Matrix.toLin' (-C)) = -C
    exact LinearMap.toMatrix'_toLin' _
  refine ⟨(A * C⁻¹).toBilin'.toQuadraticMap, e, (C⁻¹ * D).toBilin'.toQuadraticMap, ?_⟩
  apply Subtype.ext
  rw [symplectic_bruhat_matrix, quadraticPolarMap_matrix F n _ hQ,
    quadraticPolarMap_matrix F n _ hR]
  change g.val = Matrix.fromBlocks
    (-(LinearMap.toMatrix' (Matrix.toLin' (A * C⁻¹))) * LinearMap.toMatrix' e.symm.toLinearMap)
    ((LinearMap.toMatrix' e.toLinearMap).transpose -
      LinearMap.toMatrix' (Matrix.toLin' (A * C⁻¹)) * LinearMap.toMatrix' e.symm.toLinearMap *
        LinearMap.toMatrix' (Matrix.toLin' (C⁻¹ * D)))
    (-(LinearMap.toMatrix' e.symm.toLinearMap))
    (-(LinearMap.toMatrix' e.symm.toLinearMap) * LinearMap.toMatrix' (Matrix.toLin' (C⁻¹ * D)))
  rw [he, hi]
  simp only [LinearMap.toMatrix'_toLin']
  rw [← g.val.fromBlocks_toBlocks]
  change Matrix.fromBlocks A B C D = _
  simp [Matrix.mul_assoc, Matrix.transpose_neg, hB, sub_eq_add_neg, add_comm]

/-- All three parameters of a big-cell word are determined by its symplectic projection. -/
theorem symplectic_bruhat_unique (Q R Q' R' : QuadraticForm F (Fin n → F))
    (e e' : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (h : symplecticQuadraticShear F n Q * symplecticLinearChange F n e *
      symplecticWeyl F n * symplecticQuadraticShear F n R =
      symplecticQuadraticShear F n Q' * symplecticLinearChange F n e' *
      symplecticWeyl F n * symplecticQuadraticShear F n R') :
    Q = Q' ∧ e = e' ∧ R = R' := by
  classical
  have hm := congrArg Subtype.val h
  rw [symplectic_bruhat_matrix, symplectic_bruhat_matrix, Matrix.fromBlocks_inj] at hm
  have hei : e.symm = e'.symm := by
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.toMatrix'.injective (neg_injective hm.2.2.1)
  have he : e = e' := by simpa using congrArg LinearEquiv.symm hei
  subst e'
  let E := LinearMap.toMatrix' e.toLinearMap
  let I := LinearMap.toMatrix' e.symm.toLinearMap
  have hIE : LinearMap.toMatrix' e.symm.toLinearMap * E = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    simp
  have hEI : E * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    simp
  have hp : quadraticPolarMap F n Q = quadraticPolarMap F n Q' := by
    apply LinearMap.toMatrix'.injective
    have hh := congrArg (fun M ↦ M * E) hm.1
    simpa only [Matrix.mul_assoc, hIE, mul_one, neg_mul, neg_inj] using hh
  have hr : quadraticPolarMap F n R = quadraticPolarMap F n R' := by
    apply LinearMap.toMatrix'.injective
    have hh := congrArg (fun M ↦ E * M) hm.2.2.2
    simpa only [neg_mul, mul_neg, ← Matrix.mul_assoc, hEI, one_mul, neg_inj] using hh
  have hform (Q R : QuadraticForm F (Fin n → F))
      (h : quadraticPolarMap F n Q = quadraticPolarMap F n R) : Q = R := by
    ext x
    have hx := congrArg (fun L : (Fin n → F) →ₗ[F] (Fin n → F) ↦ dotProduct (L x) x) h
    simpa [dot_quadraticPolarMap, QuadraticMap.associated_eq_self_apply] using hx
  exact ⟨hform Q Q' hp, rfl, hform R R' hr⟩

variable [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The big-cell normal word uses the previously defined actual lifts. -/
def localIntertwinerBruhatWord (Q : QuadraticForm F (Fin n → F))
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (R : QuadraticForm F (Fin n → F)) :
    LocalIntertwiner F n ψ hψ :=
  localIntertwinerUpper F n ψ hψ Q * localIntertwinerLinearChange F n ψ hψ e *
    localIntertwinerFourier F n ψ hψ * localIntertwinerUpper F n ψ hψ R

/-- Every normal word has invertible lower-left projection block. -/
theorem localIntertwinerBruhatWord_mem_bigCell (Q R : QuadraticForm F (Fin n → F))
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    localIntertwinerBruhatWord F n ψ hψ Q e R ∈ localIntertwinerBigCell F n ψ hψ := by
  change IsUnit ((symplecticQuadraticShear F n Q * symplecticLinearChange F n e *
    symplecticWeyl F n * symplecticQuadraticShear F n R).val.toBlocks₂₁)
  rw [symplectic_bruhat_matrix]
  change IsUnit (-(LinearMap.toMatrix' e.symm.toLinearMap))
  apply IsUnit.neg
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [LinearMap.det_toMatrix']
  exact e.symm.isUnit_det' 

/-- Every actual intertwiner in the big cell is a scalar times a normal word. -/
theorem localIntertwinerBigCell_exists_bruhat (a : LocalIntertwiner F n ψ hψ)
    (ha : a ∈ localIntertwinerBigCell F n ψ hψ) :
    ∃ (c : unitary ℂ) (Q : QuadraticForm F (Fin n → F))
      (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (R : QuadraticForm F (Fin n → F)),
      a = localIntertwinerScalar F n ψ hψ c * localIntertwinerBruhatWord F n ψ hψ Q e R := by
  obtain ⟨Q, e, R, he⟩ := symplectic_bigCell_decomposition F n
    (localIntertwinerProjection F n ψ hψ a) ha
  have hp : localIntertwinerProjection F n ψ hψ a =
      localIntertwinerProjection F n ψ hψ (localIntertwinerBruhatWord F n ψ hψ Q e R) := he
  obtain ⟨c, hc, _⟩ := localIntertwiner_exists_unique_scalar F n ψ hψ _ _ hp
  exact ⟨c, Q, e, R, hc⟩

/-- Scalar and linear parameter are independent of the choice of normal-word expression. -/
theorem localIntertwinerBruhatWord_scalar_unique (c d : unitary ℂ)
    (Q R Q' R' : QuadraticForm F (Fin n → F))
    (e e' : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (h : localIntertwinerScalar F n ψ hψ c * localIntertwinerBruhatWord F n ψ hψ Q e R =
      localIntertwinerScalar F n ψ hψ d * localIntertwinerBruhatWord F n ψ hψ Q' e' R') :
    c = d ∧ e = e' := by
  have hp := congrArg (localIntertwinerProjection F n ψ hψ) h
  simp only [map_mul, localIntertwinerScalar_projection, one_mul] at hp
  change symplecticQuadraticShear F n Q * symplecticLinearChange F n e *
      symplecticWeyl F n * symplecticQuadraticShear F n R =
    symplecticQuadraticShear F n Q' * symplecticLinearChange F n e' *
      symplecticWeyl F n * symplecticQuadraticShear F n R' at hp
  obtain ⟨rfl, rfl, rfl⟩ := symplectic_bruhat_unique F n Q R Q' R' e e' hp
  exact ⟨localIntertwinerScalar_injective F n ψ hψ (mul_right_cancel h), rfl⟩

/-- The inverse Fourier lift is reflection followed by Fourier in the fixed convention. -/
theorem localIntertwinerFourier_inv :
    (localIntertwinerFourier F n ψ hψ)⁻¹ =
      localIntertwinerLinearChange F n ψ hψ (LinearEquiv.neg F) *
        localIntertwinerFourier F n ψ hψ := by
  apply localIntertwinerOperator_injective F ψ hψ n
  simp only [map_inv, map_mul]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro u
  change (ContinuousLinearMap.adjoint (localFourierL2 F n ψ hψ : LocalL2 F n →L[ℂ] LocalL2 F n)) u =
    linearChangeL2 F n (LinearEquiv.neg F) (localFourierL2 F n ψ hψ u)
  rw [localFourierL2_adjoint]
  change (localFourierL2 F n ψ hψ).symm u =
    linearChangeL2 F n (LinearEquiv.neg F) (localFourierL2 F n ψ hψ u)
  exact congrFun (localL2_ext F n
    (T := fun u ↦ (localFourierL2 F n ψ hψ).symm u)
    (S := fun u ↦ linearChangeL2 F n (LinearEquiv.neg F) (localFourierL2 F n ψ hψ u))
    (by fun_prop) (by fun_prop) (fun f ↦ by
      simp only [localFourierL2_symm_apply_test, localFourierL2_apply_test, linearChangeL2_apply_test]
      congr 1
      apply Subtype.ext
      ext x
      simp [localFourierEquiv_symm_apply, linearChange_apply, linearChangeScale_neg])) u

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] (n : ℕ)

/-- An invertible polar matrix gives exactly the existing notion of quadratic datum. -/
theorem exists_quadraticDatum_of_isUnit_polar (Q : QuadraticForm F (Fin n → F))
    (hQ : IsUnit (LinearMap.toMatrix' (quadraticPolarMap F n Q))) :
    ∃ D : LocalQuadraticDatum F n, D.form = Q := by
  classical
  let e := Matrix.toLinearEquiv' (LinearMap.toMatrix' (quadraticPolarMap F n Q)) hQ.invertible
  have he : e.toLinearMap = quadraticPolarMap F n Q := by
    change Matrix.toLin' (LinearMap.toMatrix' _) = _
    exact Matrix.toLin'_toMatrix' _
  refine ⟨⟨Q, e, ?_⟩, rfl⟩
  intro x y
  have hp := congrArg (fun B : LinearMap.BilinForm F (Fin n → F) ↦ B x y)
    (QuadraticMap.two_nsmul_associated F Q)
  change 2 • Q.associated x y = Q (x + y) - Q x - Q y at hp
  have hb : (∑ i, x i * e y i) = Q.associated x y := by
    change dotProduct x (e.toLinearMap y) = _
    rw [he, dotProduct_comm, dot_quadraticPolarMap, QuadraticMap.associated_isSymm]
  rw [hb]
  simp only [two_smul] at hp
  linear_combination -hp

variable [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The big-cell condition for a product makes the intermediate phase nondegenerate. -/
theorem localIntertwinerBruhatWord_mul_datum (Q R Q' R' : QuadraticForm F (Fin n → F))
    (e f : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (h : localIntertwinerBruhatWord F n ψ hψ Q e R *
      localIntertwinerBruhatWord F n ψ hψ Q' f R' ∈ localIntertwinerBigCell F n ψ hψ) :
    ∃ D : LocalQuadraticDatum F n, D.form = (R + Q').comp f.symm.toLinearMap := by
  classical
  let I := LinearMap.toMatrix' e.symm.toLinearMap
  let J := LinearMap.toMatrix' f.symm.toLinearMap
  let P := LinearMap.toMatrix' (quadraticPolarMap F n (R + Q'))
  have hp : P = LinearMap.toMatrix' (quadraticPolarMap F n R) +
      LinearMap.toMatrix' (quadraticPolarMap F n Q') := by
    simp [P, quadraticPolarMap, LinearMap.comp_add]
  have hm : (localIntertwinerProjection F n ψ hψ
      (localIntertwinerBruhatWord F n ψ hψ Q e R *
       localIntertwinerBruhatWord F n ψ hψ Q' f R')).val.toBlocks₂₁ = I * P * J := by
    change ((symplecticQuadraticShear F n Q * symplecticLinearChange F n e *
        symplecticWeyl F n * symplecticQuadraticShear F n R).val *
      (symplecticQuadraticShear F n Q' * symplecticLinearChange F n f *
        symplecticWeyl F n * symplecticQuadraticShear F n R').val).toBlocks₂₁ = _
    rw [symplectic_bruhat_matrix, symplectic_bruhat_matrix, hp]
    simp [I, J, Matrix.fromBlocks_multiply, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, add_comm]
  change IsUnit _ at h
  rw [hm, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_mul, Matrix.det_mul] at h
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2)
  obtain ⟨D, hD⟩ := exists_quadraticDatum_of_isUnit_polar F n (R + Q') hP
  exact ⟨D.congr f.symm, by simp [LocalQuadraticDatum.congr, hD]⟩

set_option maxHeartbeats 1600000 in
/-- Multiplying two normal words gives the exact Gaussian scalar and another normal word. -/
theorem localIntertwinerBruhatWord_mul (Q R Q' R' : QuadraticForm F (Fin n → F))
    (e f : (Fin n → F) ≃ₗ[F] (Fin n → F)) (D : LocalQuadraticDatum F n)
    (hD : D.form = (R + Q').comp f.symm.toLinearMap) :
    let t := e.trans (linearTranspose F n f.symm)
    localIntertwinerBruhatWord F n ψ hψ Q e R *
      localIntertwinerBruhatWord F n ψ hψ Q' f R' =
      localIntertwinerScalar F n ψ hψ (localWeilScalar F n ψ hψ D) *
        localIntertwinerBruhatWord F n ψ hψ (Q + (-D.dualForm).comp t.toLinearMap)
          ((t.trans D.polarEquiv.symm).trans (LinearEquiv.neg F)) (-D.dualForm + R') := by
  let t := e.trans (linearTranspose F n f.symm)
  let N := -D.dualForm
  have halg {G : Type _} [Group G]
      (U : QuadraticForm F (Fin n → F) → G)
      (L : ((Fin n → F) ≃ₗ[F] (Fin n → F)) → G) (W c : G)
      (hadd : ∀ P T, U (P + T) = U P * U T)
      (hlin : ∀ a b, L (a.trans b) = L a * L b)
      (hphase : ∀ a P, L a * U P = U (P.comp a.toLinearMap) * L a)
      (hfourier : W * L f = L (linearTranspose F n f.symm) * W)
      (hinv : W⁻¹ = L (LinearEquiv.neg F) * W)
      (hgauss : W * U D.form * W = c * U N * L D.polarEquiv.symm * W⁻¹ * U N)
      (hcentral : Commute c (U Q * L t)) :
      (U Q * L e * W * U R) * (U Q' * L f * W * U R') =
        c * (U (Q + N.comp t.toLinearMap) *
          L ((t.trans D.polarEquiv.symm).trans (LinearEquiv.neg F)) * W * U (N + R')) := by
    have hmove : U (R + Q') * L f = L f * U D.form := by
      rw [hphase]
      have hh : D.form.comp f.toLinearMap = R + Q' := by
        rw [hD]
        ext x
        simp
      rw [hh]
    have hbase : (U Q * L e * W * U R) * (U Q' * L f * W * U R') =
        U Q * L t * (W * U D.form * W) * U R' := by
      calc
        _ = U Q * L e * W * ((U R * U Q') * L f) * W * U R' := by simp only [mul_assoc]
        _ = U Q * L e * W * (L f * U D.form) * W * U R' := by
          rw [← hadd, hmove]
        _ = U Q * (L e * (W * L f)) * (U D.form * W) * U R' := by simp only [mul_assoc]
        _ = U Q * (L e * (L (linearTranspose F n f.symm) * W)) * (U D.form * W) * U R' := by
          rw [hfourier]
        _ = U Q * (L e * L (linearTranspose F n f.symm)) * (W * U D.form * W) * U R' := by simp only [mul_assoc]
        _ = _ := by rw [← hlin]
    rw [hbase, hgauss]
    change U Q * L t * (c * U N * L D.polarEquiv.symm * W⁻¹ * U N) * U R' = _
    calc
      _ = (U Q * L t * c) * (U N * L D.polarEquiv.symm * W⁻¹ * U N * U R') := by simp only [mul_assoc]
      _ = (c * (U Q * L t)) * (U N * L D.polarEquiv.symm * W⁻¹ * U N * U R') := by
        rw [← hcentral.eq]
      _ = c * (U Q * (L t * U N) * L D.polarEquiv.symm * W⁻¹ * (U N * U R')) := by simp only [mul_assoc]
      _ = c * (U Q * (U (N.comp t.toLinearMap) * L t) * L D.polarEquiv.symm *
          (L (LinearEquiv.neg F) * W) * U (N + R')) := by
        simp only [hphase t N, ← hadd N R', hinv]
      _ = c * ((U Q * U (N.comp t.toLinearMap)) *
          (L t * L D.polarEquiv.symm * L (LinearEquiv.neg F)) * W * U (N + R')) := by simp only [mul_assoc]
      _ = _ := by
        rw [← hadd Q (N.comp t.toLinearMap),
          ← hlin t D.polarEquiv.symm,
          ← hlin (t.trans D.polarEquiv.symm) (LinearEquiv.neg F)]
  let U := localIntertwinerUpper F n ψ hψ
  let L := localIntertwinerLinearChange F n ψ hψ
  let W := localIntertwinerFourier F n ψ hψ
  let c := localIntertwinerScalar F n ψ hψ (localWeilScalar F n ψ hψ D)
  have hadd (P T : QuadraticForm F (Fin n → F)) : U (P + T) = U P * U T :=
    localIntertwinerUpper_add F n ψ hψ P T
  have hlin (a b : (Fin n → F) ≃ₗ[F] (Fin n → F)) : L (a.trans b) = L a * L b :=
    localIntertwinerLinearChange_trans F n ψ hψ a b
  have hphase (a : (Fin n → F) ≃ₗ[F] (Fin n → F)) (P : QuadraticForm F (Fin n → F)) :
      L a * U P = U (P.comp a.toLinearMap) * L a :=
    localIntertwinerLinearChange_upper F n ψ hψ a P
  have hfourier : W * L f = L (linearTranspose F n f.symm) * W :=
    localIntertwinerFourier_linearChange F n ψ hψ f
  have hinv : W⁻¹ = L (LinearEquiv.neg F) * W := localIntertwinerFourier_inv F n ψ hψ
  have hgauss : W * U D.form * W = c * U N * L D.polarEquiv.symm * W⁻¹ * U N :=
    localIntertwinerFourier_quadratic_bruhat F n ψ hψ D
  have hcentral : Commute c (U Q * L t) :=
    localIntertwinerScalar_central F n ψ hψ (localWeilScalar F n ψ hψ D) (U Q * L t)
  exact halg U L W c hadd hlin hphase hfourier hinv hgauss hcentral

variable [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]

/-- Square-index determinant formula in the unitary scalar group, relative to rank n. -/
theorem localWeilScalar_sq_det (D : LocalQuadraticDatum F n) :
    localWeilScalar F n ψ hψ D ^ 2 =
      localWeilScalar F n ψ hψ (standardQuadraticDatum F n) ^ 2 *
        rankOneWeilSquareHom F ψ hψ (LinearEquiv.det D.polarEquiv) := by
  apply Subtype.ext
  change localWeilIndex F n ψ hψ D ^ 2 =
    localWeilIndex F n ψ hψ (standardQuadraticDatum F n) ^ 2 *
      rankOneWeilSquare F ψ hψ (LinearEquiv.det D.polarEquiv)
  rw [localWeilIndex_sq_det, localWeilIndex_sq_det]
  simp [standardQuadraticDatum_polarEquiv, rankOneWeilSquare_one]

/-- The scalar needed to square the Gaussian Bruhat relation with this Fourier sign. -/
theorem localWeilScalar_bruhat_square (D : LocalQuadraticDatum F n) :
    localWeilScalar F n ψ hψ D ^ 2 * rankOneWeilSquareHom F ψ hψ
      (LinearEquiv.det (D.polarEquiv.symm.trans (LinearEquiv.neg F))) =
      (localWeilScalar F n ψ hψ (standardQuadraticDatum F n) ^ 2)⁻¹ := by
  let h := rankOneWeilSquareHom F ψ hψ
  let d := LinearEquiv.det D.polarEquiv
  let z := localWeilScalar F n ψ hψ (standardQuadraticDatum F n)
  have hd : h d ^ 2 = 1 := by
    apply Subtype.ext
    exact rankOneWeilSquare_sq F ψ hψ d
  have hi : (h d)⁻¹ = h d := by
    exact inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hd)
  have hneg : localWeilScalar F n ψ hψ D * localWeilScalar F n ψ hψ D.neg = 1 := by
    apply Subtype.ext
    exact localWeilIndex_mul_neg F n ψ hψ D
  have he : localWeilScalar F n ψ hψ D ^ 2 *
      (z ^ 2 * (h d * h (LinearEquiv.det (LinearEquiv.neg F : (Fin n → F) ≃ₗ[F] _)))) = 1 := by
    have hh := congrArg (fun c : unitary ℂ ↦ c ^ 2) hneg
    rw [mul_pow, localWeilScalar_sq_det F n ψ hψ D.neg] at hh
    simpa [LocalQuadraticDatum.neg, LinearEquiv.det_trans, map_mul, h, d, z,
      mul_comm, mul_left_comm] using hh
  simp only [LinearEquiv.det_trans, LinearEquiv.det_symm, map_mul, map_inv]
  change localWeilScalar F n ψ hψ D ^ 2 *
    (h (LinearEquiv.det (LinearEquiv.neg F : (Fin n → F) ≃ₗ[F] _)) * (h d)⁻¹) = (z ^ 2)⁻¹
  rw [hi]
  apply eq_inv_iff_mul_eq_one.mpr
  simpa only [mul_assoc, mul_comm, mul_left_comm] using he

/-- The squared normal-word scalar, initially defined on the invertible-block region. -/
def localIntertwinerBigCellSquare (a : LocalIntertwiner F n ψ hψ) : unitary ℂ := by
  classical
  exact if ha : a ∈ localIntertwinerBigCell F n ψ hψ then
    let h := localIntertwinerBigCell_exists_bruhat F n ψ hψ a ha
    h.choose ^ 2 * rankOneWeilSquareHom F ψ hψ (LinearEquiv.det h.choose_spec.choose_spec.choose) *
      (localWeilScalar F n ψ hψ (standardQuadraticDatum F n) ^ 2)⁻¹
  else 1

/-- The chosen chart value agrees with every scalar normal-word expression. -/
theorem localIntertwinerBigCellSquare_bruhat (c : unitary ℂ)
    (Q R : QuadraticForm F (Fin n → F)) (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    localIntertwinerBigCellSquare F n ψ hψ
      (localIntertwinerScalar F n ψ hψ c * localIntertwinerBruhatWord F n ψ hψ Q e R) =
      c ^ 2 * rankOneWeilSquareHom F ψ hψ (LinearEquiv.det e) *
        (localWeilScalar F n ψ hψ (standardQuadraticDatum F n) ^ 2)⁻¹ := by
  classical
  let a := localIntertwinerScalar F n ψ hψ c * localIntertwinerBruhatWord F n ψ hψ Q e R
  have ha : a ∈ localIntertwinerBigCell F n ψ hψ := by
    change IsUnit (localIntertwinerProjection F n ψ hψ a).val.toBlocks₂₁
    simp only [a, map_mul, localIntertwinerScalar_projection, one_mul]
    exact localIntertwinerBruhatWord_mem_bigCell F n ψ hψ Q R e
  let h := localIntertwinerBigCell_exists_bruhat F n ψ hψ a ha
  let c₀ := h.choose
  let Q₀ := h.choose_spec.choose
  let e₀ := h.choose_spec.choose_spec.choose
  let R₀ := h.choose_spec.choose_spec.choose_spec.choose
  have hr : a = localIntertwinerScalar F n ψ hψ c₀ *
      localIntertwinerBruhatWord F n ψ hψ Q₀ e₀ R₀ := h.choose_spec.choose_spec.choose_spec.choose_spec
  have hu := localIntertwinerBruhatWord_scalar_unique F n ψ hψ c₀ c Q₀ R₀ Q R e₀ e hr.symm
  change localIntertwinerBigCellSquare F n ψ hψ a = _
  rw [localIntertwinerBigCellSquare, dif_pos ha]
  change c₀ ^ 2 * rankOneWeilSquareHom F ψ hψ (LinearEquiv.det e₀) * _ = _
  rw [hu.1, hu.2]

set_option maxHeartbeats 8000000 in
/-- The squared value is multiplicative whenever all three elements belong to the chart. -/
theorem localIntertwinerBigCellSquare_mul (a b : LocalIntertwiner F n ψ hψ)
    (ha : a ∈ localIntertwinerBigCell F n ψ hψ)
    (hb : b ∈ localIntertwinerBigCell F n ψ hψ)
    (hab : a * b ∈ localIntertwinerBigCell F n ψ hψ) :
    localIntertwinerBigCellSquare F n ψ hψ (a * b) =
      localIntertwinerBigCellSquare F n ψ hψ a * localIntertwinerBigCellSquare F n ψ hψ b := by
  obtain ⟨c, Q, e, R, rfl⟩ := localIntertwinerBigCell_exists_bruhat F n ψ hψ a ha
  obtain ⟨d, Q', f, R', rfl⟩ := localIntertwinerBigCell_exists_bruhat F n ψ hψ b hb
  let w := localIntertwinerBruhatWord F n ψ hψ Q e R
  let v := localIntertwinerBruhatWord F n ψ hψ Q' f R'
  let S := localIntertwinerScalar F n ψ hψ
  have hm : (S c * w) * (S d * v) = S (c * d) * (w * v) := by
    calc
      _ = S c * (w * S d) * v := by simp only [mul_assoc]
      _ = S c * (S d * w) * v := by rw [← (localIntertwinerScalar_central F n ψ hψ d w).eq]
      _ = _ := by rw [map_mul]; simp only [mul_assoc]
  have hwv : w * v ∈ localIntertwinerBigCell F n ψ hψ := by
    change IsUnit (localIntertwinerProjection F n ψ hψ ((S c * w) * (S d * v))).val.toBlocks₂₁ at hab
    rw [hm, map_mul, localIntertwinerScalar_projection, one_mul] at hab
    exact hab
  obtain ⟨D, hD⟩ := localIntertwinerBruhatWord_mul_datum F n ψ hψ Q R Q' R' e f hwv
  let t := e.trans (linearTranspose F n f.symm)
  let k := (t.trans D.polarEquiv.symm).trans (LinearEquiv.neg F)
  let U := Q + (-D.dualForm).comp t.toLinearMap
  let V := -D.dualForm + R'
  let γ := localWeilScalar F n ψ hψ D
  let z := (localWeilScalar F n ψ hψ (standardQuadraticDatum F n) ^ 2)⁻¹
  let h := rankOneWeilSquareHom F ψ hψ
  have hp : (S c * w) * (S d * v) =
      S (c * d * γ) * localIntertwinerBruhatWord F n ψ hψ U k V := by
    rw [hm, localIntertwinerBruhatWord_mul F n ψ hψ Q R Q' R' e f D hD]
    change S (c * d) * (S γ * localIntertwinerBruhatWord F n ψ hψ U k V) = _
    rw [S.map_mul (c * d) γ, mul_assoc]
  have hf : h (LinearEquiv.det (linearTranspose F n f.symm)) = h (LinearEquiv.det f) := by
    rw [linearTranspose_det, LinearEquiv.det_symm, map_inv, map_inv]
    have hh : h (LinearEquiv.det f) ^ 2 = 1 := by
      apply Subtype.ext
      exact rankOneWeilSquare_sq F ψ hψ _
    exact inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hh)
  have hk : h (LinearEquiv.det k) = h (LinearEquiv.det e) * h (LinearEquiv.det f) *
      h (LinearEquiv.det (D.polarEquiv.symm.trans (LinearEquiv.neg F))) := by
    simp only [k, t, LinearEquiv.det_trans, map_mul]
    rw [hf]
    ac_rfl
  have hg : γ ^ 2 * h (LinearEquiv.det (D.polarEquiv.symm.trans (LinearEquiv.neg F))) = z :=
    localWeilScalar_bruhat_square F n ψ hψ D
  change localIntertwinerBigCellSquare F n ψ hψ ((S c * w) * (S d * v)) = _
  rw [hp, localIntertwinerBigCellSquare_bruhat F n ψ hψ (c * d * γ) U V k,
    localIntertwinerBigCellSquare_bruhat F n ψ hψ c Q R e,
    localIntertwinerBigCellSquare_bruhat F n ψ hψ d Q' R' f]
  change (c * d * γ) ^ 2 * h (LinearEquiv.det k) * z =
    (c ^ 2 * h (LinearEquiv.det e) * z) * (d ^ 2 * h (LinearEquiv.det f) * z)
  rw [hk]
  clear_value h γ z
  calc
    _ = c ^ 2 * d ^ 2 * h (LinearEquiv.det e) * h (LinearEquiv.det f) *
        (γ ^ 2 * h (LinearEquiv.det (D.polarEquiv.symm.trans (LinearEquiv.neg F)))) * z := by
      simp only [mul_pow]
      ac_rfl
    _ = _ := by rw [hg]; ac_rfl

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- A character on the original full intertwining group whose scalar restriction is c². -/
theorem exists_localIntertwinerSquareCharacter :
    ∃ χ : LocalIntertwiner F n ψ hψ →* unitary ℂ,
      ∀ c : unitary ℂ, χ (localIntertwinerScalar F n ψ hψ c) = c ^ 2 := by
  letI : MeasurableSpace (Fin 1 → F) := borel _
  letI : BorelSpace (Fin 1 → F) := ⟨rfl⟩
  obtain ⟨χ, hχ⟩ := exists_hom_of_thick_chart (localIntertwinerBigCell F n ψ hψ)
    (localIntertwinerBigCell_thick F n ψ hψ) (localIntertwinerBigCellSquare F n ψ hψ)
    (fun a ha b hb hab ↦ localIntertwinerBigCellSquare_mul F n ψ hψ a b ha hb hab)
  refine ⟨χ, ?_⟩
  intro c
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.refl F _
  let x := localIntertwinerBruhatWord F n ψ hψ 0 e 0
  have hx : x ∈ localIntertwinerBigCell F n ψ hψ :=
    localIntertwinerBruhatWord_mem_bigCell F n ψ hψ 0 0 e
  have hcx : localIntertwinerScalar F n ψ hψ c * x ∈ localIntertwinerBigCell F n ψ hψ := by
    change IsUnit (localIntertwinerProjection F n ψ hψ _).val.toBlocks₂₁
    simp only [map_mul, localIntertwinerScalar_projection, one_mul]
    exact hx
  have hv := localIntertwinerBigCellSquare_bruhat F n ψ hψ (1 : unitary ℂ) 0 0 e
  simp only [map_one, one_mul, one_pow] at hv
  have hc := hχ (localIntertwinerScalar F n ψ hψ c * x) hcx
  rw [map_mul, hχ x hx, hv, localIntertwinerBigCellSquare_bruhat] at hc
  simpa only [e, LinearEquiv.det_refl, map_one, mul_one, one_mul, mul_assoc,
    mul_left_inj] using hc

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The square character on the actual group of unitary intertwining pairs. -/
def localIntertwinerSquareCharacter : LocalIntertwiner F n ψ hψ →* unitary ℂ :=
  (exists_localIntertwinerSquareCharacter F n ψ hψ).choose

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The constructed character has the requested scalar restriction. -/
theorem localIntertwinerSquareCharacter_scalar (c : unitary ℂ) :
    localIntertwinerSquareCharacter F n ψ hψ (localIntertwinerScalar F n ψ hψ c) = c ^ 2 := by
  exact (exists_localIntertwinerSquareCharacter F n ψ hψ).choose_spec c

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- Every scalar in the actual derived subgroup has square one. -/
theorem localIntertwinerDerived_scalar_sq (c : unitary ℂ)
    (hc : localIntertwinerScalar F n ψ hψ c ∈ localIntertwinerDerived F n ψ hψ) :
    c ^ 2 = 1 := by
  have hh := Abelianization.commutator_subset_ker (localIntertwinerSquareCharacter F n ψ hψ) hc
  change localIntertwinerSquareCharacter F n ψ hψ (localIntertwinerScalar F n ψ hψ c) = 1 at hh
  rwa [localIntertwinerSquareCharacter_scalar] at hh

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The actual derived projection kernel contains only the two scalar signs. -/
theorem derivedIntertwinerKernel_eq_one_or_neg_one (a : localIntertwinerDerived F n ψ hψ)
    (ha : derivedIntertwinerProjection F n ψ hψ a = 1) :
    a.val = 1 ∨ a.val = localIntertwinerScalar F n ψ hψ (-1) := by
  obtain ⟨c, hc⟩ := derivedIntertwinerKernel_scalar F n ψ hψ a ha
  have hs := localIntertwinerDerived_scalar_sq F n ψ hψ c (hc ▸ a.property)
  have hh : (c : ℂ) ^ 2 = 1 := congrArg (fun x : unitary ℂ ↦ (x : ℂ)) hs
  rcases sq_eq_one_iff.mp hh with hp | hn
  · have he : c = 1 := Subtype.ext hp
    left
    simpa only [he, map_one] using hc
  · have he : c = -1 := Subtype.ext hn
    right
    simpa only [he, map_one] using hc


set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The scalar restriction determines a unique character on the original intertwining group. -/
theorem localIntertwinerSquareCharacter_unique (χ : LocalIntertwiner F n ψ hψ →* unitary ℂ)
    (hχ : ∀ c : unitary ℂ, χ (localIntertwinerScalar F n ψ hψ c) = c ^ 2) :
    χ = localIntertwinerSquareCharacter F n ψ hψ := by
  apply MonoidHom.ext
  intro a
  obtain ⟨b, hb⟩ := derivedIntertwinerProjection_surjective F n ψ hψ
    (localIntertwinerProjection F n ψ hψ a)
  have hp : localIntertwinerProjection F n ψ hψ a =
      localIntertwinerProjection F n ψ hψ b.val := hb.symm
  let H := (localIntertwiner_exists_unique_scalar F n ψ hψ a b.val hp).exists
  let c : unitary ℂ := H.choose
  have hc : a = localIntertwinerScalar F n ψ hψ c * b.val := H.choose_spec
  have h₁ : χ b.val = 1 := Abelianization.commutator_subset_ker χ b.property
  have h₂ : localIntertwinerSquareCharacter F n ψ hψ b.val = 1 :=
    Abelianization.commutator_subset_ker (localIntertwinerSquareCharacter F n ψ hψ) b.property
  have hleft : χ a = c ^ 2 := by
    calc
      χ a = χ (localIntertwinerScalar F n ψ hψ c * b.val) := congrArg χ hc
      _ = χ (localIntertwinerScalar F n ψ hψ c) * χ b.val := χ.map_mul _ _
      _ = c ^ 2 := by rw [hχ, h₁, mul_one]
  have hright : localIntertwinerSquareCharacter F n ψ hψ a = c ^ 2 := by
    calc
      _ = localIntertwinerSquareCharacter F n ψ hψ (localIntertwinerScalar F n ψ hψ c * b.val) :=
        congrArg (localIntertwinerSquareCharacter F n ψ hψ) hc
      _ = localIntertwinerSquareCharacter F n ψ hψ (localIntertwinerScalar F n ψ hψ c) *
          localIntertwinerSquareCharacter F n ψ hψ b.val :=
        (localIntertwinerSquareCharacter F n ψ hψ).map_mul _ _
      _ = c ^ 2 := by rw [localIntertwinerSquareCharacter_scalar, h₂, mul_one]
  exact hleft.trans hright.symm

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The square character is trivial on every already constructed upper root lift. -/
theorem localIntertwinerSquareCharacter_upper (Q : QuadraticForm F (Fin n → F)) :
    localIntertwinerSquareCharacter F n ψ hψ (localIntertwinerUpper F n ψ hψ Q) = 1 := by
  exact Abelianization.commutator_subset_ker (localIntertwinerSquareCharacter F n ψ hψ)
    (localIntertwinerUpper_mem_derived F n ψ hψ Q)

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The original Gaussian relation in the actual intertwiner abelianization. -/
theorem localIntertwiner_abelianization_gaussian (D : LocalQuadraticDatum F n) :
    Abelianization.of (localIntertwinerScalar F n ψ hψ (localWeilScalar F n ψ hψ D)) *
        Abelianization.of (localIntertwinerLinearChange F n ψ hψ D.polarEquiv.symm) =
      Abelianization.of (localIntertwinerScalar F n ψ hψ
        (localWeilScalar F n ψ hψ (standardQuadraticDatum F n))) := by
  let q : LocalIntertwiner F n ψ hψ →* Abelianization (LocalIntertwiner F n ψ hψ) :=
    Abelianization.of
  have hu (Q : QuadraticForm F (Fin n → F)) : q (localIntertwinerUpper F n ψ hψ Q) = 1 :=
    Abelianization.commutator_subset_ker q (localIntertwinerUpper_mem_derived F n ψ hψ Q)
  have h (E : LocalQuadraticDatum F n) :
      q (localIntertwinerScalar F n ψ hψ (localWeilScalar F n ψ hψ E)) *
        q (localIntertwinerLinearChange F n ψ hψ E.polarEquiv.symm) =
          q (localIntertwinerFourier F n ψ hψ) ^ 3 := by
    have he := congrArg q (localIntertwinerFourier_quadratic_bruhat F n ψ hψ E)
    simp only [map_mul, map_inv, hu, mul_one] at he
    calc
      _ = (q (localIntertwinerScalar F n ψ hψ (localWeilScalar F n ψ hψ E)) *
          q (localIntertwinerLinearChange F n ψ hψ E.polarEquiv.symm) *
          (q (localIntertwinerFourier F n ψ hψ))⁻¹) *
          q (localIntertwinerFourier F n ψ hψ) := by group
      _ = _ := by
        rw [← he]
        simp only [pow_succ, pow_zero, one_mul]
  have hid : localIntertwinerLinearChange F n ψ hψ
      (standardQuadraticDatum F n).polarEquiv.symm = 1 := by
    apply localIntertwinerOperator_injective F ψ hψ n
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    exact linearChangeL2_refl F n u
  have hz := h (standardQuadraticDatum F n)
  rw [hid, map_one, mul_one] at hz
  exact (h D).trans hz.symm

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- Every diagonal Weil-index multiplicative defect is a scalar in the original derived group. -/
theorem localIntertwiner_diagonal_defect_mem_derived (a b : Fin n → Fˣ) :
    localIntertwinerScalar F n ψ hψ
      ((localWeilScalar F n ψ hψ (diagonalQuadraticDatum F n a) *
        localWeilScalar F n ψ hψ (diagonalQuadraticDatum F n b)) /
      (localWeilScalar F n ψ hψ (diagonalQuadraticDatum F n (a * b)) *
        localWeilScalar F n ψ hψ (standardQuadraticDatum F n))) ∈
      localIntertwinerDerived F n ψ hψ := by
  let q : LocalIntertwiner F n ψ hψ →* Abelianization (LocalIntertwiner F n ψ hψ) :=
    Abelianization.of
  let γ (v : Fin n → Fˣ) := localWeilScalar F n ψ hψ (diagonalQuadraticDatum F n v)
  let z := q (localIntertwinerScalar F n ψ hψ (localWeilScalar F n ψ hψ
    (standardQuadraticDatum F n)))
  let g (v : Fin n → Fˣ) := q (localIntertwinerScalar F n ψ hψ (γ v))
  let l (v : Fin n → Fˣ) := q (localIntertwinerLinearChange F n ψ hψ
    (diagonalQuadraticDatum F n v).polarEquiv.symm)
  have hg (v : Fin n → Fˣ) : g v * l v = z :=
    localIntertwiner_abelianization_gaussian F n ψ hψ (diagonalQuadraticDatum F n v)
  have hl : l (a * b) = l a * l b := by
    dsimp only [l]
    rw [← map_mul, ← localIntertwinerLinearChange_trans]
    congr 2
    ext x i
    simp [diagonalQuadraticDatum, LinearEquiv.smulOfUnit, Units.smul_def,
      mul_comm, mul_assoc]
  have he : g a * g b / (g (a * b) * z) = 1 := by
    apply div_eq_one.mpr
    apply mul_right_cancel (b := l a * l b)
    calc
      (g a * g b) * (l a * l b) = (g a * l a) * (g b * l b) := by ac_rfl
      _ = (g (a * b) * l (a * b)) * z := by rw [hg, hg, hg]
      _ = (g (a * b) * z) * (l a * l b) := by rw [hl]; ac_rfl
  change _ ∈ commutator (LocalIntertwiner F n ψ hψ)
  rw [← Abelianization.ker_of]
  change q (localIntertwinerScalar F n ψ hψ _) = 1
  simpa only [map_div, map_mul] using he

/-- A single changed diagonal coordinate has exactly the original rank-one normalized index. -/
theorem localWeilIndex_diagonal_single (i : Fin n) (a : Fˣ) :
    localWeilIndex F n ψ hψ (diagonalQuadraticDatum F n (Function.update 1 i a)) /
        localWeilIndex F n ψ hψ (standardQuadraticDatum F n) =
      normalizedRankOneWeilIndex F ψ hψ a := by
  classical
  have hd : diagonalQuadraticDatum F n 1 = standardQuadraticDatum F n := by
    apply LocalQuadraticDatum.ext_form F
    ext x
    simp [diagonalQuadraticDatum, standardQuadraticDatum, standardLocalQuadraticForm,
      QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
  have hz : localWeilIndex F 1 ψ hψ (standardQuadraticDatum F 1) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_localWeilIndex]; exact one_ne_zero)
  rw [← hd, localWeilIndex_diagonal, localWeilIndex_diagonal, ← Finset.prod_div_distrib]
  calc
    _ = ∏ j : Fin n, if j = i then normalizedRankOneWeilIndex F ψ hψ a else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [normalizedRankOneWeilIndex]
      · simp [hj, hz]
    _ = _ := by simp

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- At positive symplectic rank the negative scalar is in the original actual derived subgroup. -/
theorem localIntertwiner_neg_one_mem_derived (hn : 0 < n) :
    localIntertwinerScalar F n ψ hψ (-1) ∈ localIntertwinerDerived F n ψ hψ := by
  classical
  letI : MeasurableSpace (Fin 1 → F) := borel _
  letI : BorelSpace (Fin 1 → F) := ⟨rfl⟩
  obtain ⟨a, b, hab⟩ := exists_rankOneWeilDefect_neg_one F ψ hψ
  let i : Fin n := ⟨0, hn⟩
  let w (t : Fˣ) : Fin n → Fˣ := Function.update 1 i t
  have hw : w a * w b = w (a * b) := by
    ext j
    by_cases hj : j = i <;> simp [w, hj]
  let γ (t : Fˣ) := localWeilScalar F n ψ hψ (diagonalQuadraticDatum F n (w t))
  let z := localWeilScalar F n ψ hψ (standardQuadraticDatum F n)
  let c : unitary ℂ := (γ a * γ b) / (γ (a * b) * z)
  have hmem : localIntertwinerScalar F n ψ hψ c ∈ localIntertwinerDerived F n ψ hψ := by
    have h := localIntertwiner_diagonal_defect_mem_derived F n ψ hψ (w a) (w b)
    rw [hw] at h
    exact h
  have hz : (z : ℂ) ≠ 0 := norm_ne_zero_iff.mp
    (by change ‖localWeilIndex F n ψ hψ (standardQuadraticDatum F n)‖ ≠ 0
        rw [norm_localWeilIndex]; exact one_ne_zero)
  have hv (t : Fˣ) : (γ t : ℂ) / (z : ℂ) = normalizedRankOneWeilIndex F ψ hψ t :=
    localWeilIndex_diagonal_single F n ψ hψ i t
  have hc : (c : ℂ) = rankOneWeilDefect F ψ hψ a b := by
    rw [rankOneWeilDefect, ← hv a, ← hv b, ← hv (a * b)]
    simp only [c, Unitary.coe_div, Submonoid.coe_mul]
    field_simp
  have hc' : c = -1 := Subtype.ext (hc.trans hab)
  rwa [hc'] at hmem

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The scalars in the original derived subgroup are exactly the two signs at positive rank. -/
theorem localIntertwinerScalar_mem_derived_iff (hn : 0 < n) (c : unitary ℂ) :
    localIntertwinerScalar F n ψ hψ c ∈ localIntertwinerDerived F n ψ hψ ↔
      c = 1 ∨ c = -1 := by
  constructor
  · intro hc
    have hs := localIntertwinerDerived_scalar_sq F n ψ hψ c hc
    have hh : (c : ℂ) ^ 2 = 1 := congrArg (fun z : unitary ℂ ↦ (z : ℂ)) hs
    rcases sq_eq_one_iff.mp hh with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · rw [map_one]
      exact (localIntertwinerDerived F n ψ hψ).one_mem
    · exact localIntertwiner_neg_one_mem_derived F n ψ hψ hn

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The nontrivial central element of the actual covering kernel. -/
def derivedIntertwinerEpsilon (hn : 0 < n) : localIntertwinerDerived F n ψ hψ :=
  ⟨localIntertwinerScalar F n ψ hψ (-1), localIntertwiner_neg_one_mem_derived F n ψ hψ hn⟩

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The negative scalar lies over the identity symplectic matrix. -/
theorem derivedIntertwinerEpsilon_projection (hn : 0 < n) :
    derivedIntertwinerProjection F n ψ hψ (derivedIntertwinerEpsilon F n ψ hψ hn) = 1 := by
  exact localIntertwinerScalar_projection F n ψ hψ (-1)

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The two elements of the covering kernel are distinct. -/
theorem derivedIntertwinerEpsilon_ne_one (hn : 0 < n) :
    derivedIntertwinerEpsilon F n ψ hψ hn ≠ 1 := by
  intro h
  have he : localIntertwinerScalar F n ψ hψ (-1) = localIntertwinerScalar F n ψ hψ 1 := by
    simpa only [derivedIntertwinerEpsilon, Subgroup.coe_one, map_one] using congrArg Subtype.val h
  have hs := localIntertwinerScalar_injective F n ψ hψ he
  have hc := congrArg (fun c : unitary ℂ ↦ (c : ℂ)) hs
  change (-1 : ℂ) = 1 at hc
  norm_num at hc

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The kernel of the original derived projection is exactly its identity and negative scalar. -/
theorem derivedIntertwinerProjection_ker_eq_pair (hn : 0 < n) :
    ((derivedIntertwinerProjection F n ψ hψ).ker : Set (localIntertwinerDerived F n ψ hψ)) =
      {1, derivedIntertwinerEpsilon F n ψ hψ hn} := by
  ext a
  change derivedIntertwinerProjection F n ψ hψ a = 1 ↔
    a ∈ ({1, derivedIntertwinerEpsilon F n ψ hψ hn} : Set _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ha
    rcases derivedIntertwinerKernel_eq_one_or_neg_one F n ψ hψ a ha with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact map_one _
    · exact derivedIntertwinerEpsilon_projection F n ψ hψ hn

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The covering-kernel generator acts as minus the identity on the original full L² space. -/
theorem derivedIntertwinerEpsilon_apply (hn : 0 < n) (u : LocalL2 F n) :
    (derivedIntertwinerOperator F n ψ hψ (derivedIntertwinerEpsilon F n ψ hψ hn) :
      LocalL2 F n →L[ℂ] LocalL2 F n) u = -u := by
  change (-1 : ℂ) • u = -u
  exact neg_one_smul ℂ u

end
end Char2Theta.Dyadic

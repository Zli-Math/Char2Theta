import Char2Theta.Section1.DyadicWeil
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.Quaternion

/-!
# Pfister 型与局部 Weil 指数（§1.3）

本文件承接 `DyadicWeil` 的各向异性极化估计与既定 Weil 指数归一化。
先使用有限域的 Chevalley–Warning 定理控制各向异性二次型的维数，再研究
各向异性型的整数格及剩余型，证明局部维数界、四维 Pfister 指数的平方公式、
`h` 的乘法性及取值约束。给出对角型平方指数公式及线性换元的行列式特征。
另由特征二剩余域上的负 Gauss 和，计算二元整型在系数 4 与 4/ϖ 下的指数，
证明原秩一指数的乘法缺陷确实取到 −1，供实际导出群的非平凡核元使用。
-/

set_option autoImplicit false

namespace Char2Theta.Dyadic
noncomputable section
open scoped BigOperators
open MeasureTheory

/-- An anisotropic quadratic form over a finite field has dimension at most two,
including in characteristic two. -/
theorem finiteField_anisotropic_finrank_le_two {k V : Type*} [Field k] [Finite k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hQ : Q.Anisotropic) : Module.finrank k V ≤ 2 := by
  classical
  letI := Fintype.ofFinite k
  let n := Module.finrank k V
  let b := Module.finBasis k V
  let B := Q.toBilin b
  let p : MvPolynomial (Fin n) k :=
    ∑ i, ∑ j, MvPolynomial.C (B (b i) (b j)) * MvPolynomial.X i * MvPolynomial.X j
  have hp (x : Fin n → k) : MvPolynomial.eval x p = Q (b.equivFun.symm x) := by
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hb : B (b.equivFun.symm x) (b.equivFun.symm x) = Q (b.equivFun.symm x) :=
      congrArg (fun q : QuadraticForm k V ↦ q (b.equivFun.symm x))
        (Q.toQuadraticMap_toBilin b)
    rw [← hb, Module.Basis.equivFun_symm_apply]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdegree : p.totalDegree ≤ 2 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    apply (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans
    simp
  by_contra! hn
  have hdiv := char_dvd_card_solutions (ringChar k)
    (hdegree.trans_lt (by simpa [n] using hn))
  have hz : ∀ x : Fin n → k, MvPolynomial.eval x p = 0 ↔ x = 0 := by
    intro x
    rw [hp]
    constructor
    · intro hx
      apply b.equivFun.symm.injective
      rw [hQ _ hx, map_zero]
    · rintro rfl
      simp
  have hc : Fintype.card {x : Fin n → k // MvPolynomial.eval x p = 0} = 1 := by
    simp_rw [hz]
    simp
  rw [hc] at hdiv
  exact CharP.ringChar_ne_one (Nat.dvd_one.mp hdiv)

/-- A finite field of characteristic two has an anisotropic binary Artin–Schreier form. -/
theorem finiteField_exists_anisotropic_binary_parameter (k : Type*) [Field k] [Finite k]
    [CharP k 2] : ∃ c : k, ∀ t : k, t ^ 2 + t + c ≠ 0 := by
  have hn : ¬ Function.Surjective (fun t : k ↦ t ^ 2 + t) := by
    intro h
    have hi := (Finite.injective_iff_surjective).mpr h
    have he : (0 : k) = 1 := hi (by simp [CharTwo.add_self_eq_zero])
    exact zero_ne_one he
  simp only [Function.Surjective, not_forall, not_exists] at hn
  obtain ⟨c, hc⟩ := hn
  refine ⟨-c, fun t ht ↦ hc t ?_⟩
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using ht)

/-- The binary anisotropic Gauss sum over a field of characteristic two has negative sign. -/
theorem finiteField_anisotropic_binary_gaussSum (k : Type*) [Field k] [Fintype k]
    [CharP k 2] (c : k) (hc : ∀ t : k, t ^ 2 + t + c ≠ 0)
    (χ : AddChar k ℂ) (hχ : χ ≠ 1) :
    (∑ x : k, ∑ y : k, χ (x ^ 2 + x * y + c * y ^ 2)) = -(Fintype.card k : ℂ) := by
  classical
  have hsum : ∑ x : k, χ x = 0 := AddChar.sum_eq_zero_of_ne_one hχ
  have hsq : ∀ f : k → ℂ, (∑ x, f (x ^ 2)) = ∑ x, f x := by
    intro f
    exact (frobeniusEquiv k 2).toEquiv.sum_comp f
  have hz : (∑ x : k, χ (x ^ 2)) = 0 := (hsq χ).trans hsum
  have hnonzero (d : k) (hd : d ≠ 0) :
      (∑ y ∈ Finset.univ.erase (0 : k), χ (y ^ 2 * d)) = -1 := by
    have hh : (∑ y : k, χ (y ^ 2 * d)) = 0 := by
      rw [hsq (fun x ↦ χ (x * d))]
      exact (Equiv.sum_comp (Equiv.mulRight₀ d hd) χ).trans hsum
    have he := Finset.sum_erase_add Finset.univ (fun y : k ↦ χ (y ^ 2 * d))
      (Finset.mem_univ 0)
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, χ.map_zero_eq_one,
      hh, add_eq_zero_iff_eq_neg] using he
  rw [Finset.sum_comm, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (0 : k))]
  have hrow (y : k) (hy : y ≠ 0) :
      (∑ x : k, χ (x ^ 2 + x * y + c * y ^ 2)) =
        ∑ t : k, χ (y ^ 2 * (t ^ 2 + t + c)) := by
    rw [← Equiv.sum_comp (Equiv.mulRight₀ y hy) (fun x : k ↦ χ (x ^ 2 + x * y + c * y ^ 2))]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    change (t * y) ^ 2 + t * y * y + c * y ^ 2 = _
    ring
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), hz]
  rw [Finset.sum_congr rfl (fun y hy ↦ hrow y (Finset.ne_of_mem_erase hy))]
  rw [Finset.sum_comm]
  simp only [hnonzero _ (hc _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg,
    mul_one]

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F]

/-- Integral residue representatives average a compactly supported function exactly. -/
theorem integral_residue_average (n : ℕ) [MeasurableSpace (Fin n → F)]
    [BorelSpace (Fin n → F)] (f : SchwartzBruhat (Fin n → F))
    (φ : (Fin n → Residue F) → ℂ)
    (hf : ∀ u : Fin n → Integers F,
      f.val (integralVector F n u) = φ (fun i ↦ IsLocalRing.residue (Integers F) (u i)))
    (hs : ∀ x ∉ integralLattice F n, f.val x = 0) :
    (Fintype.card (Fin n → Residue F) : ℂ) *
        (∫ x, f.val x ∂latticeFourierHaar F n) =
      ((latticeFourierHaar F n).real (integralLattice F n) : ℂ) * ∑ t, φ t := by
  classical
  let k := Fin n → Residue F
  let μ := latticeFourierHaar F n
  choose l hl using (fun t : Residue F ↦ IsLocalRing.residue_surjective t)
  let v (t : k) : Fin n → F := integralVector F n (fun i ↦ l (t i))
  have hv (t : k) (i : Fin n) : v t i ∈ Integers F := (l (t i)).property
  have hpoint (x : Fin n → F) :
      (∑ t : k, f.val (x + v t)) =
        (integralLattice F n).indicator (fun _ ↦ ∑ t : k, φ t) x := by
    by_cases hx : x ∈ integralLattice F n
    · rw [Set.indicator_of_mem hx]
      let u : Fin n → Integers F := fun i ↦ ⟨x i, hx i⟩
      let z : k := fun i ↦ IsLocalRing.residue (Integers F) (u i)
      have hval (t : k) : f.val (x + v t) = φ (z + t) := by
        have he : x + v t = integralVector F n (u + fun i ↦ l (t i)) := rfl
        rw [he, hf]
        congr 1
        ext i
        change IsLocalRing.residue (Integers F) (u i + l (t i)) = z i + t i
        rw [map_add, hl]
      simp_rw [hval]
      exact Equiv.sum_comp (Equiv.addLeft z) φ
    · rw [Set.indicator_of_notMem hx]
      apply Finset.sum_eq_zero
      intro t _
      apply hs
      intro h
      apply hx
      intro i
      have hi := (Integers F).sub_mem (h i) (hv t i)
      simpa only [Pi.add_apply, add_sub_cancel_right] using hi
  have hi (t : k) : Integrable (fun x ↦ f.val (x + v t)) μ :=
    (schwartzTranslate F n (v t) f).val.continuous.integrable_of_hasCompactSupport
      (schwartzTranslate F n (v t) f).property
  calc
    _ = ∑ t : k, ∫ x, f.val (x + v t) ∂μ := by
      simp only [integral_add_right_eq_self, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rfl
    _ = ∫ x, ∑ t : k, f.val (x + v t) ∂μ :=
      (integral_finsetSum _ (fun t _ ↦ hi t)).symm
    _ = ∫ x, (integralLattice F n).indicator (fun _ ↦ ∑ t : k, φ t) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hpoint x
    _ = _ := by
      rw [integral_indicator_const _ (integralLattice_isCompact F n).isClosed.measurableSet]
      exact Complex.real_smul

/-- Integral parameters whose reduction defines an anisotropic binary form exist. -/
theorem exists_integral_binary_parameter : ∃ c : Integers F,
    (∀ t : Residue F, t ^ 2 + t + IsLocalRing.residue (Integers F) c ≠ 0) ∧
      IsUnit (1 - 4 * c) := by
  obtain ⟨a, ha⟩ := finiteField_exists_anisotropic_binary_parameter (Residue F)
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective a
  refine ⟨c, ha, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  simp only [map_sub, map_one, map_mul, map_ofNat]
  have hfour : (4 : Residue F) = 0 := by
    convert (CharTwo.add_self_eq_zero (2 : Residue F)) using 1; norm_num
  rw [hfour, zero_mul, sub_zero]
  exact one_ne_zero

/-- Completing the square for the binary integral form, in the original coordinates. -/
def binaryNormChange : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) where
  toFun x := ![x 0 + x 1 / 2, x 1 / 2]
  invFun x := ![x 0 - x 1, 2 * x 1]
  left_inv x := by ext i; fin_cases i <;> simp; field_simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

/-- Nondegenerate binary norm data obtained by congruence from the existing diagonal data. -/
def binaryNormDatum (a s : Fˣ) : LocalQuadraticDatum F 2 :=
  (diagonalQuadraticDatum F 2 ![s, -s * a]).congr (binaryNormChange F)

omit [FiniteDimensional ℚ_[2] F] in
/-- The integral polynomial underlying the binary norm datum. -/
theorem binaryNormDatum_form (a s : Fˣ) (x : Fin 2 → F) :
    (binaryNormDatum F a s).form x =
      (s : F) * (x 0 ^ 2 + x 0 * x 1 + ((1 - (a : F)) / 4) * x 1 ^ 2) := by
  simp [binaryNormDatum, LocalQuadraticDatum.congr, diagonalQuadraticDatum,
    QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, binaryNormChange,
    smul_eq_mul]
  ring

omit [FiniteDimensional ℚ_[2] F] in
/-- The inverse polar matrix gives the dual binary polynomial, including its factor four. -/
theorem binaryNormDatum_dualForm (a s : Fˣ) (x : Fin 2 → F) :
    (binaryNormDatum F a s).dualForm x =
      (((a : F) - 1) * x 0 ^ 2 + 4 * x 0 * x 1 - 4 * x 1 ^ 2) / ((s : F) * (a : F)) := by
  have ht : (linearTranspose F 2 (binaryNormChange F)).symm x =
      ![x 0, 2 * x 1 - x 0] := by
    apply (linearTranspose F 2 (binaryNormChange F)).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    apply dotProduct_eq
    intro y
    rw [dot_linearTranspose_left]
    simp [dotProduct, Fin.sum_univ_two, binaryNormChange]
    ring
  rw [binaryNormDatum, LocalQuadraticDatum.congr_dualForm]
  change (diagonalQuadraticDatum F 2 ![s, -s * a]).dualForm
    ((linearTranspose F 2 (binaryNormChange F)).symm x) = _
  rw [ht]
  simp [LocalQuadraticDatum.dualForm, diagonalQuadraticDatum,
    QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, smul_eq_mul,
    LinearEquiv.smulOfUnit, Units.smul_def]
  field_simp
  ring

/-- The norm-one vector ball is the integer lattice. -/
theorem integralLattice_mem_iff_norm (n : ℕ) (x : Fin n → F) :
    x ∈ integralLattice F n ↔ ‖x‖ ≤ 1 := by
  change (∀ i, x i ∈ (Integers F : Set F)) ↔ ‖x‖ ≤ 1
  simp only [integers_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).symm

/-- The conductor induces a nontrivial residue character at depth one. -/
theorem exists_residue_character (π : Uniformizer (Integers F))
    (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ) :
    ∃ χ : AddChar (Residue F) ℂ, χ ≠ 1 ∧ ∀ z : Integers F,
      χ (IsLocalRing.residue (Integers F) z) = (ψ (4 / (π.val : F) * (z : F)) : ℂ) := by
  let O := Integers F
  have hπ : (π.val : F) ≠ 0 := Subtype.coe_ne_coe.mpr π.property.ne_zero
  let f : AddChar O ℂ :=
    { toFun := fun z ↦ (ψ (4 / (π.val : F) * (z : F)) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro x y
        simp [mul_add, ψ.map_add_eq_mul] }
  have hk : (IsLocalRing.maximalIdeal O).toAddSubgroup ≤ f.toAddMonoidHom.ker := by
    intro z hz
    rw [π.property.maximalIdeal_eq] at hz
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
    change (ψ (4 / (π.val : F) * ((π.val * w : O) : F)) : ℂ) = 1
    have he : 4 / (π.val : F) * ((π.val * w : O) : F) = 4 * (w : F) := by
      change 4 / (π.val : F) * ((π.val : F) * (w : F)) = _
      field_simp
    rw [he, trivial_on_four O.toSubring ψ hψ w]
    rfl
  let χ : AddChar (Residue F) ℂ := AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift (IsLocalRing.maximalIdeal O).toAddSubgroup f.toAddMonoidHom hk)
  have he (z : O) : χ (IsLocalRing.residue O z) = (ψ (4 / (π.val : F) * (z : F)) : ℂ) := rfl
  refine ⟨χ, ?_, he⟩
  intro hχ
  have ht (z : O) : ψ (4 / (π.val : F) * (z : F)) = 1 := by
    apply Units.val_injective
    rw [← he, hχ]
    rfl
  obtain ⟨z, hz⟩ := (conductor_mem_iff O.toSubring ψ hψ (4 / (π.val : F))).mp ht
  have hinv : π.val * z = 1 := by
    apply Subtype.ext
    change (π.val : F) * (z : F) = 1
    field_simp at hz
    exact hz.symm
  exact π.property.not_isUnit (isUnit_iff_exists_inv.mpr ⟨z, hinv⟩)

/-- The Fourier transform of the zero lattice delta with the fixed self-dual measure. -/
theorem localFourier_delta_zero (n : ℕ) [MeasurableSpace (Fin n → F)]
    [BorelSpace (Fin n → F)] (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ) (x : Fin n → F) :
    (localFourierOperator F n ψ hψ (latticeFourierHaar F n) (latticeDelta F n 0).val).val x =
      (latticeFourierScale F n : ℂ) * (integralLattice F n).indicator (fun _ ↦ 1) x := by
  change localFourierIntegral F n ψ hψ (latticeFourierHaar F n)
    (latticeDelta F n 0).val x = _
  by_cases hx : x ∈ integralLattice F n
  · rw [Set.indicator_of_mem hx, mul_one]
    let u : Fin n → Integers F := fun i ↦ ⟨x i, hx i⟩
    have hz : reduceVector F n 0 = 0 := by ext i; simp [reduceVector]
    have h := localFourierIntegral_delta F n ψ hψ (latticeFourierHaar F n) 0 u
    rw [show integralVector F n u = x by rfl] at h
    simpa [hz, latticeFourierHaar_coset, fourierPairingChar] using h
  · rw [localFourierIntegral_eq_zero F n ψ hψ _ (latticeDelta F n 0) x hx,
      Set.indicator_of_notMem hx, mul_zero]

/-- A dual phase trivial on twice the integer lattice makes the integer cutoff exact. -/
theorem localGaussianIntegral_eq_integral_lattice (n : ℕ) [MeasurableSpace (Fin n → F)]
    [BorelSpace (Fin n → F)] (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ) (D : LocalQuadraticDatum F n)
    (hD : ∀ u : Fin n → Integers F, ψ (D.dualForm (fun i ↦ 2 * (u i : F))) = 1) :
    localGaussianIntegral F n ψ hψ D =
      ∫ x in integralLattice F n, (ψ (D.form x) : ℂ) ∂latticeFourierHaar F n := by
  let μ := latticeFourierHaar F n
  let δ := (latticeDelta F n 0).val
  let s : ℂ := latticeFourierScale F n
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (latticeFourierScale_pos F n).ne'
  have hleft : gaussianFunctional F n ψ D.form
      (localFourierOperator F n ψ hψ μ δ) =
        s * ∫ x in integralLattice F n, (ψ (D.form x) : ℂ) ∂μ := by
    unfold gaussianFunctional
    dsimp only [μ, δ]
    simp_rw [localFourier_delta_zero]
    rw [← integral_const_mul, ← integral_indicator
      (integralLattice_isCompact F n).isClosed.measurableSet]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ integralLattice F n <;> simp [hx, mul_comm, s]
  have hright : gaussianFunctional F n ψ (-D.dualForm) δ = s := by
    unfold gaussianFunctional
    have hp : (fun x ↦ (ψ ((-D.dualForm) x) : ℂ) * δ.val x) = δ.val := by
      funext x
      rw [show δ.val x = (multipleLattice F n 2).indicator (fun _ ↦ 1) x from
        congrFun (latticeDelta_zero_indicator F n) x]
      by_cases hx : x ∈ multipleLattice F n 2
      · rw [Set.indicator_of_mem hx, mul_one]
        choose u hu using hx
        have he : x = (fun i ↦ 2 * (u i : F)) := (funext hu).symm
        rw [he]
        simp only [QuadraticMap.neg_apply, ψ.map_neg_eq_inv, hD, inv_one, Units.val_one]
      · simp [hx]
    rw [hp, show (δ.val : (Fin n → F) → ℂ) = (multipleLattice F n 2).indicator (fun _ ↦ 1)
      from latticeDelta_zero_indicator F n]
    rw [integral_indicator_const _ (multipleLattice_isCompact F n 2).isClosed.measurableSet]
    simp [s, Measure.real, ENNReal.toReal_ofReal (latticeFourierScale_pos F n).le,
      Complex.real_smul]
  have h := gaussian_fourier_duality F n ψ hψ D δ
  rw [hleft, hright] at h
  exact (mul_left_cancel₀ hs (by simpa only [mul_comm] using h)).symm

omit [FiniteDimensional ℚ_[2] F] in
/-- Integral inverse scaling makes the dual binary phase trivial on twice the lattice. -/
theorem binaryNormDatum_dual_multiple_four (c : Integers F) (a : (Integers F)ˣ)
    (ha : (a : Integers F) = 1 - 4 * c) (s : Fˣ) (u : Integers F)
    (hs : (s : F) * (u : F) = 4) (x : Fin 2 → Integers F) :
    ∃ z : Integers F,
      (binaryNormDatum F (Units.map (Integers F).val.toMonoidHom a) s).dualForm
        (fun i ↦ 2 * (x i : F)) = 4 * (z : F) := by
  let aF := Units.map (Integers F).val.toMonoidHom a
  let z : Integers F := u * (a⁻¹ : (Integers F)ˣ) *
    (-c * x 0 ^ 2 + x 0 * x 1 - x 1 ^ 2)
  refine ⟨z, ?_⟩
  rw [binaryNormDatum_dualForm]
  have haF : (aF : F) = 1 - 4 * (c : F) := by
    change (Integers F).val (a : Integers F) = _
    rw [ha, map_sub, map_one, map_mul, map_ofNat]
    rfl
  have hsi : (s : F)⁻¹ = (u : F) / 4 := by
    apply (eq_div_iff (by norm_num : (4 : F) ≠ 0)).mpr
    calc
      (s : F)⁻¹ * 4 = (s : F)⁻¹ * ((s : F) * (u : F)) := by rw [hs]
      _ = (u : F) := by simp
  change (((aF : F) - 1) * (2 * (x 0 : F)) ^ 2 +
    4 * (2 * (x 0 : F)) * (2 * (x 1 : F)) - 4 * (2 * (x 1 : F)) ^ 2) /
      ((s : F) * (aF : F)) = 4 * (z : F)
  have hz : (z : F) = (u : F) * (↑aF⁻¹ : F) *
      (-(c : F) * (x 0 : F) ^ 2 + (x 0 : F) * (x 1 : F) - (x 1 : F) ^ 2) := by
    dsimp only [z]
    push_cast
    rw [← Units.val_inv_eq_inv_val]
    rfl
  rw [hz, div_eq_mul_inv, mul_inv_rev, hsi, Units.val_inv_eq_inv_val, haF]
  ring

/-- The integral binary form scaled by four has Weil index one. -/
theorem localWeilIndex_binaryNorm_four [MeasurableSpace (Fin 2 → F)]
    [BorelSpace (Fin 2 → F)] (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ)
    (c : Integers F) (a : (Integers F)ˣ) (ha : (a : Integers F) = 1 - 4 * c) :
    localWeilIndex F 2 ψ hψ
      (binaryNormDatum F (Units.map (Integers F).val.toMonoidHom a)
        (Units.mk0 4 (by norm_num))) = 1 := by
  let aF := Units.map (Integers F).val.toMonoidHom a
  let s : Fˣ := Units.mk0 4 (by norm_num)
  let D := binaryNormDatum F aF s
  have haF : (aF : F) = 1 - 4 * (c : F) := by
    change (Integers F).val (a : Integers F) = _
    rw [ha, map_sub, map_one, map_mul, map_ofNat]
    rfl
  have hd (x : Fin 2 → Integers F) : ψ (D.dualForm (fun i ↦ 2 * (x i : F))) = 1 := by
    obtain ⟨z, hz⟩ := binaryNormDatum_dual_multiple_four F c a ha s 1 (by simp [s]) x
    change ψ ((binaryNormDatum F aF s).dualForm _) = 1
    rw [hz]
    exact trivial_on_four (Integers F).toSubring ψ hψ z
  have hG : localGaussianIntegral F 2 ψ hψ D =
      ((latticeFourierHaar F 2).real (integralLattice F 2) : ℂ) := by
    rw [localGaussianIntegral_eq_integral_lattice F 2 ψ hψ D hd]
    have hp (x : Fin 2 → F) (hx : x ∈ integralLattice F 2) : (ψ (D.form x) : ℂ) = 1 := by
      let u : Fin 2 → Integers F := fun i ↦ ⟨x i, hx i⟩
      let z : Integers F := u 0 ^ 2 + u 0 * u 1 + c * u 1 ^ 2
      have he : D.form x = 4 * (z : F) := by
        rw [binaryNormDatum_form, haF]
        simp only [s, Units.val_mk0]
        dsimp [z, u]
        ring
      rw [he, trivial_on_four (Integers F).toSubring ψ hψ z]
      rfl
    rw [setIntegral_congr_fun (integralLattice_isCompact F 2).isClosed.measurableSet hp]
    simp [Complex.real_smul]
  have hv : 0 < (latticeFourierHaar F 2).real (integralLattice F 2) := by
    rw [latticeFourierHaar_real_integralLattice]
    exact Real.sqrt_pos.mpr (by exact_mod_cast latticeLabelCard_pos F 2)
  rw [localWeilIndex_eq_div_norm, hG, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
  exact div_self (Complex.ofReal_ne_zero.mpr hv.ne')

/-- Dividing the integral norm form by a uniformizer changes its Weil index to minus one. -/
theorem localWeilIndex_binaryNorm_uniformizer [MeasurableSpace (Fin 2 → F)]
    [BorelSpace (Fin 2 → F)] (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ)
    (c : Integers F) (hc : ∀ t : Residue F,
      t ^ 2 + t + IsLocalRing.residue (Integers F) c ≠ 0)
    (a : (Integers F)ˣ) (ha : (a : Integers F) = 1 - 4 * c)
    (π : Uniformizer (Integers F)) :
    localWeilIndex F 2 ψ hψ
      (binaryNormDatum F (Units.map (Integers F).val.toMonoidHom a)
        (Units.mk0 4 (by norm_num) * (Units.mk0 (π.val : F)
          (Subtype.coe_ne_coe.mpr π.property.ne_zero))⁻¹)) = -1 := by
  classical
  let aF := Units.map (Integers F).val.toMonoidHom a
  let p : Fˣ := Units.mk0 (π.val : F) (Subtype.coe_ne_coe.mpr π.property.ne_zero)
  let s : Fˣ := Units.mk0 4 (by norm_num) * p⁻¹
  let D := binaryNormDatum F aF s
  let μ := latticeFourierHaar F 2
  let v := μ.real (integralLattice F 2)
  let q : ℝ := Fintype.card (Residue F)
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos (α := Residue F)
  have hv : 0 < v := by
    rw [show v = (latticeFourierHaar F 2).real (integralLattice F 2) from rfl,
      latticeFourierHaar_real_integralLattice]
    exact Real.sqrt_pos.mpr (by exact_mod_cast latticeLabelCard_pos F 2)
  have haF : (aF : F) = 1 - 4 * (c : F) := by
    change (Integers F).val (a : Integers F) = _
    rw [ha, map_sub, map_one, map_mul, map_ofNat]
    rfl
  have hs : (s : F) = 4 / (π.val : F) := by simp [s, p, div_eq_mul_inv]
  have hd (x : Fin 2 → Integers F) : ψ (D.dualForm (fun i ↦ 2 * (x i : F))) = 1 := by
    obtain ⟨z, hz⟩ := binaryNormDatum_dual_multiple_four F c a ha s π.val
      (by rw [hs]; exact div_mul_cancel₀ _ p.ne_zero) x
    change ψ ((binaryNormDatum F aF s).dualForm _) = 1
    rw [hz]
    exact trivial_on_four (Integers F).toSubring ψ hψ z
  obtain ⟨χ, hχ, hχval⟩ := exists_residue_character F π ψ hψ
  let φ (t : Fin 2 → Residue F) :=
    χ (t 0 ^ 2 + t 0 * t 1 + IsLocalRing.residue (Integers F) c * t 1 ^ 2)
  let f := quadraticPhase F 2 ψ hψ D.form (gaussianCutoff F 2 1 zero_lt_one)
  have hf (u : Fin 2 → Integers F) : f.val (integralVector F 2 u) =
      φ (fun i ↦ IsLocalRing.residue (Integers F) (u i)) := by
    have hi : ‖integralVector F 2 u‖ ≤ 1 :=
      (integralLattice_mem_iff_norm F 2 _).mp (fun i ↦ (u i).property)
    change (quadraticPhase F 2 ψ hψ D.form (gaussianCutoff F 2 1 zero_lt_one)).val _ = _
    rw [quadraticPhase_apply, gaussianCutoff_apply, if_pos hi, mul_one]
    let z : Integers F := u 0 ^ 2 + u 0 * u 1 + c * u 1 ^ 2
    have he : D.form (integralVector F 2 u) = 4 / (π.val : F) * (z : F) := by
      rw [binaryNormDatum_form, haF, hs]
      dsimp [integralVector, z]
      ring
    rw [he, ← hχval]
    dsimp [φ, z]
    congr 1
  have hzero (x : Fin 2 → F) (hx : x ∉ integralLattice F 2) : f.val x = 0 := by
    have hi : ¬ ‖x‖ ≤ 1 := fun h ↦ hx ((integralLattice_mem_iff_norm F 2 x).mpr h)
    simp [f, quadraticPhase_apply, gaussianCutoff_apply, hi]
  have hsum : (∑ t : Fin 2 → Residue F, φ t) = -(q : ℂ) := by
    calc
      _ = ∑ t : Residue F × Residue F,
          χ (t.1 ^ 2 + t.1 * t.2 + IsLocalRing.residue (Integers F) c * t.2 ^ 2) := by
        exact Fintype.sum_equiv (finTwoArrowEquiv (Residue F)) _ _ (fun t ↦ rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simpa [q] using finiteField_anisotropic_binary_gaussSum (Residue F)
          (IsLocalRing.residue (Integers F) c) hc χ hχ
  have hint : (∫ x, f.val x ∂μ) = localGaussianIntegral F 2 ψ hψ D := by
    change gaussianTruncation F 2 ψ D.form 1 zero_lt_one = _
    rw [gaussianTruncation_eq_setIntegral]
    have hb : Metric.closedBall (0 : Fin 2 → F) 1 = integralLattice F 2 := by
      ext x
      rw [integralLattice_mem_iff_norm]
      simp
    rw [hb, localGaussianIntegral_eq_integral_lattice F 2 ψ hψ D hd]
  have hav := integral_residue_average F 2 f φ hf hzero
  rw [hint, hsum] at hav
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hG : localGaussianIntegral F 2 ψ hψ D = -((v / q : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
    calc
      (q : ℂ) ^ 2 * localGaussianIntegral F 2 ψ hψ D = (v : ℂ) * (-(q : ℂ)) := by
        simpa [q, v, μ, Fintype.card_fun] using hav
      _ = _ := by rw [Complex.ofReal_div]; field_simp
  have hvq : 0 < v / q := div_pos hv hq
  change localWeilIndex F 2 ψ hψ D = -1
  rw [localWeilIndex_eq_div_norm, hG, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hvq]
  rw [neg_div, div_self (Complex.ofReal_ne_zero.mpr hvq.ne')]

/-- The existing normalized rank-one Weil index has a genuinely negative multiplicative defect. -/
theorem exists_rankOneWeilDefect_neg_one [MeasurableSpace (Fin 1 → F)]
    [BorelSpace (Fin 1 → F)] (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ) :
    ∃ a b : Fˣ, rankOneWeilDefect F ψ hψ a b = -1 := by
  letI : MeasurableSpace (Fin 2 → F) := borel _
  letI : BorelSpace (Fin 2 → F) := ⟨rfl⟩
  obtain ⟨c, hc, ⟨a, ha⟩⟩ := exists_integral_binary_parameter F
  obtain ⟨π⟩ := uniformizerNonempty F
  let aF := Units.map (Integers F).val.toMonoidHom a
  let p : Fˣ := Units.mk0 (π.val : F) (Subtype.coe_ne_coe.mpr π.property.ne_zero)
  let u : Fˣ := Units.mk0 2 (by norm_num)
  let s : Fˣ := Units.mk0 4 (by norm_num)
  let g (b : Fˣ) := localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 b)
  have hn (b : Fˣ) : g b ≠ 0 := norm_ne_zero_iff.mp
    (by rw [show ‖g b‖ = 1 from norm_localWeilIndex F 1 ψ hψ _]; exact one_ne_zero)
  have hm (b : Fˣ) : g b * g (-b) = 1 := by
    dsimp [g]
    rw [localWeilIndex_scalar_neg, Complex.mul_conj', norm_localWeilIndex]
    norm_num
  have hbin (b : Fˣ) : localWeilIndex F 2 ψ hψ (binaryNormDatum F aF b) =
      g b * g (-b * aF) := by
    rw [binaryNormDatum, localWeilIndex_congr, localWeilIndex_diagonal]
    simp [Fin.prod_univ_two, g]
  have hs : s = u ^ 2 := by ext; norm_num [s, u]
  have h4 (b : Fˣ) : g (s * b) = g b := by
    rw [hs, mul_comm]
    exact localWeilIndex_scalar_mul_sq F 1 ψ hψ b u
  have hp (b : Fˣ) : g ((s * p⁻¹) * b) = g (p * b) := by
    have he : (s * p⁻¹) * b = (p * b) * (u * p⁻¹) ^ 2 := by
      apply Units.ext
      simp [s, u]
      field_simp
      ring
    rw [he]
    exact localWeilIndex_scalar_mul_sq F 1 ψ hψ (p * b) (u * p⁻¹)
  have h₁ := localWeilIndex_binaryNorm_four F ψ hψ c a ha
  change localWeilIndex F 2 ψ hψ (binaryNormDatum F aF s) = 1 at h₁
  rw [hbin, show -s * aF = s * (-aF) by simp, h4, show g s = g 1 by
    simpa only [mul_one] using h4 1] at h₁
  have h₂ := localWeilIndex_binaryNorm_uniformizer F ψ hψ c hc a ha π
  change localWeilIndex F 2 ψ hψ (binaryNormDatum F aF (s * p⁻¹)) = -1 at h₂
  rw [hbin, show -(s * p⁻¹) * aF = (s * p⁻¹) * (-aF) by simp,
    hp, show g (s * p⁻¹) = g p by simpa only [mul_one] using hp 1] at h₂
  have haG : g aF = g 1 := mul_right_cancel₀ (hn (-aF)) ((hm aF).trans h₁.symm)
  have hpG : g p = -g (aF * p) := by
    apply mul_right_cancel₀ (hn (-(aF * p)))
    calc
      g p * g (-(aF * p)) = -1 := by simpa only [mul_neg, mul_comm p aF] using h₂
      _ = (-g (aF * p)) * g (-(aF * p)) := by rw [neg_mul, hm]
  refine ⟨aF, p, ?_⟩
  simp only [rankOneWeilDefect, normalizedRankOneWeilIndex,
    ← scalarQuadraticDatum_one F 1]
  change (g aF / g 1) * (g p / g 1) / (g (aF * p) / g 1) = -1
  rw [haG, hpG]
  field_simp [hn]

/-- Integral elements have norm at most one in the compatible local-field norm. -/
theorem integers_norm_le_one (a : Integers F) : ‖(a : F)‖ ≤ 1 := by
  have ha : (a : F) ∈ (Integers F : Set F) := a.property
  rw [integers_eq_closedBall] at ha
  simpa using ha

/-- The value unit ball of an anisotropic quadratic form, as an actual integer submodule. -/
def anisotropicIntegerLattice (n : ℕ) (Q : QuadraticForm F (Fin n → F))
    (hQ : Q.Anisotropic) : Submodule (Integers F) (Fin n → F) where
  carrier := {x | ‖Q x‖ ≤ 1}
  zero_mem' := by simp
  add_mem' hx hy := (anisotropic_norm_add_le_max F Q hQ _ _).trans (max_le hx hy)
  smul_mem' a x hx := by
    change ‖Q ((a : F) • x)‖ ≤ 1
    rw [Q.map_smul, smul_eq_mul, norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (integers_norm_le_one F a) (norm_nonneg _)
      (integers_norm_le_one F a)) (norm_nonneg _) hx

/-- The value unit ball is finite and spans the original vector space over `F`. -/
theorem anisotropicIntegerLattice_isLattice (n : ℕ)
    (Q : QuadraticForm F (Fin n → F)) (hQ : Q.Anisotropic) :
    Submodule.IsLattice F (anisotropicIntegerLattice F n Q hQ) := by
  classical
  let L := anisotropicIntegerLattice F n Q hQ
  let e := Pi.basisFun F (Fin n)
  have hsmall (i : Fin n) : ∃ c : Fˣ, ‖Q ((c : F) • e i)‖ ≤ 1 := by
    let r := ‖Q (e i)‖ + 1
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt ℚ_[2] (lt_min zero_lt_one (inv_pos.mpr hr))
    let a := algebraMap ℚ_[2] F c
    have ha : ‖a‖ = ‖c‖ := norm_algebraMap' F c
    have ha0 : a ≠ 0 := norm_pos_iff.mp (ha ▸ hc0)
    have ha1 : ‖a‖ ≤ 1 := (ha ▸ (lt_min_iff.mp hc).1).le
    have ham : ‖a‖ * ‖Q (e i)‖ ≤ 1 := by
      have h := (lt_div_iff₀ hr).mp
        (show ‖c‖ < 1 / r by simpa only [one_div] using (lt_min_iff.mp hc).2)
      rw [← ha] at h
      dsimp [r] at h
      nlinarith [norm_nonneg a]
    refine ⟨Units.mk0 a ha0, ?_⟩
    rw [Q.map_smul]
    change ‖(a * a) * Q (e i)‖ ≤ 1
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_one₀ ha1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ham
  choose c hc using hsmall
  let b := e.unitsSMul c
  have hb (i : Fin n) : ‖Q (b i)‖ ≤ 1 := by
    simpa only [b, Module.Basis.unitsSMul_apply, Units.smul_def] using hc i
  have hp (x : L) (i : Fin n) : QuadraticMap.polar Q x.val (b i) ∈ Integers F := by
    change QuadraticMap.polar Q x.val (b i) ∈ (Integers F : Set F)
    rw [integers_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
    change ‖QuadraticMap.polar Q x.val (b i)‖ ≤ 1
    have h := anisotropic_polar_norm_sq_le F Q hQ x.val (b i)
    have hx : ‖Q x.val‖ ≤ 1 := x.property
    have hprod := mul_le_one₀ hx (norm_nonneg _) (hb i)
    nlinarith [norm_nonneg (QuadraticMap.polar Q x.val (b i))]
  let j : L →ₗ[Integers F] (Fin n → Integers F) :=
    { toFun := fun x i ↦ ⟨QuadraticMap.polar Q x.val (b i), hp x i⟩
      map_add' := by
        intro x y
        ext i
        exact Q.polar_add_left _ _ _
      map_smul' := by
        intro a x
        ext i
        exact Q.polar_smul_left (a : F) _ _ }
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro x hx
    apply Subtype.ext
    apply hQ
    have hz : Q.polarBilin x.val = 0 := by
      apply b.ext
      intro i
      exact congrArg (fun y : Fin n → Integers F ↦ (y i : F)) hx
    have h := congrArg (fun f : (Fin n → F) →ₗ[F] F ↦ f x.val) hz
    change QuadraticMap.polar Q x.val x.val = 0 at h
    rw [Q.polar_self] at h
    simpa only [two_smul, add_self_eq_zero] using h
  haveI : Module.Finite (Integers F) L := Module.Finite.of_injective j hj
  refine ⟨Module.Finite.iff_fg.mp inferInstance, ?_⟩
  rw [eq_top_iff, ← b.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact hb i

/-- Reduction kills precisely those integral elements whose norm is strictly less than one. -/
theorem residue_eq_zero_iff_norm_lt_one (x : Integers F) :
    IsLocalRing.residue (Integers F) x = 0 ↔ ‖(x : F)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  change ¬IsUnit x ↔ ‖(x : F)‖ < 1
  constructor
  · intro hx
    by_contra! hn
    have hn1 : ‖(x : F)‖ = 1 := le_antisymm (integers_norm_le_one F x) hn
    have hn0 : (x : F) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn1]; exact one_ne_zero)
    have hi : (x : F)⁻¹ ∈ (Integers F : Set F) := by
      rw [integers_eq_closedBall, Metric.mem_closedBall, dist_zero_right, norm_inv, hn1]
      norm_num
    apply hx
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : F)⁻¹, hi⟩, ?_⟩
    apply Subtype.ext
    exact mul_inv_cancel₀ hn0
  · rintro hx ⟨u, rfl⟩
    have hi := integers_norm_le_one F (u⁻¹).val
    have he : ‖(u.val : F)‖ * ‖((u⁻¹).val : F)‖ = 1 := by
      rw [← norm_mul]
      have hh : (u.val : F) * ((u⁻¹).val : F) = 1 :=
        congrArg (fun z : Integers F ↦ (z : F)) u.val_inv
      rw [hh, norm_one]
    nlinarith [norm_nonneg (u.val : F)]

/-- Every element of the maximal ideal has norm at most the norm of a uniformizer. -/
theorem norm_le_uniformizer_of_lt_one (π : Uniformizer (Integers F))
    (x : F) (hx : ‖x‖ < 1) : ‖x‖ ≤ ‖(π.val : F)‖ := by
  have hi : x ∈ (Integers F : Set F) := by
    rw [integers_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
    exact hx.le
  let y : Integers F := ⟨x, hi⟩
  have hz := (residue_eq_zero_iff_norm_lt_one F y).mpr hx
  rw [IsLocalRing.residue_eq_zero_iff, π.property.maximalIdeal_eq,
    Ideal.mem_span_singleton] at hz
  obtain ⟨z, hz⟩ := hz
  have he : (π.val : F) * (z : F) = x :=
    congrArg (fun a : Integers F ↦ (a : F)) hz.symm
  rw [← he, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (integers_norm_le_one F z)

/-- An integral family in an anisotropic space induces a quadratic form on residue coordinates. -/
theorem exists_residue_quadratic (n m : ℕ) (Q : QuadraticForm F (Fin n → F))
    (hQ : Q.Anisotropic) (v : Fin m → (Fin n → F)) (hv : ∀ i, ‖Q (v i)‖ ≤ 1) :
    ∃ q : QuadraticForm (Residue F) (Fin m → Residue F),
      ∀ t : Fin m → Integers F, ∃ y : Integers F,
        (y : F) = Q (∑ i, (t i : F) • v i) ∧
        q (fun i ↦ IsLocalRing.residue (Integers F) (t i)) =
          IsLocalRing.residue (Integers F) y := by
  classical
  let e := Pi.basisFun F (Fin m)
  let T := e.constr F v
  let P := Q.comp T
  let B := P.toBilin e
  have hi (i j : Fin m) : B (e i) (e j) ∈ (Integers F : Set F) := by
    rw [integers_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
    change ‖P.toBilin e (e i) (e j)‖ ≤ 1
    rw [P.toBilin_apply]
    split_ifs with h h
    · simpa only [P, QuadraticMap.comp_apply, T, Module.Basis.constr_basis] using hv i
    · have hp := anisotropic_polar_norm_sq_le F Q hQ (v i) (v j)
      have hb : ‖QuadraticMap.polar Q (v i) (v j)‖ ≤ 1 := by
        have hh := mul_le_one₀ (hv i) (norm_nonneg _) (hv j)
        nlinarith [norm_nonneg (QuadraticMap.polar Q (v i) (v j))]
      simpa only [QuadraticMap.polar, P, QuadraticMap.comp_apply, map_add,
        T, Module.Basis.constr_basis] using hb
    · simp
  let C : Matrix (Fin m) (Fin m) (Integers F) := fun i j ↦ ⟨B (e i) (e j), hi i j⟩
  let r := IsLocalRing.residue (Integers F)
  let q := (C.map r).toQuadraticForm'
  have hB (z : Fin m → F) :
      Matrix.toQuadraticForm' (fun i j ↦ B (e i) (e j)) z = P z := by
    have hm : (fun i j ↦ B (e i) (e j)) = LinearMap.toMatrix₂' F B := by
      ext i j
      simp only [LinearMap.toMatrix₂'_apply, e, Pi.basisFun_apply]
    rw [hm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_toMatrix']
    exact congrArg (fun q : QuadraticForm F (Fin m → F) ↦ q z)
      (P.toQuadraticMap_toBilin e)
  refine ⟨q, fun t ↦ ⟨C.toQuadraticForm' t, ?_, ?_⟩⟩
  · have he : P (fun i ↦ (t i : F)) = Q (∑ i, (t i : F) • v i) := by
      simp only [P, QuadraticMap.comp_apply, T, Module.Basis.constr_apply_fintype,
        e, Pi.basisFun_equivFun]
      rfl
    rw [← he, ← hB]
    simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply, smul_eq_mul]
    change (Integers F).val (∑ i, ∑ j, t i * (t j * C i j)) = _
    simp only [map_sum, map_mul]
    rfl
  · simp only [q, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply, smul_eq_mul, Matrix.map_apply, map_sum, map_mul]
    rfl

/-- The dimension bound for anisotropic quadratic forms over the original dyadic field. -/
theorem anisotropic_dimension_le_four (n : ℕ)
    (Q : QuadraticForm F (Fin n → F)) (hQ : Q.Anisotropic) : n ≤ 4 := by
  classical
  let O := Integers F
  let k := Residue F
  let r := IsLocalRing.residue O
  let red {d : ℕ} (t : Fin d → O) : Fin d → k := fun i ↦ r (t i)
  have hlift {d : ℕ} (x : Fin d → k) : ∃ t : Fin d → O, red t = x := by
    choose t ht using (fun i ↦ IsLocalRing.residue_surjective (x i))
    exact ⟨t, funext ht⟩
  obtain ⟨π⟩ := uniformizerNonempty F
  have hπ0 : (π.val : F) ≠ 0 := Subtype.coe_ne_coe.mpr π.property.ne_zero
  have hπr : r π.val = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff π.val).mpr
    exact π.property.not_isUnit
  have hπ : ‖(π.val : F)‖ < 1 := (residue_eq_zero_iff_norm_lt_one F π.val).mp hπr
  have hπpos := norm_pos_iff.mpr hπ0
  let L := anisotropicIntegerLattice F n Q hQ
  letI : Submodule.IsLattice F L := anisotropicIntegerLattice_isLattice F n Q hQ
  have hdim : Module.finrank O L = n := by
    simpa using Submodule.IsLattice.finrank_of_pi F L
  let b := Module.finBasisOfFinrankEq O L hdim
  let W := b.equivFun.symm
  have hW (t : Fin n → O) :
      (W t).val = ∑ i, (t i : F) • (b i).val := by
    simp only [W, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    rfl
  obtain ⟨q, hq'⟩ := exists_residue_quadratic F n n Q hQ (fun i ↦ (b i).val)
    (fun i ↦ (b i).property)
  have hq (t : Fin n → O) : ∃ y : O,
      (y : F) = Q (W t).val ∧ q (red t) = r y := by
    simpa only [hW] using hq' t
  have hzero (t : Fin n → O) : q (red t) = 0 ↔ ‖Q (W t).val‖ < 1 := by
    obtain ⟨y, hy, hred⟩ := hq t
    rw [hred, residue_eq_zero_iff_norm_lt_one, hy]
  -- The zero set of the first residual form is linear by the anisotropic norm inequality.
  let N : Submodule k (Fin n → k) :=
    { carrier := {x | q x = 0}
      zero_mem' := q.map_zero
      add_mem' := by
        intro x y hx hy
        obtain ⟨t, rfl⟩ := hlift x
        obtain ⟨u, rfl⟩ := hlift y
        have ht := (hzero t).mp hx
        have hu := (hzero u).mp hy
        have he : red (t + u) = red t + red u := by ext i; exact r.map_add _ _
        rw [← he]
        apply (hzero (t + u)).mpr
        simpa only [map_add, Submodule.coe_add] using
          (anisotropic_norm_add_le_max F Q hQ (W t).val (W u).val).trans_lt
            (max_lt ht hu)
      smul_mem' := by
        intro a x hx
        change q (a • x) = 0
        rw [q.map_smul, hx, smul_zero] }
  obtain ⟨C, hC⟩ := N.exists_isCompl
  have hCA : (q.comp C.subtype).Anisotropic := by
    intro x hx
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hC.disjoint) x.val hx x.property
  have hCd := finiteField_anisotropic_finrank_le_two (q.comp C.subtype) hCA
  change Module.finrank k C ≤ 2 at hCd
  have hsum : Module.finrank k N + Module.finrank k C = n := by
    simpa using Submodule.finrank_add_eq_of_isCompl hC
  let m := Module.finrank k N
  let bN := Module.finBasis k N
  choose t ht using (fun i : Fin m ↦ hlift (bN i).val)
  let w (i : Fin m) : L := W (t i)
  -- On lifts of this zero space, division by one uniformizer gives the second residual layer.
  let Q₁ := (π.val : F)⁻¹ • Q
  have hQ₁ : Q₁.Anisotropic := by
    intro x hx
    apply hQ
    exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hπ0)
  have hw (i : Fin m) : ‖Q₁ (w i).val‖ ≤ 1 := by
    have hz : q (red (t i)) = 0 := by rw [ht]; exact (bN i).property
    have hb := norm_le_uniformizer_of_lt_one F π (Q (w i).val) ((hzero _).mp hz)
    change ‖(π.val : F)⁻¹ * Q (w i).val‖ ≤ 1
    rw [norm_mul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_one hπpos).mpr hb
  obtain ⟨q₁, hq₁⟩ := exists_residue_quadratic F n m Q₁ hQ₁ (fun i ↦ (w i).val) hw
  have hqA : q₁.Anisotropic := by
    intro x hx
    obtain ⟨c, hc⟩ := hlift x
    let z : L := ∑ i, c i • w i
    obtain ⟨y, hy, hred⟩ := hq₁ c
    change q₁ (red c) = r y at hred
    have hy0 : r y = 0 := by rw [← hred, hc]; exact hx
    have hynorm := norm_le_uniformizer_of_lt_one F π (y : F)
      ((residue_eq_zero_iff_norm_lt_one F y).mp hy0)
    have hy' : (y : F) = (π.val : F)⁻¹ * Q z.val := by
      have hzval : z.val = ∑ i, (c i : F) • (w i).val := by
        simp only [z, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        rfl
      rw [hzval]
      exact hy
    have he : Q z.val = (π.val : F) * (y : F) := by rw [hy']; field_simp
    have hznorm : ‖Q z.val‖ ≤ ‖(π.val : F)‖ ^ 2 := by
      rw [he, norm_mul, pow_two]
      exact mul_le_mul_of_nonneg_left hynorm (norm_nonneg _)
    -- A zero in the second residual form forces z into πL, killing its residue coordinates.
    have hz' : (π.val : F)⁻¹ • z.val ∈ L := by
      change ‖Q ((π.val : F)⁻¹ • z.val)‖ ≤ 1
      have heq : ‖Q ((π.val : F)⁻¹ • z.val)‖ = ‖Q z.val‖ / ‖(π.val : F)‖ ^ 2 := by
        rw [Q.map_smul, smul_eq_mul, norm_mul, norm_mul, norm_inv]
        ring
      rw [heq]
      exact (div_le_one (pow_pos hπpos 2)).mpr hznorm
    let z' : L := ⟨(π.val : F)⁻¹ • z.val, hz'⟩
    have hzz : z = π.val • z' := by
      apply Subtype.ext
      change z.val = (π.val : F) • ((π.val : F)⁻¹ • z.val)
      rw [smul_smul, mul_inv_cancel₀ hπ0, one_smul]
    have hcz : red (b.equivFun z) = 0 := by
      rw [hzz, map_smul]
      ext i
      change r (π.val * b.equivFun z' i) = 0
      rw [map_mul, hπr, zero_mul]
    have hcoord : red (b.equivFun z) = ∑ i, x i • (bN i).val := by
      ext j
      simp only [z, map_sum, map_smul, red, w, W, LinearEquiv.apply_symm_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro i _
      have hcj : r (c i) = x i := congrFun hc i
      have htj : r (t i j) = (bN i).val j := congrFun (ht i) j
      rw [hcj, htj]
    have hx0 : bN.equivFun.symm x = 0 := by
      apply Subtype.ext
      rw [Module.Basis.equivFun_symm_apply]
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
        hcoord.symm.trans hcz
    apply bN.equivFun.symm.injective
    rw [hx0, map_zero]
  have hNd : m ≤ 2 := by
    simpa using finiteField_anisotropic_finrank_le_two q₁ hqA
  omega

/-- Every two-fold Pfister form over the dyadic field represents minus one. -/
theorem pfister_represents_neg_one (a b : Fˣ) :
    ∃ x : Fin 4 → F, (diagonalQuadraticDatum F 4 ![1, -a, -b, a * b]).form x = -1 := by
  classical
  let D := diagonalQuadraticDatum F 4 ![1, -a, -b, a * b]
  let Q := D.form
  by_cases hQ : Q.Anisotropic
  · let P := QuadraticMap.weightedSumSquares F
      (![1, -(a : F), -(b : F), (a : F) * (b : F), 1] : Fin 5 → F)
    have hP : ¬ P.Anisotropic := by
      intro hP
      have := anisotropic_dimension_le_four F 5 P hP
      omega
    obtain ⟨z, hz, hPz⟩ := P.not_anisotropic_iff_exists.mp hP
    let v : Fin 4 → F := fun i ↦ z i.castSucc
    have he : Q v + z 4 * z 4 = 0 := by
      simpa [P, Q, D, diagonalQuadraticDatum, QuadraticMap.weightedSumSquares_apply,
        Fin.sum_univ_succ, smul_eq_mul, v, add_assoc] using hPz
    have ht : z 4 ≠ 0 := by
      intro ht
      have hv : v = 0 := hQ v (by simpa [ht] using he)
      apply hz
      ext i
      fin_cases i
      · exact congrFun hv 0
      · exact congrFun hv 1
      · exact congrFun hv 2
      · exact congrFun hv 3
      · exact ht
    refine ⟨(z 4)⁻¹ • v, ?_⟩
    change Q ((z 4)⁻¹ • v) = -1
    rw [Q.map_smul, smul_eq_mul, show Q v = -(z 4 * z 4) by linear_combination he]
    field_simp
  · obtain ⟨x, hx, hQx⟩ := Q.not_anisotropic_iff_exists.mp hQ
    have hp : D.polarEquiv x ≠ 0 := by
      intro h
      apply hx
      exact D.polarEquiv.injective (h.trans D.polarEquiv.map_zero.symm)
    obtain ⟨i, hi⟩ : ∃ i, D.polarEquiv x i ≠ 0 := by
      by_contra! h
      exact hp (funext h)
    let y : Fin 4 → F := Pi.single i 1
    let c := 2 * D.polarEquiv x i
    have hc : c ≠ 0 := mul_ne_zero two_ne_zero hi
    let t := (-1 - Q y) / c
    refine ⟨y + t • x, ?_⟩
    change D.form (y + t • x) = -1
    rw [D.map_add, Q.map_smul, hQx, smul_zero, add_zero]
    have hb : (∑ j, y j * D.polarEquiv (t • x) j) = t * D.polarEquiv x i := by
      simp only [y, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [hb]
    change Q y + 2 * (t * D.polarEquiv x i) = -1
    dsimp [t, c]
    field_simp
    ring

variable [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  [MeasurableSpace (Fin 4 → F)] [BorelSpace (Fin 4 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The actual oscillatory Weil index of every two-fold Pfister form has square one. -/
theorem localWeilIndex_pfister_sq (a b : Fˣ) :
    localWeilIndex F 4 ψ hψ (diagonalQuadraticDatum F 4 ![1, -a, -b, a * b]) ^ 2 = 1 := by
  classical
  let D := diagonalQuadraticDatum F 4 ![1, -a, -b, a * b]
  let H := QuaternionAlgebra F (a : F) 0 (b : F)
  let E := QuaternionAlgebra.linearEquivTuple (a : F) 0 (b : F)
  have hn (q : H) : q * star q = (D.form (E q) : H) := by
    rw [QuaternionAlgebra.mul_star_eq_coe]
    congr 1
    simp [D, diagonalQuadraticDatum, QuadraticMap.weightedSumSquares_apply,
      Fin.sum_univ_four, E, QuaternionAlgebra.coe_linearEquivTuple, smul_eq_mul]
    ring
  obtain ⟨x, hx⟩ := pfister_represents_neg_one F a b
  let u : H := E.symm x
  have hu : u * star u = -1 := by
    rw [hn]
    change ((D.form (E (E.symm x)) : F) : H) = -1
    rw [E.apply_symm_apply, hx]
    simp
  have hu' : star u * u = -1 := by rw [star_comm_self', hu]
  let T : H ≃ₗ[F] H :=
    { toFun := fun q ↦ u * q
      invFun := fun q ↦ -star u * q
      left_inv := fun q ↦ by dsimp only; rw [← mul_assoc, neg_mul, hu', neg_neg, one_mul]
      right_inv := fun q ↦ by dsimp only; rw [← mul_assoc, mul_neg, hu, neg_neg, one_mul]
      map_add' := fun q r ↦ mul_add u q r
      map_smul' := fun c q ↦ by simp only [RingHom.id_apply, Algebra.mul_smul_comm] }
  let e := (E.symm.trans T).trans E
  have he : D.congr e = D.neg := by
    apply LocalQuadraticDatum.ext_form F
    ext z
    change D.form (E (u * E.symm z)) = -D.form z
    apply QuaternionAlgebra.coe_injective
    rw [← hn]
    calc
      (u * E.symm z) * star (u * E.symm z) =
          u * (E.symm z * star (E.symm z)) * star u := by rw [star_mul]; simp only [mul_assoc]
      _ = u * (D.form (E (E.symm z)) : H) * star u := by rw [hn]
      _ = (D.form z : H) * (u * star u) := by
        rw [E.apply_symm_apply, ← QuaternionAlgebra.coe_commutes]
        exact mul_assoc _ _ _
      _ = ((-D.form z : F) : H) := by rw [hu]; simp
  have hg := localWeilIndex_congr F 4 ψ hψ D e
  rw [he] at hg
  have hm := localWeilIndex_mul_neg F 4 ψ hψ D
  rw [hg, ← pow_two] at hm
  exact hm

omit [MeasurableSpace (Fin 4 → F)] [BorelSpace (Fin 4 → F)] in
/-- Multiplicativity of the square of the normalized rank-one Weil index. -/
theorem rankOneWeilSquare_mul (a b : Fˣ) :
    rankOneWeilSquare F ψ hψ (a * b) =
      rankOneWeilSquare F ψ hψ a * rankOneWeilSquare F ψ hψ b := by
  letI : MeasurableSpace (Fin 4 → F) := borel _
  letI : BorelSpace (Fin 4 → F) := ⟨rfl⟩
  exact (rankOneWeilSquare_mul_iff_pfister_sq F ψ hψ a b).mpr
    (localWeilIndex_pfister_sq F ψ hψ a b)

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The squared normalized rank-one index, now as an actual unitary character of `Fˣ`. -/
def rankOneWeilSquareHom : Fˣ →* unitary ℂ where
  toFun a := ⟨rankOneWeilSquare F ψ hψ a, by
    constructor
    · change (starRingEnd ℂ) _ * _ = 1
      rw [Complex.conj_mul', norm_rankOneWeilSquare]
      norm_num
    · change _ * (starRingEnd ℂ) _ = 1
      rw [mul_comm, Complex.conj_mul', norm_rankOneWeilSquare]
      norm_num⟩
  map_one' := Subtype.ext (rankOneWeilSquare_one F ψ hψ)
  map_mul' a b := Subtype.ext (rankOneWeilSquare_mul F ψ hψ a b)

/-- The character's underlying scalar is the original `h`. -/
theorem coe_rankOneWeilSquareHom (a : Fˣ) :
    (rankOneWeilSquareHom F ψ hψ a : ℂ) = rankOneWeilSquare F ψ hψ a := by
  rfl

/-- The squared index character has order dividing two, since it is square-class invariant. -/
theorem rankOneWeilSquare_sq (a : Fˣ) : rankOneWeilSquare F ψ hψ a ^ 2 = 1 := by
  rw [pow_two, ← rankOneWeilSquare_mul, ← pow_two, rankOneWeilSquare,
    normalizedRankOneWeilIndex_sq, one_pow]

/-- The normalized rank-one Weil index is a fourth root of unity. -/
theorem normalizedRankOneWeilIndex_pow_four (a : Fˣ) :
    normalizedRankOneWeilIndex F ψ hψ a ^ 4 = 1 := by
  simpa only [rankOneWeilSquare, ← pow_mul] using rankOneWeilSquare_sq F ψ hψ a

/-- The multiplicative defect of the normalized rank-one index has square one. -/
theorem rankOneWeilDefect_sq (a b : Fˣ) : rankOneWeilDefect F ψ hψ a b ^ 2 = 1 := by
  have h := rankOneWeilSquare_mul_defect F ψ hψ a b
  rw [← rankOneWeilSquare_mul] at h
  have hn : rankOneWeilSquare F ψ hψ (a * b) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_rankOneWeilSquare]; exact one_ne_zero)
  exact (mul_left_cancel₀ hn (by simpa using h.symm :
    rankOneWeilSquare F ψ hψ (a * b) * rankOneWeilDefect F ψ hψ a b ^ 2 =
      rankOneWeilSquare F ψ hψ (a * b) * 1))

/-- The existing cocycle takes values in the two signs for every pair of coefficients. -/
theorem rankOneWeilDefect_eq_one_or_neg_one (a b : Fˣ) :
    rankOneWeilDefect F ψ hψ a b = 1 ∨ rankOneWeilDefect F ψ hψ a b = -1 := by
  exact sq_eq_one_iff.mp (rankOneWeilDefect_sq F ψ hψ a b)

/-- The square of a diagonal index depends only on the dimension and determinant coefficient. -/
theorem localWeilIndex_diagonal_sq (n : ℕ)
    [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] (a : Fin n → Fˣ) :
    localWeilIndex F n ψ hψ (diagonalQuadraticDatum F n a) ^ 2 =
      localWeilIndex F 1 ψ hψ (standardQuadraticDatum F 1) ^ (2 * n) *
        rankOneWeilSquare F ψ hψ (∏ i, a i) := by
  classical
  let z := localWeilIndex F 1 ψ hψ (standardQuadraticDatum F 1)
  have hz : z ≠ 0 :=
    norm_ne_zero_iff.mp (by dsimp [z]; rw [norm_localWeilIndex]; exact one_ne_zero)
  have hi (i : Fin n) :
      localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 (a i)) ^ 2 =
        z ^ 2 * rankOneWeilSquare F ψ hψ (a i) := by
    simp only [rankOneWeilSquare, normalizedRankOneWeilIndex]
    change _ = z ^ 2 * (_ / z) ^ 2
    field_simp
  have hp : (∏ i, rankOneWeilSquare F ψ hψ (a i)) =
      rankOneWeilSquare F ψ hψ (∏ i, a i) := by
    exact (map_prod ((unitary ℂ).subtype.comp (rankOneWeilSquareHom F ψ hψ))
      a Finset.univ).symm
  rw [localWeilIndex_diagonal, ← Finset.prod_pow]
  simp_rw [hi]
  rw [Finset.prod_mul_distrib, hp]
  simp [z, ← pow_mul]

/-- The determinant character for linear changes; extending it to all intertwining pairs
requires additional group relations. -/
def linearChangeWeilSquare (n : ℕ) : ((Fin n → F) ≃ₗ[F] (Fin n → F)) →* unitary ℂ :=
  (rankOneWeilSquareHom F ψ hψ).comp LinearEquiv.det

/-- Scalar formula for the determinant character on the linear-change group. -/
theorem coe_linearChangeWeilSquare (n : ℕ) (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (linearChangeWeilSquare F ψ hψ n e : ℂ) =
      rankOneWeilSquare F ψ hψ (LinearEquiv.det e) := by
  rfl

end
end Char2Theta.Dyadic

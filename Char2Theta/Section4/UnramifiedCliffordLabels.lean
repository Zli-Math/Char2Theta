import Char2Theta.Section4.UnramifiedSymplecticStrict

/-!
# 非分歧 Weil 像的 Clifford 标签

专著 §7.2 通过剩余域标签比较 Weil 矩阵在有限 Clifford 群、酉正规化群及其射影商中的像。
-/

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
      ∀ g, (j g).val.val = weilMatrix F n ψ hψ he g := by
  exact (clifford_inclusion F n ψ hψ he hn).choose_spec

theorem projectiveSymplectic_cliffordEmbedding (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) (g : G₀) :
    projectiveSymplectic Q (πQ (j g)) = ι (reduction F n ψ hψ he g) := by
  classical
  obtain ⟨z, rfl⟩ := MonoidHom.rangeRestrict_surjective (tauL F n ψ hψ).asGroupHom g
  let g := (tauL F n ψ hψ).asGroupHom.rangeRestrict z
  let E := (coordinates F n ψ hψ he).1
  let T := ((coordinates F n ψ hψ he).2.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'
  let t := metaplecticIntegralProjection F n ψ hψ z
  let S := fullPauliSymplectic F n ψ hψ t
  let r := metaplecticReductionTwo F n ψ hψ z
  let e := unramifiedREquivResidue F he
  let cv (v : W (R (Integers F)) n) : W k n := (fun i ↦ e (v.1 i), fun i ↦ e (v.2 i))
  have hr : reduction F n ψ hψ he g = symplecticMap n e.toRingHom r :=
    congrArg (symplecticMap n e.toRingHom) (latticeWeilReduction_spec F n ψ hψ z)
  have natural (v : W (R (Integers F)) n) :
      symplecticAction k n (symplecticMap n e.toRingHom r) (cv v) =
        cv (symplecticAction (R (Integers F)) n r v) := by
    have hk := LinearMap.toMatrix_mulVec_repr (symplecticBasis k n) (symplecticBasis k n)
      (symplecticAction k n (symplecticMap n e.toRingHom r)) (cv v)
    have hR := LinearMap.toMatrix_mulVec_repr (symplecticBasis (R (Integers F)) n)
      (symplecticBasis (R (Integers F)) n) (symplecticAction (R (Integers F)) n r) v
    rw [symplecticAction_matrix] at hk hR
    apply Prod.ext <;> funext i
    · have hk' := congrFun hk (Sum.inl i)
      have hR' := congrFun hR (Sum.inl i)
      simp only [symplecticBasis, Module.Basis.prod_repr_inl, Pi.basisFun_repr] at hk' hR'
      change _ = e ((symplecticAction (R (Integers F)) n r v).1 i)
      rw [← hk', ← hR']
      simp [symplecticMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cv]
    · have hk' := congrFun hk (Sum.inr i)
      have hR' := congrFun hR (Sum.inr i)
      simp only [symplecticBasis, Module.Basis.prod_repr_inr, Pi.basisFun_repr] at hk' hR'
      change _ = e ((symplecticAction (R (Integers F)) n r v).2 i)
      rw [← hk', ← hR']
      simp [symplecticMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cv]
  have act (x : FullPauli F n ψ hψ) :
      (cliffordAction Q (j g)).val (E x) = E (S x) := by
    have hp (y : FullPauli F n ψ hψ) :
        T (fullPauliRepresentation F n ψ hψ y) = Pauli.matrix (E y) :=
      pauli_matrix F n ψ hψ he y
    have h := congrArg T (tauL_fullPauli_covariance F n ψ hψ z x)
    simp only [map_mul, hp] at h
    have hu : (j g).val * Pauli.unitaryHom Q (E x) =
        Pauli.unitaryHom Q (E (S x)) * (j g).val := by
      apply Subtype.ext
      change (j g).val.val * Pauli.matrix (E x) = Pauli.matrix (E (S x)) * (j g).val.val
      rw [(cliffordEmbedding_spec F n ψ hψ he hn).2.2 g]
      exact h
    exact Pauli.matrix_injective (congrArg Subtype.val
      ((cliffordAut_formula (j g) (E x)).trans (mul_inv_eq_iff_eq_mul.mpr hu)))
  change projectiveSymplectic Q (QuotientGroup.mk (j g)) = ι (reduction F n ψ hψ he g)
  rw [projectiveSymplectic_mk]
  apply Subtype.ext
  change LinearMap.toMatrix (symplecticBasis F₂ Q) (symplecticBasis F₂ Q)
    (PauliAut.labelLinear (cliffordAction Q (j g))) = _
  rw [← symplecticAction_matrix (ι (reduction F n ψ hψ he g))]
  apply congrArg
  apply LinearMap.ext
  intro v
  let x := E.symm (PauliAut.rep v)
  have hx : (E x).label = v := by simp [x]
  let a (y : FullPauli F n ψ hψ) := (fullPauliLabel F n ψ hψ y).toAdd
  have hc (y : FullPauli F n ψ hψ) : (E y).label = C (cv (a y)) :=
    residueLabelCoordinates_pauli F n ψ hψ he y
  rw [← hx, PauliAut.labelLinear_label, act, hc, hc, hι, hr, natural]
  exact congrArg (fun w ↦ C (cv w)) (fullPauliSymplectic_label F n ψ hψ t x)

theorem cliffordEmbedding_label_range (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) :
    ((L).comp j).range = ι.range := by
  obtain ⟨_, _, _, _, onto⟩ := pauli_exact F n ψ hψ he hn
  apply SetLike.ext
  intro s
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨reduction F n ψ hψ he g,
      (projectiveSymplectic_cliffordEmbedding F n ψ hψ he hn ι hι g).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := onto x
    exact ⟨g, projectiveSymplectic_cliffordEmbedding F n ψ hψ he hn ι hι g⟩

theorem mem_residue_label_range_iff (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) (s : K F₂ Q) :
    s ∈ ι.range ↔ ∀ (a : k) (v : W k n),
      (C).symm (symplecticAction F₂ Q s (C (a • v))) =
        a • (C).symm (symplecticAction F₂ Q s (C v)) := by
  constructor
  · rintro ⟨g, rfl⟩ a v
    rw [hι, hι, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul]
  · intro hlin
    let A : W k n →ₗ[k] W k n :=
      { toFun := fun v ↦ (C).symm (symplecticAction F₂ Q s (C v))
        map_add' := by intro v w; simp only [map_add]
        map_smul' := hlin }
    have hA (v : W k n) : C (A v) = symplecticAction F₂ Q s (C v) :=
      (C).apply_symm_apply _
    have hs : LinearMap.toMatrix (labelBasis Q) (labelBasis Q)
        (symplecticAction F₂ Q s) ∈ K F₂ Q := by
      change LinearMap.toMatrix (symplecticBasis F₂ Q) (symplecticBasis F₂ Q) _ ∈ _
      rw [symplecticAction_matrix]
      exact s.property
    let e := unramifiedREquivResidue F he
    have weighted (v w : W k n) :
        binaryCharacter F ψ hψ (e.symm (pairing (A v) (A w))) =
          binaryCharacter F ψ hψ (e.symm (pairing v w)) := by
      rw [← residueLabelCoordinates_pairing F n ψ hψ he (A v) (A w),
        ← residueLabelCoordinates_pairing F n ψ hψ he v w, hA, hA]
      exact (preserves_iff_matrix _).mpr hs _ _
    have scale (a : k) (v w : W k n) : pairing (a • v) w = a * pairing v w := by
      simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, mul_sub]
    have preserves (v w : W k n) : pairing (A v) (A w) = pairing v w := by
      apply e.symm.injective
      apply sub_eq_zero.mp
      apply (binaryCharacter_annihilator F ψ hψ _).mp
      intro b
      rw [sub_mul, map_sub, sub_eq_zero, mul_comm _ b, mul_comm (e.symm (pairing v w)) b]
      simpa only [map_smul, scale, map_mul, RingEquiv.symm_apply_apply] using
        weighted (e b • v) w
    let t : K k n := ⟨_, (preserves_pairing_iff_matrix A).mp preserves⟩
    have ht : symplecticAction k n t = A :=
      (LinearMap.toMatrix (symplecticBasis k n) (symplecticBasis k n)).injective
        (symplecticAction_matrix t)
    have same : symplecticAction F₂ Q (ι t) = symplecticAction F₂ Q s := by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (C).surjective x
      rw [hι, ht, hA]
    refine ⟨t, Subtype.ext ?_⟩
    rw [← symplecticAction_matrix (ι t), ← symplecticAction_matrix s, same]

theorem exists_clifford_lift_outside_weil (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) (s : K F₂ Q) (hs : s ∉ ι.range) :
    ∃ U : Clifford Q, L U = s ∧ U ∉ (j).range ∧ πQ U ∉ ((πQ).comp j).range := by
  obtain ⟨u, hu⟩ := projectiveSymplectic_surjective Q s
  obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective (cliffordScalars Q) u
  have outside : πQ U ∉ ((πQ).comp j).range := by
    rintro ⟨g, hg⟩
    apply hs
    refine ⟨reduction F n ψ hψ he g, ?_⟩
    exact (projectiveSymplectic_cliffordEmbedding F n ψ hψ he hn ι hι g).symm.trans
      ((congrArg (projectiveSymplectic Q) hg).trans hu)
  refine ⟨U, hu, ?_, outside⟩
  rintro ⟨g, hg⟩
  exact outside ⟨g, congrArg (πQ) hg⟩

theorem cliffordEmbedding_ranges_lt_top (hf : 1 < residueDegree F) :
    (j).range < ⊤ ∧ ((πQ).comp j).range < ⊤ := by
  obtain ⟨ι, hι, _, hlt⟩ := residue_symplectic_strict F n ψ hψ he hn hf
  obtain ⟨s, _, hs⟩ := SetLike.exists_of_lt hlt
  obtain ⟨U, _, hU, hπU⟩ := exists_clifford_lift_outside_weil F n ψ hψ he hn ι hι s hs
  exact ⟨SetLike.lt_iff_le_and_exists.mpr ⟨le_top, U, Subgroup.mem_top U, hU⟩,
    SetLike.lt_iff_le_and_exists.mpr ⟨le_top, πQ U, Subgroup.mem_top _, hπU⟩⟩

private theorem preserves_lattice_coefficients (D : IntermediateField ℚ ℂ)
    (imag : Complex.I ∈ D) (E : Type*) [NormedField E] [NormedAlgebra ℚ_[2] E]
    [FiniteDimensional ℚ_[2] E] (r : ℕ) (hr : 0 < r) (ψ₀ : AddChar E ℂˣ)
    (h₀ : HasConductorFour (Integers E).toSubring ψ₀)
    (hrfin : Nat.card (latticeWeilImage E r ψ₀ h₀) ≠ 0) (u : latticeWeilImage E r ψ₀ h₀) :
    ∀ v, (∀ x, latticeEquivFinite E r v x ∈ D) →
      ∀ x, latticeEquivFinite E r (u.val.val v) x ∈ D := by
  obtain ⟨g,rfl⟩ := MonoidHom.rangeRestrict_surjective (tauL E r ψ₀ h₀).asGroupHom u
  classical
  let P (v : LocalLatticeSpace E r) := ∀ x, (latticeEquivFinite E r) v x ∈ D
  let Pres (A : Module.End ℂ (LocalLatticeSpace E r)) := ∀ v, P v → P (A v)
  have phaseK (a : Integers E) : (ψ₀ (a : E) : ℂ) ∈ D := by
    apply (congrArg (fun z : ℂ ↦ z ∈ D) (integralPhaseLog_spec E ψ₀ h₀ a)).mp
    change Complex.I ^ _ ∈ D
    exact pow_mem (S := D) imag _
  have long (i : Fin r) (t : Integers E) (v) (hv : P v) : P (latticeLongRoot E r ψ₀ h₀ i t v) := by
    intro b
    obtain ⟨x,rfl⟩ := reduceVector_surjective E r b
    apply (congrArg (fun z : ℂ ↦ z ∈ D) (latticeLongRoot_finite E r ψ₀ h₀ i t v x)).mpr
    exact (D).mul_mem (phaseK (t * x i ^ 2)) (hv _)
  have short (i idx : Fin r) (t : Integers E) (v) (hv : P v) : P (latticeShortRoot E r ψ₀ h₀ i idx t v) := by
    intro b
    obtain ⟨x,rfl⟩ := reduceVector_surjective E r b
    apply (congrArg (fun z : ℂ ↦ z ∈ D) (latticeShortRoot_finite E r ψ₀ h₀ i idx t v x)).mpr
    exact (D).mul_mem (phaseK (2 * t * x i * x idx)) (hv _)
  let s : ℂ := latticeFourierScale E r
  let U := fun v : LocalLatticeSpace E r ↦ ((latticeEquivFinite E r)).symm (finiteFourier E ψ₀ h₀ r ((latticeEquivFinite E r) v))
  have ht (v) : (normalizedLatticeFourier E r ψ₀ h₀) v = s • U v := by
    apply ((latticeEquivFinite E r)).injective
    exact (normalizedLatticeFourier_finite E r ψ₀ h₀ v).trans
      (((latticeEquivFinite E r).map_smul s (U v)).trans
        (congrArg (s • ·) ((latticeEquivFinite E r).apply_symm_apply _))).symm
  have hU (v) (hv : P v) : P (U v) := by
    intro x
    simp only [U, LinearEquiv.apply_symm_apply, finiteFourier_apply]
    apply (D).sum_mem
    intro b _
    apply (D).mul_mem (hv _)
    change (∏ idx, (characterModTwo E ψ₀ h₀ (b idx*x idx) : ℂ)) ∈ D
    apply (D).prod_mem
    intro idx _
    apply (congrArg (fun z : ℂ ↦ z ∈ D) (binaryCharacterValue_spec E ψ₀ h₀ (b idx*x idx))).mp
    change Complex.I ^ _ ∈ D
    exact pow_mem (S := D) imag _
  have hs : s*s ∈ D := by
    have e := latticeFourierScale_sq E r
    have nz : (latticeLabelCard E r : ℂ) ≠ 0 := by
      exact_mod_cast (latticeLabelCard_pos E r).ne'
    have eq : s*s = (latticeLabelCard E r : ℂ)⁻¹ := by
      rw [← one_div,eq_div_iff nz]
      simpa only [s, pow_two] using e
    rw [eq]
    exact (D).inv_mem ((D).natCast_mem _)
  have conjug (A : Module.End ℂ (LocalLatticeSpace E r)) (hA : Pres A) (v) (hv : P v) :
      P ((normalizedLatticeFourier E r ψ₀ h₀).symm (A (normalizedLatticeFourier E r ψ₀ h₀ v))) := by
    have hinv (w) : (normalizedLatticeFourier E r ψ₀ h₀).symm w = (normalizedLatticeFourier E r ψ₀ h₀) w :=
      (normalizedLatticeFourier E r ψ₀ h₀).injective (((normalizedLatticeFourier E r ψ₀ h₀).apply_symm_apply w).trans ((normalizedLatticeFourier_involutive E r ψ₀ h₀ w).symm))
    let T := normalizedLatticeFourier E r ψ₀ h₀
    have scaled : T.symm (A (T v)) = (s*s) • U (A (U v)) := calc
      _ = T (A (T v)) := hinv _
      _ = T (A (s • U v)) := congrArg (fun w ↦ T (A w)) (ht v)
      _ = T (s • A (U v)) := congrArg (fun w ↦ T w) (A.map_smul s (U v))
      _ = s • T (A (U v)) := T.map_smul s _
      _ = s • (s • U (A (U v))) := congrArg (s • ·) (ht _)
      _ = _ := smul_smul _ _ _
    apply (congrArg P scaled).mpr
    intro x
    exact (congrArg (fun z : ℂ ↦ z ∈ D)
      (congrFun ((latticeEquivFinite E r).map_smul (s*s) (U (A (U v)))) x)).mpr
      (D.mul_mem hs (hU _ (hA _ (hU _ hv)) x))
  have root (z) (hz : z ∈ integralCanonicalRootSet E r ψ₀ h₀) : Pres (tauL E r ψ₀ h₀ z) := by
    intro v hv
    rcases hz with ⟨i,t,rfl⟩ | ⟨i,idx,h,t,rfl⟩ | ⟨i,idx,h,t,rfl⟩ | ⟨i,t,rfl⟩ | ⟨i,idx,h,t,rfl⟩
    · exact (congrArg P (tauL_canonicalLongRoot E r ψ₀ h₀ i t v)).mpr (long i t v hv)
    · exact (congrArg P (tauL_canonicalShortRoot E r ψ₀ h₀ i idx h t v)).mpr (short i idx t v hv)
    · apply (congrArg P (tauL_canonicalDifferenceRoot E r ψ₀ h₀ i idx h t v)).mpr
      intro b
      obtain ⟨x,rfl⟩ := reduceVector_surjective E r b
      exact (congrArg (fun w : ℂ ↦ w ∈ D) (latticeShear_finite E r i idx h t v x)).mpr (hv _)
    · change P (tauLOperator E r ψ₀ h₀ _ v)
      apply (congrArg P (tauL_negativeLongRoot E r ψ₀ h₀ i t v)).mpr
      exact conjug (latticeLongRoot E r ψ₀ h₀ i (-t)).toLinearMap (long i (-t)) v hv
    · change P (tauLOperator E r ψ₀ h₀ _ v)
      apply (congrArg P (tauL_negativeShortRoot E r ψ₀ h₀ i idx h t v)).mpr
      exact conjug (latticeShortRoot E r ψ₀ h₀ i idx (-t)).toLinearMap (short i idx (-t)) v hv
  let ρ : metaplecticK E r ψ₀ h₀ →* latticeWeilImage E r ψ₀ h₀ := (tauL E r ψ₀ h₀).asGroupHom.rangeRestrict
  let S := integralCanonicalRootSet E r ψ₀ h₀
  letI : Finite (latticeWeilImage E r ψ₀ h₀) := Nat.finite_of_card_ne_zero hrfin
  let H : Submonoid (latticeWeilImage E r ψ₀ h₀) :=
    { carrier := {a | ∀ v, P v → P (a.val.val v)}
      one_mem' := fun _ hv ↦ hv
      mul_mem' := fun hx hy v hv ↦ hx _ (hy v hv) }
  have incl : Submonoid.closure (ρ '' S) ≤ H := Submonoid.closure_le.mpr (by
    rintro _ ⟨z, hz, rfl⟩
    exact root z hz)
  have hg : g ∈ Subgroup.closure S :=
    (congrArg (fun H : Subgroup (metaplecticK E r ψ₀ h₀) ↦ g ∈ H)
      (integralCanonicalRoots_generate E r ψ₀ h₀ hr)).mpr (Subgroup.mem_top g)
  have hm : ρ g ∈ (Subgroup.closure S).map ρ := ⟨g, hg, rfl⟩
  have him : ρ g ∈ Subgroup.closure (ρ '' S) :=
    (congrArg (fun H : Subgroup (latticeWeilImage E r ψ₀ h₀) ↦ ρ g ∈ H)
      (ρ.map_closure S)).mp hm
  change ρ g ∈ H
  apply incl
  exact (congrArg (fun H : Submonoid (latticeWeilImage E r ψ₀ h₀) ↦ ρ g ∈ H)
    (Subgroup.closure_toSubmonoid_of_finite (s := ρ '' S))).mp him

private theorem gaussian_torsion_pow_four (c : ℂ) (hc : c ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ))
    (ht : IsOfFinOrder c) (hu : ‖c‖ = 1) : c ^ 4 = 1 := by
  have coords : ∃ a b : ℚ, (a : ℝ) = c.re ∧ (b : ℝ) = c.im := by
    clear ht hu
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = Complex.I := hx
      exact ⟨0, 1, by simp, by simp⟩
    | algebraMap x => exact ⟨x, 0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,b,ha,hb⟩ := hx
      obtain ⟨d,e,hd,he⟩ := hy
      exact ⟨a+d,b+e,by simp [ha,hd],by simp [hb,he]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,b,ha,hb⟩ := hx
      obtain ⟨d,e,hd,he⟩ := hy
      exact ⟨a*d-b*e,a*e+b*d,by simp [ha,hb,hd,he,Complex.mul_re],
        by simp [ha,hb,hd,he,Complex.mul_im]⟩
    | inv x _ hx =>
      obtain ⟨a,b,ha,hb⟩ := hx
      exact ⟨a/(a*a+b*b),-b/(a*a+b*b),by simp [ha,hb,Complex.inv_re,Complex.normSq_apply],
        by simp [ha,hb,Complex.inv_im,Complex.normSq_apply]⟩
  obtain ⟨a,b,ha,hb⟩ := coords
  have integral (z : ℂ) (hz : IsOfFinOrder z) : IsIntegral ℤ z := by
    obtain ⟨m,hm,h⟩ := hz.exists_pow_eq_one
    exact ⟨Polynomial.X^m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega),
      by simpa using sub_eq_zero.mpr h⟩
  have traceInt (q : ℚ) (z : ℂ) (hz : IsOfFinOrder z) (hq : (q : ℝ) = z.re) :
      ∃ num : ℤ, (num : ℝ) = 2 * z.re := by
    obtain ⟨m,hm,h⟩ := hz.exists_pow_eq_one
    have hcon : IsOfFinOrder ((starRingEnd ℂ) z) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m,hm,by rw [← map_pow,h,map_one]⟩
    have eq : algebraMap ℚ ℂ (2*q) = z + (starRingEnd ℂ) z := by
      apply Complex.ext <;> simp [hq]
      ring
    have hh : IsIntegral ℤ (2*q) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
        (eq.symm ▸ (integral z hz).add (integral _ hcon))
    obtain ⟨num,hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hh
    change (num : ℚ) = 2*q at hk
    rw [← hq]
    exact ⟨num,by exact_mod_cast hk⟩
  obtain ⟨A,hA⟩ := traceInt a c ht ha
  have hi : IsOfFinOrder (-Complex.I) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨4, by decide, by norm_num [pow_succ]⟩
  obtain ⟨B,hB⟩ := traceInt b (-Complex.I * c) (hi.mul ht) (by simpa [Complex.mul_re] using hb)
  simp [Complex.mul_re] at hB
  have hcirc := Complex.normSq_eq_norm_sq c
  rw [Complex.normSq_apply,hu] at hcirc
  have circle : A*A+B*B=4 := by
    exact_mod_cast (show (A:ℝ)*A+B*B=4 by rw [hA,hB]; nlinarith)
  have h₁ : -2 ≤ A := by nlinarith [sq_nonneg B, sq_nonneg (A+2)]
  have h₂ : A ≤ 2 := by nlinarith [sq_nonneg B, sq_nonneg (A-2)]
  have h₃ : -2 ≤ B := by nlinarith [sq_nonneg A, sq_nonneg (B+2)]
  have h₄ : B ≤ 2 := by nlinarith [sq_nonneg A, sq_nonneg (B-2)]
  have alt : (A = 2 ∧ B = 0) ∨ (A = -2 ∧ B = 0) ∨ (A = 0 ∧ B = 2) ∨ (A = 0 ∧ B = -2) := by
    clear * - A B circle h₁ h₂ h₃ h₄
    have sqCases (t : ℤ) (lo : -2 ≤ t) (hi : t ≤ 2) :
        (t = -2 ∨ t = 2) ∧ t*t = 4 ∨ (t = -1 ∨ t = 1) ∧ t*t = 1 ∨ t = 0 ∧ t*t = 0 := by
      have cases : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ha := sqCases A h₁ h₂
    obtain hb := sqCases B h₃ h₄
    omega
  have form : c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I := by
    clear * - c A B hA hB alt
    rcases alt with h|h|h|h <;> rcases h with ⟨rfl,rfl⟩
    · left; apply Complex.ext <;> norm_num at * <;> linarith
    · right; left; apply Complex.ext <;> norm_num at * <;> linarith
    · right; right; left; apply Complex.ext <;> norm_num at * <;> linarith
    · right; right; right; apply Complex.ext <;> norm_num at * <;> linarith
  rcases form with rfl|rfl|rfl|rfl <;> norm_num [pow_succ]

theorem weilMatrix_mem_q2_range (hn : 0 < n) (ψ₀ : AddChar ℚ_[2] ℂˣ)
    (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring ψ₀)
    (hi : (ψ₀ 1 : ℂ) = Complex.I) (g : G₀) :
    weilMatrix F n ψ hψ he g ∈ Set.range (Q2.weilMatrix Q ψ₀ h₀) := by
  classical
  let D := IntermediateField.adjoin ℚ (Set.singleton (ψ₀ 1 : ℂ))
  have imag : Complex.I ∈ D :=
    (congrArg (fun z : ℂ ↦ z ∈ D) hi).mp (IntermediateField.mem_adjoin_simple_self ℚ (ψ₀ 1 : ℂ))
  let M := weilMatrix F n ψ hψ he g
  let W := Q2.weilMatrix Q ψ₀ h₀
  have hQ := Nat.mul_pos hn (residueDegree_pos F)
  have hm : M ∈ Set.range (fun u : Clifford Q ↦ u.val.val) :=
    ⟨cliffordEmbedding F n ψ hψ he hn g, (cliffordEmbedding_spec F n ψ hψ he hn).2.2 g⟩
  have factors := (congrArg (fun S : Set (Matrix (Bits Q) (Bits Q) ℂ) ↦ S M)
    (Q2.clifford_eq_scalar_mul Q ψ₀ h₀ hQ)).mp hm
  obtain ⟨c, qElt, hck⟩ := factors
  have hfin : Nat.card (G₀) ≠ 0 := by
    rw [(corollary_3_4_relative_orders F n ψ hψ hn).2.2, congruenceScalarOrder, he,
      if_neg Nat.not_even_one, residueCard_eq_two_pow]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (pow_ne_zero _ (by decide)))) Nat.card_pos.ne'
  have delta {m : ℕ} (y z : Bits m) : (Pi.single y (1 : ℂ) : Pauli.Hilbert m) z ∈ D := by
    by_cases h : z = y
    · subst z; rw [Pi.single_eq_same]; exact D.one_mem
    · rw [Pi.single_eq_of_ne h]; exact D.zero_mem
  have mK (x y) : M x y ∈ D := by
    let pair (m) := (FullPauli F n ψ hψ ≃* Pauli m) × (LocalLatticeSpace F n ≃ₗ[ℂ] Pauli.Hilbert m)
    let orig : pair (degree F * n) := ⟨fullPauliEquivPauli F ψ hψ n,latticePauliEquiv F n⟩
    have transport (m) (e : degree F * n = m) (x y : Bits m) :
        let a : pair m := e ▸ orig
        LinearMap.toMatrixAlgEquiv' ((a.2.conjAlgEquiv ℂ) g.val.val) x y ∈ D := by
      subst m
      let v := (latticePauliEquiv F n).symm (Pi.single y (1 : ℂ))
      change latticeEquivFinite F n (g.val.val v) _ ∈ D
      refine preserves_lattice_coefficients D imag F n hn ψ hψ hfin g v ?_ _
      intro b
      change (latticeEquivFinite F n) ((latticeEquivFinite F n).symm _) b ∈ D
      rw [LinearEquiv.apply_symm_apply]
      exact delta y (pauliCoordinates F n b)
    exact transport Q (by rw [degree_eq_ramificationIndex_mul_residueDegree,he,one_mul,Nat.mul_comm]) x y
  have hkfin : Nat.card (Q2.G Q ψ₀ h₀) ≠ 0 := by
    intro hz
    exact Nat.mul_ne_zero (by decide) Nat.card_pos.ne' ((Q2.card_weilImage Q ψ₀ h₀ hQ).symm.trans hz)
  have nK (x y) : W qElt x y ∈ D := by
    dsimp only [Q2.G] at hkfin qElt
    have transport (m : ℕ) (e : degree ℚ_[2] * Q = m) (x y : Bits m) :
        let T := (congrArg (fun r ↦ LocalLatticeSpace ℚ_[2] Q ≃ₗ[ℂ] Pauli.Hilbert r) e).mp
          (latticePauliEquiv ℚ_[2] Q)
        LinearMap.toMatrixAlgEquiv' ((T.conjAlgEquiv ℂ) qElt.val.val) x y ∈ D := by
      subst m
      let v := (latticePauliEquiv ℚ_[2] Q).symm (Pi.single y (1 : ℂ))
      change latticeEquivFinite ℚ_[2] Q (qElt.val.val v) _ ∈ D
      refine preserves_lattice_coefficients D imag ℚ_[2] Q hQ ψ₀ h₀ hkfin qElt v ?_ _
      intro b
      change (latticeEquivFinite ℚ_[2] Q) ((latticeEquivFinite ℚ_[2] Q).symm _) b ∈ D
      rw [LinearEquiv.apply_symm_apply]
      exact delta y (pauliCoordinates ℚ_[2] Q b)
    exact transport Q ((congrArg (· * Q) (Module.finrank_self ℚ_[2])).trans (one_mul Q)) x y
  let a := Nat.card (G₀)
  let b := Nat.card (Q2.G Q ψ₀ h₀)
  have hM : M ^ a = 1 :=
    ((weilMatrix F n ψ hψ he).map_pow g a).symm.trans
      ((congrArg (weilMatrix F n ψ hψ he) (pow_card_eq_one' (x := g))).trans (map_one _))
  have hN : W qElt ^ b = 1 := (W.map_pow qElt b).symm.trans
    ((congrArg W (pow_card_eq_one' (x := qElt))).trans (map_one W))
  have matrixScalar {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (M N : Matrix ι ι ℂ) (c : ℂ) (h : M = c • N) (a b : ℕ)
      (ha : 0 < a) (hb : 0 < b) (hA : M ^ a = 1) (hB : N ^ b = 1) :
      IsOfFinOrder c ∧ ∃ x y, N x y ≠ 0 := by
    constructor
    · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨a*b,Nat.mul_pos ha hb,?_⟩
      have hm : M^(a*b) = 1 := by rw [pow_mul,hA,one_pow]
      have hn : N^(a*b) = 1 := by rw [Nat.mul_comm a b,pow_mul,hB,one_pow]
      rw [h,smul_pow,hn] at hm
      let i : ι := Classical.choice inferInstance
      simpa using congrArg (fun m : Matrix ι ι ℂ ↦ m i i) hm
    · by_contra! hz
      have eq : N = 0 := Matrix.ext hz
      rw [eq, zero_pow hb.ne'] at hB
      exact zero_ne_one hB
  have unitFacts := matrixScalar (ι := Bits Q) _ _ _ hck a b
    (Nat.pos_of_ne_zero hfin) (Nat.pos_of_ne_zero hkfin) hM hN
  obtain ⟨cm, nz⟩ := unitFacts
  obtain ⟨x,y,hxy⟩ := nz
  have mc : (c:ℂ) * W qElt x y ∈ D :=
    (congrArg (fun A : Matrix (Bits Q) (Bits Q) ℂ ↦ A x y ∈ D) hck).mp (mK x y)
  have cK : (c:ℂ) ∈ D :=
    (congrArg (fun w : ℂ ↦ w ∈ D)
      (mul_div_cancel_right₀ (c : ℂ) (show W qElt x y ≠ 0 from hxy))).mp
      (D.div_mem mc (nK x y))
  have gaussian : (c : ℂ) ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) :=
    (congrArg (fun z : ℂ ↦ (c : ℂ) ∈ IntermediateField.adjoin ℚ ({z} : Set ℂ)) hi).mp cK
  have c4 := gaussian_torsion_pow_four (c : ℂ) gaussian cm (CStarRing.norm_coe_unitary c)
  let v := Unitary.toUnits c
  have hv : v ∈ rootsOfUnity 4 ℂ := (mem_rootsOfUnity 4 v).mpr (Units.ext c4)
  have hc : latticeScalar ℚ_[2] Q v ∈ (Subgroup.center (Q2.G Q ψ₀ h₀)).map (Q2.G Q ψ₀ h₀).subtype := by
    exact (SetLike.ext_iff.mp (Q2.center_eq_mu4 Q ψ₀ h₀ hQ) _).mpr ⟨v, hv, rfl⟩
  obtain ⟨z, _, hz⟩ := hc
  refine ⟨z*qElt,?_⟩
  change W (z*qElt) = M
  have hz' : W z = (c:ℂ) • 1 := by
    change Q2.operatorMatrix Q z.val.val = _
    change z.val = latticeScalar ℚ_[2] Q v at hz
    calc
      _ = Q2.operatorMatrix Q (latticeScalar ℚ_[2] Q v).val :=
        congrArg (fun w : (Module.End ℂ (LocalLatticeSpace ℚ_[2] Q))ˣ ↦ Q2.operatorMatrix Q w.val) hz
      _ = (c:ℂ) • Q2.operatorMatrix Q 1 := (Q2.operatorMatrix Q).toLinearEquiv.map_smul (c:ℂ) 1
      _ = _ := congrArg ((c:ℂ) • ·) (Q2.operatorMatrix Q).map_one
  calc
    W (z*qElt) = W z * W qElt := W.map_mul z qElt
    _ = ((c:ℂ) • 1) * W qElt := congrArg (· * W qElt) hz'
    _ = (c:ℂ) • W qElt := (Matrix.smul_mul _ _ _).trans (congrArg ((c:ℂ) • ·) (one_mul (W qElt)))
    _ = M := hck.symm

theorem cliffordEmbedding_range_lt_q2 (hf : 1 < residueDegree F)
    (ψ₀ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring ψ₀)
    (hi : (ψ₀ 1 : ℂ) = Complex.I) (b : Q2.G Q ψ₀ h₀ →* Clifford Q)
    (hb : ∀ g, (b g).val.val = Q2.weilMatrix Q ψ₀ h₀ g) :
    (j).range < b.range := by
  have incl : (j).range ≤ b.range := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨z, hz⟩ := weilMatrix_mem_q2_range F n ψ hψ he hn ψ₀ h₀ hi g
    exact ⟨z, Subtype.ext (Subtype.ext ((hb z).trans
      (hz.trans ((cliffordEmbedding_spec F n ψ hψ he hn).2.2 g).symm)))⟩
  obtain ⟨ι, hι, _, hlt⟩ := residue_symplectic_strict F n ψ hψ he hn hf
  obtain ⟨s, _, hs⟩ := SetLike.exists_of_lt hlt
  obtain ⟨U, _, _, outside⟩ := exists_clifford_lift_outside_weil F n ψ hψ he hn ι hι s hs
  have mem : U.val.val ∈ Set.range (fun u : Clifford Q ↦ u.val.val) := ⟨U, rfl⟩
  have factors := (congrArg (fun S : Set (Matrix (Bits Q) (Bits Q) ℂ) ↦ S U.val.val)
    (Q2.clifford_eq_scalar_mul Q ψ₀ h₀ (Nat.mul_pos hn (residueDegree_pos F)))).mp mem
  obtain ⟨c, z, hz⟩ := factors
  have decomp : cliffordScalar Q c * b z = U := by
    apply Subtype.ext
    apply Subtype.ext
    change ((c : ℂ) • 1) * (b z).val.val = U.val.val
    exact (Matrix.smul_mul _ _ _).trans
      ((congrArg ((c : ℂ) • ·) ((one_mul _).trans (hb z))).trans hz.symm)
  have kill : πQ (cliffordScalar Q c) = 1 :=
    (QuotientGroup.eq_one_iff (N := cliffordScalars Q) _).mpr ⟨c, rfl⟩
  have proj : πQ (b z) = πQ U := calc
    _ = 1 * πQ (b z) := (one_mul _).symm
    _ = πQ (cliffordScalar Q c) * πQ (b z) := congrArg (· * πQ (b z)) kill.symm
    _ = πQ (cliffordScalar Q c * b z) := ((πQ).map_mul _ _).symm
    _ = πQ U := congrArg (πQ) decomp
  refine SetLike.lt_iff_le_and_exists.mpr ⟨incl, b z, ⟨z, rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  exact outside ⟨g, (congrArg (πQ) hg).trans proj⟩

end Char2Theta.Dyadic.Unramified

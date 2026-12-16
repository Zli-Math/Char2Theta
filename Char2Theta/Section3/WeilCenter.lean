import Char2Theta.Section3.CongruenceOrder

/-! # 整个 Weil 像的中心（定理 3.3）
中心取在原格表示的算子像中，再沿子群的包含映入同一个可逆算子群。
偶分歧时，模二标签理想的平方为零，实际模二同余像中的算子两两交换。 -/

set_option autoImplicit false

namespace Char2Theta.Dyadic
noncomputable section

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Complex scalar multiplication commutes with every invertible lattice endomorphism. -/
theorem latticeScalar_commute (z : ℂˣ) (u : (Module.End ℂ (LocalLatticeSpace F n))ˣ) :
    Commute (latticeScalar F n z) u := by
  exact Units.ext (Algebra.commutes (z : ℂ) u.val)

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- Scalar conjugation fixes all Pauli labels; their faithful symplectic action detects reduction. -/
theorem tauL_scalar_modTwo (g : metaplecticK F n ψ hψ) (z : ℂˣ)
    (hg : (tauL F n ψ hψ).asGroupHom g = latticeScalar F n z) :
    metaplecticReductionTwo F n ψ hψ g = 1 := by
  let k := symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
    (metaplecticIntegralProjection F n ψ hψ g)
  have he : symplecticAction (R (Integers F)) n k = 1 := by
    refine DFunLike.ext _ _ (fun v ↦ ?_)
    obtain ⟨h, hh⟩ := fullPauliLabel_surjective F n ψ hψ (Multiplicative.ofAdd v)
    let ρ := (fullPauliRepresentation F n ψ hψ).asGroupHom
    let u := (tauL F n ψ hψ).asGroupHom g
    let h' := fullPauliSymplectic F n ψ hψ (metaplecticIntegralProjection F n ψ hψ g) h
    have hc : u * ρ h = ρ h' * u :=
      (mul_inv_eq_iff_eq_mul).mp (tauL_fullPauli_conjugate F n ψ hψ g h)
    have hu : Commute u (ρ h) :=
      (congrArg (fun t ↦ Commute t (ρ h)) hg).mpr (latticeScalar_commute F n z (ρ h))
    have hvu : ρ h' = ρ h := mul_right_cancel (hc.symm.trans hu.eq)
    have ha := fullPauliRepresentation_injective F n ψ hψ (congrArg Units.val hvu)
    have hl := congrArg (fun x ↦ (fullPauliLabel F n ψ hψ x).toAdd) ha
    have hr := fullPauliSymplectic_label F n ψ hψ
      (metaplecticIntegralProjection F n ψ hψ g) h
    have hv : (fullPauliLabel F n ψ hψ h).toAdd = v :=
      congrArg Multiplicative.toAdd hh
    calc
      symplecticAction (R (Integers F)) n k v =
          symplecticAction (R (Integers F)) n k (fullPauliLabel F n ψ hψ h).toAdd :=
        congrArg (symplecticAction (R (Integers F)) n k) hv.symm
      _ = (fullPauliLabel F n ψ hψ h).toAdd := hr.symm.trans hl
      _ = v := hv
  change k = 1
  apply Subtype.ext
  change k.val = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (R (Integers F)))
  have hm := congrArg (LinearMap.toMatrix (symplecticBasis (R (Integers F)) n)
    (symplecticBasis (R (Integers F)) n)) he
  simpa only [symplecticAction_matrix, LinearMap.toMatrix_one] using hm

/-- Apply Schur's lemma to the finite-dimensional irreducible original lattice representation. -/
theorem latticeWeilImage_central_isScalar (g : latticeWeilImage F n ψ hψ)
    (hg : g ∈ Subgroup.center (latticeWeilImage F n ψ hψ)) :
    ∃ z : ℂˣ, g.val = latticeScalar F n z := by
  let τ : Representation ℂ (metaplecticK F n ψ hψ) (LocalLatticeSpace F n) := tauL F n ψ hψ
  let T : Representation.IntertwiningMap τ τ :=
    { toLinearMap := g.val.val
      isIntertwining' := fun k ↦ congrArg (fun u ↦ u.val.val)
        ((Subgroup.mem_center_iff.mp hg) (τ.asGroupHom.rangeRestrict k)).symm }
  have : Representation.IsIrreducible (k := ℂ) (G := metaplecticK F n ψ hψ)
      (V := LocalLatticeSpace F n) τ := tauL_isIrreducible F n ψ hψ
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (k := ℂ) (G := metaplecticK F n ψ hψ) (V := LocalLatticeSpace F n) (ρ := τ)).surjective T
  have he : algebraMap ℂ (Module.End ℂ (LocalLatticeSpace F n)) c = g.val.val :=
    congrArg (fun f : Representation.IntertwiningMap τ τ ↦ f.toLinearMap) hc
  have : Nontrivial (LocalLatticeSpace F n) := (latticeEquivFinite F n).toEquiv.nontrivial
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact g.val.ne_zero (he.symm.trans (map_zero _))
  exact ⟨Units.mk0 c hc0, Units.ext he.symm⟩

/-- Theorem 3.3 (center): the central operators in the full image are exactly the level-two scalars. -/
theorem latticeWeilImage_center (hn : 0 < n) :
    (Subgroup.center (latticeWeilImage F n ψ hψ)).map (latticeWeilImage F n ψ hψ).subtype =
      (rootsOfUnity (congruenceScalarOrder F) ℂ).map (latticeScalar F n) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨z, hz⟩ := latticeWeilImage_central_isScalar F n ψ hψ g hg
    obtain ⟨k, hk⟩ := g.property
    have hs := hk.trans hz
    have hlevel : latticeScalar F n z ∈ latticeWeilLevelTwoOperators F n ψ hψ :=
      ⟨k, tauL_scalar_modTwo F n ψ hψ k z hs, hs⟩
    exact ⟨z, (latticeWeilLevelTwo_scalar_iff F n ψ hψ hn z).mp hlevel, hz.symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, _, hk⟩ := (latticeWeilLevelTwo_scalar_iff F n ψ hψ hn z).mpr hz
    refine ⟨⟨latticeScalar F n z, k, hk⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro u
    exact Subtype.ext (latticeScalar_commute F n z u.val).eq.symm

/-- For even ramification the square of the ideal of Pauli labels in O/(2) vanishes. -/
theorem residueIdealLayer_half_sq_of_even
    {K : Type*} [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
    (he : Even (ramificationIndex (Integers K))) :
    residueIdealLayer K (ramificationIndex (Integers K) / 2) ^ 2 = ⊥ := by
  rw [residueIdealLayer, ← Ideal.map_pow, ← pow_mul, Nat.div_mul_cancel he.two_dvd,
    ← rationalIdeal_two K, Ideal.map_quotient_self]

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
/-- For even ramification the Pauli commutation phase is trivial on all pairs of J-labels. -/
theorem pauliJ_isMulCommutative_of_even (he : Even (ramificationIndex (Integers F))) :
    IsMulCommutative (pauliJ F n ψ hψ) := by
  let J := residueIdealLayer F (ramificationIndex (Integers F) / 2)
  let X := latticePauliX F n ψ hψ
  let Z := latticePauliZ F n ψ hψ
  have hZX (a b : Fin n → R (Integers F)) (ha : ∀ i, a i ∈ J) (hb : ∀ i, b i ∈ J) :
      Commute (Z a) (X b) := by
    have hdot : dotProduct a b = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : a i * b i ∈ J ^ 2 := pow_two J ▸ Ideal.mul_mem_mul (ha i) (hb i)
      rwa [residueIdealLayer_half_sq_of_even he, Ideal.mem_bot] at hi
    have hf := finitePauliZ_mul_X F ψ hψ n a b
    rw [hdot, map_zero, sign_zero, one_smul] at hf
    apply latticeUnit_ext F n
    intro f
    change latticeEquivFinite F n ((Z a).val ((X b).val f)) =
      latticeEquivFinite F n ((X b).val ((Z a).val f))
    simpa only [Z, X, latticePauliX_finite, latticePauliZ_finite, Module.End.mul_apply] using
      (DFunLike.congr_fun hf (latticeEquivFinite F n f))
  have hXX (a b : Fin n → R (Integers F)) : Commute (X a) (X b) := by
    change latticePauliX F n ψ hψ a * latticePauliX F n ψ hψ b = _
    rw [← latticePauliX_add, add_comm, latticePauliX_add]
  have hZZ (a b : Fin n → R (Integers F)) : Commute (Z a) (Z b) := by
    change latticePauliZ F n ψ hψ a * latticePauliZ F n ψ hψ b = _
    rw [← latticePauliZ_add, add_comm, latticePauliZ_add]
  apply isMulCommutative_iff.mpr
  intro u v
  apply Subtype.ext
  obtain ⟨z, _, a, b, ha, hb, hu⟩ := (mem_pauliJ_iff F n ψ hψ _).mp u.property
  obtain ⟨w, _, c, d, hc, hd, hv⟩ := (mem_pauliJ_iff F n ψ hψ _).mp v.property
  change u.val * v.val = v.val * u.val
  rw [hu, hv]
  apply Commute.eq
  apply Commute.mul_left
  · apply Commute.mul_left (latticeScalar_commute F n z _)
    exact ((latticeScalar_commute F n w _).symm.mul_right (hXX b d)).mul_right (hZX c b hc hb).symm
  · exact ((latticeScalar_commute F n w _).symm.mul_right (hZX a d ha hd)).mul_right (hZZ a c)

/-- The operators of the original lifted level-two subgroup commute for even ramification. -/
theorem metaplecticLevelTwo_tauL_image_isMulCommutative_of_even
    (hn : 0 < n) (he : Even (ramificationIndex (Integers F))) :
    IsMulCommutative (((metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)).map
      (tauL F n ψ hψ).asGroupHom) := by
  rw [metaplecticLevelTwo_tauL_image F n ψ hψ hn]
  exact pauliJ_isMulCommutative_of_even F n ψ hψ he

end
end Char2Theta.Dyadic

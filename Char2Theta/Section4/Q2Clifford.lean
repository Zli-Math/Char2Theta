import Char2Theta.Section3.WeilCenter

/-!
# ℚ₂ 上的格表示与式 (4.1)

这里的 `G` 是格表示的实际算子像。标准 Pauli 群沿第三章的坐标同构作用在同一格空间上。
式 (4.1) 的商映射由同一模二约化给出，中心取在实际算子群内。
-/

set_option autoImplicit false
noncomputable section

namespace Char2Theta.Dyadic.Q2
open scoped Char2Theta.Dyadic.BorelTopology

variable (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ)
  (hψ : HasConductorFour (Integers ℚ_[2]).toSubring ψ)

/-- The original finite Weil image for the base field. -/
abbrev G := latticeWeilImage ℚ_[2] n ψ hψ

/-- The coordinates of §3.1, using that the base field has degree one. -/
def standardCoordinates : FullPauli ℚ_[2] n ψ hψ ≃* Pauli n :=
  let ranks := (congrArg (· * n) (Module.finrank_self ℚ_[2])).trans (one_mul n)
  (congrArg (fun m ↦ FullPauli ℚ_[2] n ψ hψ ≃* Pauli m) ranks).mp
    (fullPauliEquivPauli ℚ_[2] ψ hψ n)

/-- The standard Pauli group acting on the original lattice space. -/
def pauliOperator : Pauli n →* (Module.End ℂ (LocalLatticeSpace ℚ_[2] n))ˣ :=
  (fullPauliRepresentation ℚ_[2] n ψ hψ).asGroupHom.comp
    (standardCoordinates n ψ hψ).symm.toMonoidHom

local notation "O₂" => Integers ℚ_[2]

/-- Coefficients and label ideal in the first paragraph of §4.1. -/
theorem parameters :
  ramificationIndex O₂ = 1 ∧ residueDegree ℚ_[2] = 1 ∧
    residueIdealLayer ℚ_[2] (ramificationIndex O₂ / 2) = ⊤ ∧
    Nonempty (R O₂ ≃+* F₂) ∧ Nonempty (A O₂ ≃+* ZMod 4) := by
  have hef : ramificationIndex O₂ * residueDegree ℚ_[2] = 1 :=
    (degree_eq_ramificationIndex_mul_residueDegree ℚ_[2]).symm.trans (Module.finrank_self _)
  have he := Nat.eq_one_of_mul_eq_one_right hef
  have hf := Nat.eq_one_of_mul_eq_one_left hef
  have hq : residueCard ℚ_[2] = 2 := by rw [residueCard_eq_two_pow, hf, pow_one]
  have hr : Fintype.card (R O₂) = 2 := by
    rw [← Nat.card_eq_fintype_card, card_R, hq, he, pow_one]
  have ha : Fintype.card (A O₂) = 4 := by
    rw [← Nat.card_eq_fintype_card, card_A, hq, he]
    decide
  refine ⟨he, hf, ?_, ⟨(ZMod.ringEquiv (R O₂) hr).symm⟩, ⟨(ZMod.ringEquiv (A O₂) ha).symm⟩⟩
  simp [residueIdealLayer, he, Ideal.map_top]

/-- The actual kernel as a subgroup of the ambient invertible lattice operators. -/
theorem pauli_kernel (hn : 0 < n) :
  ((latticeWeilReduction ℚ_[2] n ψ hψ).ker.map (G n ψ hψ).subtype) =
    (pauliOperator n ψ hψ).range := by
  rw [latticeWeilReduction_exact, ← latticeWeilLevelTwoOperators_eq,
    latticeWeilLevelTwoOperators_eq_pauliJ ℚ_[2] n ψ hψ hn]
  have allLabels : heisenbergScaledSubgroup O₂ n (congruenceUniformizerPower ℚ_[2])
      (congruenceCentralIdeal ℚ_[2]) (congruenceUniformizerPower_sq_mem ℚ_[2]) = ⊤ := by
    apply top_unique
    intro g _
    refine ⟨g.label, g.central, ?_, ?_⟩
    · simp [congruenceCentralIdeal, parameters.1]
    · simp [congruenceUniformizerPower, parameters.1]
  let deep := QuotientGroup.mk' (heisenbergDeepSubgroup O₂ n)
  let central := QuotientGroup.mk' (heisenbergCentralKernel ℚ_[2] n ψ hψ)
  let coords := standardCoordinates n ψ hψ
  let m := coords.toMonoidHom.comp (central.comp deep)
  have onto : Function.Surjective m := coords.surjective.comp
    ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _))
  have pullback : (pauliOperator n ψ hψ).comp m =
      (heisenbergLatticeRepresentation ℚ_[2] n ψ hψ).asGroupHom := by
    apply MonoidHom.ext
    intro g
    change (fullPauliRepresentation ℚ_[2] n ψ hψ).asGroupHom
      (coords.symm (coords (central (deep g)))) = _
    rw [coords.symm_apply_apply]
    apply Units.ext
    rfl
  rw [pauliJ, allLabels, ← MonoidHom.range_eq_map, ← pullback, MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr onto, ← MonoidHom.range_eq_map]

/-- Both arrows of the short exact sequence have their specified operator and reduction meanings. -/
theorem equation_4_1 (hn : 0 < n) :
  ∃ (ι : Pauli n →* G n ψ hψ) (p : G n ψ hψ →* K F₂ n),
    (G n ψ hψ).subtype.comp ι = pauliOperator n ψ hψ ∧
    (symplecticMap n (algebraMap F₂ (R O₂))).comp p = latticeWeilReduction ℚ_[2] n ψ hψ ∧
    Function.Injective ι ∧ Function.MulExact ι p ∧ Function.Surjective p := by
  let ρ := pauliOperator n ψ hψ
  let r := latticeWeilReduction ℚ_[2] n ψ hψ
  have hk : r.ker.map (G n ψ hψ).subtype = ρ.range := pauli_kernel n ψ hψ hn
  have hle : ρ.range ≤ G n ψ hψ := hk ▸ Subgroup.map_subtype_le r.ker
  let ι := ρ.codRestrict (G n ψ hψ) (fun x ↦ hle ⟨x, rfl⟩)
  have faithful : Function.Injective ι := by
    intro x y h
    apply (standardCoordinates n ψ hψ).symm.injective
    apply fullPauliRepresentation_injective ℚ_[2] n ψ hψ
    exact congrArg (fun u : G n ψ hψ ↦ u.val.val) h
  let b := Classical.choice parameters.2.2.2.1
  let t := symplecticMap n b.toRingHom
  let c := symplecticMap n (algebraMap F₂ (R O₂))
  have inverse : Function.LeftInverse c t := by
    intro m
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change algebraMap F₂ (R O₂) (b (m.val i j)) = m.val i j
    rw [RingHom.ext_zmod (algebraMap F₂ (R O₂)) b.symm.toRingHom]
    exact b.symm_apply_apply _
  refine ⟨ι, t.comp r, rfl, MonoidHom.ext (fun g ↦ inverse (r g)), faithful, ?_,
    (local_symplecticMap_surjective n b.toRingHom b.surjective).comp
      (latticeWeilReduction_surjective ℚ_[2] n ψ hψ)⟩
  apply MonoidHom.mulExact_iff.mpr
  rw [MonoidHom.ker_comp_of_injective r t inverse.injective]
  apply Subgroup.map_injective (G n ψ hψ).subtype_injective
  rw [MonoidHom.map_range]
  exact hk

/-- The center of the whole operator image inside the same general linear group. -/
theorem center_eq_mu4 (hn : 0 < n) :
  (Subgroup.center (G n ψ hψ)).map (G n ψ hψ).subtype =
    (rootsOfUnity 4 ℂ).map (latticeScalar ℚ_[2] n) := by
  simpa only [G, congruenceScalarOrder, parameters.1, Nat.not_even_one, if_false] using
    latticeWeilImage_center ℚ_[2] n ψ hψ hn

end Char2Theta.Dyadic.Q2

import Char2Theta.Section4.Q2Kernel

/-!
# 模四覆盖的矩阵像与非分歧扩张

§4.1.2 末表列出 ℚ₂ 上一、二比特的维数与群阶，并判别何时格表示忠实。
§4.2 用第三章的对偶二元坐标，把非分歧 Weil 像放入相应的酉 Clifford 群；
其到剩余域辛群的约化以整个 Pauli 群为核。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic
open scoped Char2Theta.Dyadic.BorelTopology

namespace Q2
variable (ψ : AddChar ℚ_[2] ℂˣ) (hψ : HasConductorFour (Integers ℚ_[2]).toSubring ψ)

/-- Dimension, cover order, image order and kernel order in the columns of the §4.1.2 table. -/
def latticeOrderRow (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (Module.finrank ℂ (LocalLatticeSpace ℚ_[2] n), Nat.card (levelFourExtension ℚ_[2] n ψ hψ),
    Nat.card (G n ψ hψ), Nat.card (levelFourTau ℚ_[2] n ψ hψ).asGroupHom.ker)

/-- Both rows of the table following Proposition 4.1, in the printed column order. -/
theorem small_rank_table :
    latticeOrderRow ψ hψ 1 = (2, 96, 96, 1) ∧
    latticeOrderRow ψ hψ 2 = (4, 1474560, 46080, 32) := by
  have binaryCard (r : ℕ) : Nat.card (Multiplicative (Fin r → ZMod 2)) = 2 ^ r := by
    change Nat.card (Fin r → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have row (n : ℕ) (hn : 0 < n) :
      let s := 2 ^ (n ^ 2) * ∏ j ∈ Finset.range n, (2 ^ (2 * (j + 1)) - 1)
      latticeOrderRow ψ hψ n =
        (2 ^ n, 2 ^ (n * (2 * n + 1) + 1) * s, 2 ^ (2 * n + 2) * s, 2 ^ (2 * n ^ 2 - n - 1)) := by
    obtain ⟨hE, hG⟩ := level_four_orders n ψ hψ hn
    have hs := symplectic_card_finite_field F₂ n
    simp only [Nat.card_zmod] at hs
    have dim : Module.finrank ℂ (LocalLatticeSpace ℚ_[2] n) = 2 ^ n :=
      (localLatticeSpace_finrank ℚ_[2] n).trans (by
        rw [parameters.1, one_mul, residueCard_eq_two_pow, parameters.2.1, pow_one])
    have hk := Nat.card_congr (Classical.choice (proposition_4_1_rank n ψ hψ hn)).toEquiv
    exact congrArg₂ Prod.mk dim (congrArg₂ Prod.mk (hE.trans (congrArg (_ * ·) hs))
      (congrArg₂ Prod.mk (hG.trans (congrArg (_ * ·) hs)) (hk.trans (binaryCard _))))
  exact ⟨(row 1 (by decide)).trans (by decide), (row 2 (by decide)).trans (by decide)⟩

/-- Among positive ranks the representation of the mod-four cover is faithful precisely at one. -/
theorem levelFourTau_injective_iff (n : ℕ) (hn : 0 < n) :
    Function.Injective (levelFourTau ℚ_[2] n ψ hψ).asGroupHom ↔ n = 1 := by
  have binaryCard (r : ℕ) : Nat.card (Multiplicative (Fin r → ZMod 2)) = 2 ^ r := by
    change Nat.card (Fin r → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hk := (Nat.card_congr (Classical.choice (proposition_4_1_rank n ψ hψ hn)).toEquiv).trans
    (binaryCard _)
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_card, hk]
  constructor
  · intro h
    by_contra hn'
    have hn₂ : 2 ≤ n := by omega
    have sq : 2 * n ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right n hn₂
    have pos : 2 * n ^ 2 - n - 1 ≠ 0 := by omega
    exact (one_lt_pow₀ (show (1 : ℕ) < 2 by decide) pos).ne' h
  · rintro rfl
    decide

/-- Starting with two qubits the actual matrix image has strictly smaller order than the cover. -/
theorem weilImage_card_lt_cover (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (G n ψ hψ) < Nat.card (levelFourExtension ℚ_[2] n ψ hψ) := by
  obtain ⟨hE, hG⟩ := level_four_orders n ψ hψ (by omega)
  rw [hE, hG]
  apply Nat.mul_lt_mul_of_pos_right _ Nat.card_pos
  apply Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ))
  have h := Nat.mul_le_mul_left (2 * n + 1) hn
  nlinarith

end Q2

namespace Unramified
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  (he : ramificationIndex (Integers F) = 1)
local notation "Q" => n * residueDegree F
local notation "G₀" => latticeWeilImage F n ψ hψ

/-- Dual binary coordinates from §3.1 for Pauli labels and lattice functions, with nf qubits. -/
def coordinates : (FullPauli F n ψ hψ ≃* Pauli Q) ×
    (LocalLatticeSpace F n ≃ₗ[ℂ] Pauli.Hilbert Q) :=
  let h : degree F * n = Q := by rw [degree_eq_ramificationIndex_mul_residueDegree, he, one_mul, Nat.mul_comm]
  h ▸ (⟨fullPauliEquivPauli F ψ hψ n, latticePauliEquiv F n⟩ :
    (FullPauli F n ψ hψ ≃* Pauli (degree F * n)) ×
    (LocalLatticeSpace F n ≃ₗ[ℂ] Pauli.Hilbert (degree F * n)))

/-- The actual reduction of a Weil operator to the residue-field symplectic group. -/
def reduction : G₀ →* K (Residue F) n :=
  (symplecticMap n (unramifiedREquivResidue F he).toRingHom).comp (latticeWeilReduction F n ψ hψ)

/-- Matrix of the given Weil operator in the dual binary Schrödinger coordinates. -/
def weilMatrix : G₀ →* Matrix (Bits Q) (Bits Q) ℂ :=
  let T := ((coordinates F n ψ hψ he).2.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'
  T.toRingHom.toMonoidHom.comp ((Units.coeHom _).comp (G₀).subtype)

/-- The kernel in the ambient lattice operators is the whole Pauli operator group. -/
theorem reduction_kernel (hn : 0 < n) :
    (reduction F n ψ hψ he).ker.map (G₀).subtype = fullPauliOperatorGroup F n ψ hψ := by
  let e := unramifiedREquivResidue F he
  have inj : Function.Injective (symplecticMap n e.toRingHom) := by
    intro x y h
    exact Subtype.ext (Matrix.map_injective (f := e.toRingHom) e.injective (congrArg Subtype.val h))
  rw [reduction, MonoidHom.ker_comp_of_injective _ _ inj, latticeWeilReduction_exact,
    ← latticeWeilLevelTwoOperators_eq, latticeWeilLevelTwoOperators_eq_pauliJ F n ψ hψ hn]
  have allLabels : heisenbergScaledSubgroup (Integers F) n (congruenceUniformizerPower F)
      (congruenceCentralIdeal F) (congruenceUniformizerPower_sq_mem F) = ⊤ := by
    apply top_unique
    intro g _
    refine ⟨g.label, g.central, ?_, ?_⟩
    · simp [congruenceCentralIdeal, he]
    · simp [congruenceUniformizerPower, he]
  let q := (QuotientGroup.mk' (heisenbergCentralKernel F n ψ hψ)).comp
    (QuotientGroup.mk' (heisenbergDeepSubgroup (Integers F) n))
  have onto : Function.Surjective q :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have pullback : (fullPauliRepresentation F n ψ hψ).asGroupHom.comp q =
      (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom := by
    ext g : 1
    exact Units.ext rfl
  rw [pauliJ, allLabels, ← MonoidHom.range_eq_map, ← pullback, MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr onto, ← MonoidHom.range_eq_map, fullPauliOperatorGroup]

/-- Short exact sequence in §4.2 with its specified Pauli action and residue arrow. -/
theorem pauli_exact (hn : 0 < n) :
    ∃ ι : Pauli Q →* G₀,
      (∀ x : FullPauli F n ψ hψ, (ι ((coordinates F n ψ hψ he).1 x)).val =
        (fullPauliRepresentation F n ψ hψ).asGroupHom x) ∧
      Function.Injective ι ∧ Function.MulExact ι (reduction F n ψ hψ he) ∧
        Function.Surjective (reduction F n ψ hψ he) := by
  let e := (coordinates F n ψ hψ he).1
  let ρ := (fullPauliRepresentation F n ψ hψ).asGroupHom
  let p := reduction F n ψ hψ he
  have hk : p.ker.map (G₀).subtype = ρ.range := reduction_kernel F n ψ hψ he hn
  have le : ρ.range ≤ G₀ := hk ▸ Subgroup.map_subtype_le p.ker
  let i := (ρ.codRestrict G₀ fun x ↦ le ⟨x, rfl⟩).comp e.symm.toMonoidHom
  have spec (x : FullPauli F n ψ hψ) : (i (e x)).val = ρ x :=
    congrArg ρ (e.symm_apply_apply x)
  refine ⟨i, spec, ?_, ?_, (local_symplecticMap_surjective n _
    (unramifiedREquivResidue F he).surjective).comp (latticeWeilReduction_surjective F n ψ hψ)⟩
  · intro x y h
    exact e.symm.injective (fullPauliRepresentation_injective F n ψ hψ
      (congrArg (fun z : G₀ ↦ z.val.val) h))
  · apply MonoidHom.mulExact_iff.mpr
    apply Subgroup.map_injective (G₀).subtype_injective
    rw [hk, MonoidHom.map_range]
    change ρ.range = (ρ.comp e.symm.toMonoidHom).range
    have onto : Function.Surjective e.symm.toMonoidHom := e.symm.surjective
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr onto, ← MonoidHom.range_eq_map]

/-- In the chosen coordinates each Pauli operator has its standard matrix. -/
theorem pauli_matrix (x : FullPauli F n ψ hψ) :
    LinearMap.toMatrixAlgEquiv' (((coordinates F n ψ hψ he).2.conjAlgEquiv ℂ)
      (fullPauliRepresentation F n ψ hψ x)) =
      Pauli.matrix ((coordinates F n ψ hψ he).1 x) := by
  let C (m : ℕ) := (FullPauli F n ψ hψ ≃* Pauli m) ×
    (LocalLatticeSpace F n ≃ₗ[ℂ] Pauli.Hilbert m)
  let original : C (degree F * n) := ⟨fullPauliEquivPauli F ψ hψ n, latticePauliEquiv F n⟩
  have transport (m : ℕ) (h : degree F * n = m) :
      let t : C m := h ▸ original
      LinearMap.toMatrixAlgEquiv' ((t.2.conjAlgEquiv ℂ) (fullPauliRepresentation F n ψ hψ x)) =
        Pauli.matrix (t.1 x) := by
    subst m
    apply Matrix.toLinAlgEquiv'.injective
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    apply LinearMap.ext
    intro v
    obtain ⟨f, rfl⟩ := (latticePauliEquiv F n).surjective v
    change latticePauliEquiv F n ((fullPauliRepresentation F n ψ hψ x)
      ((latticePauliEquiv F n).symm (latticePauliEquiv F n f))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact latticePauliEquiv_intertwines F n ψ hψ x f
  exact transport Q (by rw [degree_eq_ramificationIndex_mul_residueDegree, he, one_mul, Nat.mul_comm])

/-- The actual Weil matrices form a finite subgroup of the nf-qubit unitary Clifford group. -/
theorem clifford_inclusion (hn : 0 < n) :
    ∃ j : G₀ →* Clifford Q, Function.Injective j ∧ (j.range : Set (Clifford Q)).Finite ∧
      ∀ g, (j g).val.val = weilMatrix F n ψ hψ he g := by
  let ρ := weilMatrix F n ψ hψ he
  let e := (coordinates F n ψ hψ he).1
  let p := reduction F n ψ hψ he
  obtain ⟨i, spec, _, hex, _⟩ := pauli_exact F n ψ hψ he hn
  have hPi (x : Pauli Q) : ρ (i x) = Pauli.matrix x := by
    obtain ⟨y, rfl⟩ := e.surjective x
    change LinearMap.toMatrixAlgEquiv' (((coordinates F n ψ hψ he).2.conjAlgEquiv ℂ)
      (i (e y)).val.val) = _
    rw [spec y]
    exact pauli_matrix F n ψ hψ he y
  have cov (g : G₀) (x : Pauli Q) :
      ∃ y : Pauli Q, ρ g * Pauli.matrix x = Pauli.matrix y * ρ g := by
    have hx := (hex (i x)).mpr ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (hex (g * i x * g⁻¹)).mp (by simp [hx])
    exact ⟨y, by simpa only [map_mul, hPi] using congrArg ρ ((eq_mul_inv_iff_mul_eq.mp hy).symm)⟩
  have hc : Nat.card (G₀) ≠ 0 := by
    rw [(corollary_3_4_relative_orders F n ψ hψ hn).2.2, congruenceScalarOrder, he,
      if_neg Nat.not_even_one, residueCard_eq_two_pow]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (pow_ne_zero _ (by decide))))
      Nat.card_pos.ne'
  letI : Finite (G₀) := Nat.finite_of_card_ne_zero hc
  let u := ρ.codRestrict (Matrix.unitaryGroup (Bits Q) ℂ) fun g ↦
    Q2.unitary_of_pauli_covariance Q (ρ g) _ hc
      (by rw [← map_pow, pow_card_eq_one', map_one]) (cov g)
  have ui : u.comp i = Pauli.unitaryHom Q := MonoidHom.ext fun x ↦ Subtype.ext (hPi x)
  have image : p.ker.map u = Pauli.operatorGroup Q := by
    rw [hex.monoidHom_ker_eq, MonoidHom.map_range, ui]
    rfl
  have norm := p.ker.le_normalizer_map u
  rw [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, image] at norm
  let j := u.codRestrict (Clifford Q) fun g ↦ norm ⟨g, rfl⟩
  refine ⟨j, ?_, Set.finite_range j, fun _ ↦ rfl⟩
  intro g h eq
  apply Subtype.ext
  apply Units.ext
  apply ((coordinates F n ψ hψ he).2.conjAlgEquiv ℂ).injective
  exact LinearMap.toMatrixAlgEquiv'.injective (congrArg (fun v : Clifford Q ↦ v.val.val) eq)

end Unramified
end Char2Theta.Dyadic

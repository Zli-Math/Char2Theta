import Char2Theta.Section4.Q2Clifford

/-!
# ℚ₂ 上的 Weil 像、共轭作用与 Clifford 群

在第三章的 Schrödinger 坐标中比较两群的实际矩阵。Pauli 共轭作用给出
Weil 像模中心与中心逐点固定自同构群的同构，并确定 Clifford 群的标量分解和射影商。
-/
set_option autoImplicit false
noncomputable section

namespace Char2Theta.Dyadic.Q2
open scoped Char2Theta.Dyadic.BorelTopology
variable (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ)
  (hψ : HasConductorFour (Integers ℚ_[2]).toSubring ψ)

/-- The lattice Schrödinger coordinates for the degree-one field. -/
def standardSpace : LocalLatticeSpace ℚ_[2] n ≃ₗ[ℂ] Pauli.Hilbert n :=
  let ranks := (congrArg (· * n) (Module.finrank_self ℚ_[2])).trans (one_mul n)
  (congrArg (fun m ↦ LocalLatticeSpace ℚ_[2] n ≃ₗ[ℂ] Pauli.Hilbert m) ranks).mp
    (latticePauliEquiv ℚ_[2] n)

/-- Matrix of an original lattice operator in these coordinates. -/
def operatorMatrix : Module.End ℂ (LocalLatticeSpace ℚ_[2] n) ≃ₐ[ℂ]
    Matrix (Bits n) (Bits n) ℂ :=
  ((standardSpace n).conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

/-- The finite Weil image acting on qubit coordinates. -/
def weilMatrix : G n ψ hψ →* Matrix (Bits n) (Bits n) ℂ :=
  (operatorMatrix n).toRingHom.toMonoidHom.comp ((Units.coeHom _).comp (G n ψ hψ).subtype)

/-- Quotient by the scalar center identified by `center_eq_mu4`. -/
abbrev ProjectiveG := G n ψ hψ ⧸ Subgroup.center (G n ψ hψ)

/-- The standard lattice Pauli operators are the original unitary Pauli matrices. -/
theorem operatorMatrix_pauli (x : Pauli n) :
  operatorMatrix n (pauliOperator n ψ hψ x).val = Pauli.matrix x := by
  let L := ↥(LocalLatticeSpace ℚ_[2] n)
  let P := FullPauli ℚ_[2] n ψ hψ
  let r := fullPauliRepresentation ℚ_[2] n ψ hψ
  have transport (a b : ℕ) (h : a = b) (S : L ≃ₗ[ℂ] Pauli.Hilbert a)
      (e : P ≃* Pauli a) (g : P) (f : L)
      (law : S (r g f) = Pauli.representation a (e g) (S f)) :
      let T := (congrArg (fun m ↦ L ≃ₗ[ℂ] Pauli.Hilbert m) h).mp S
      let d := (congrArg (fun m ↦ P ≃* Pauli m) h).mp e
      T (r g f) = Pauli.representation b (d g) (T f) := by
    subst b
    exact law
  let e := standardCoordinates n ψ hψ
  let S := standardSpace n
  apply Matrix.toLinAlgEquiv'.injective
  unfold operatorMatrix
  rw [AlgEquiv.trans_apply]
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  apply LinearMap.ext
  intro v
  obtain ⟨f, rfl⟩ := S.surjective v
  change S (r (e.symm x) (S.symm (S f))) = Pauli.representation n x (S f)
  rw [S.symm_apply_apply]
  have h : S (r (e.symm x) f) = Pauli.representation n (e (e.symm x)) (S f) :=
    transport (degree ℚ_[2] * n) n ((congrArg (· * n) (Module.finrank_self ℚ_[2])).trans (one_mul n))
      (latticePauliEquiv ℚ_[2] n) (fullPauliEquivPauli ℚ_[2] ψ hψ n) (e.symm x) f
      (latticePauliEquiv_intertwines ℚ_[2] n ψ hψ (e.symm x) f)
  simpa using h

/-- Orders from the two actual exact sequences (4.1) and (1.1). -/
theorem card_weilImage (hn : 0 < n) :
  Nat.card (G n ψ hψ) = 4 * Nat.card (ProjectiveClifford n) := by
  have cardExact {A B C : Type} [Group A] [Group B] [Group C]
      (i : A →* B) (p : B →* C) (hi : Function.Injective i) (hex : Function.MulExact i p)
      (hs : Function.Surjective p) : Nat.card B = Nat.card C * Nat.card A := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hs).toEquiv,
      hex.monoidHom_ker_eq, ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  obtain ⟨i, p, _, _, hi, hex, hs⟩ := equation_4_1 n ψ hψ hn
  obtain ⟨hi', hex', hs'⟩ := equation_1_1 n
  rw [cardExact i p hi hex hs, cardExact _ _ hi' hex' hs',
    Nat.card_congr (Pauli.normalFormEquiv n), Nat.card_prod]
  change Nat.card (K F₂ n) * (Nat.card (Labels n) * Nat.card (ZMod 4)) =
    4 * (Nat.card (K F₂ n) * Nat.card (Labels n))
  rw [Nat.card_eq_fintype_card (α := ZMod 4), ZMod.card]
  ac_rfl

open scoped ComplexOrder

/-- A finite-order matrix intertwining the Pauli operators preserves their Hermitian form. -/
theorem unitary_of_pauli_covariance (M : Matrix (Bits n) (Bits n) ℂ) (k : ℕ) (hk : k ≠ 0)
    (hpow : M ^ k = 1) (hcov : ∀ x : Pauli n, ∃ y : Pauli n, M * Pauli.matrix x = Pauli.matrix y * M) :
  M ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  let c := (star M * M) 0 0
  have gram : star M * M = c • 1 := by
    apply Pauli.commutant_scalar
    intro x
    obtain ⟨y, h⟩ := hcov x
    have hx : Pauli.matrix x * star (Pauli.matrix x) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Pauli.matrix_unitary x)
    have hy : star (Pauli.matrix y) * Pauli.matrix y = 1 :=
      Matrix.UnitaryGroup.star_mul_self (Pauli.unitaryHom n y)
    have hc := congrArg (fun T ↦ star T * T) h
    rw [star_mul, star_mul, mul_assoc (star M), ← mul_assoc (star (Pauli.matrix y)),
      hy, one_mul] at hc
    calc
      _ = (Pauli.matrix x * star (Pauli.matrix x)) * (star M * M * Pauli.matrix x) := by
        rw [hx, one_mul]
      _ = Pauli.matrix x * ((star (Pauli.matrix x) * star M) * (M * Pauli.matrix x)) := by
        simp only [mul_assoc]
      _ = _ := by rw [hc]
  have powers (j : ℕ) : star (M ^ j) * M ^ j = c ^ j • 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, star_mul, pow_succ, mul_assoc (star M), ← mul_assoc (star (M ^ j)),
        ih, Matrix.smul_mul, one_mul, Matrix.mul_smul, gram, smul_smul]
  have hk' := powers k
  rw [hpow, star_one, one_mul] at hk'
  have hc : c ^ k = 1 := by
    simpa using (congrArg (fun T : Matrix (Bits n) (Bits n) ℂ ↦ T 0 0) hk').symm
  have hc0 : 0 ≤ c := (Matrix.posSemidef_conjTranspose_mul_self M).diag_nonneg
  have hr : (c.re : ℂ) = c :=
    Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hc0).2)
  have hrpow : c.re ^ k = 1 := by
    rw [← hr] at hc
    exact_mod_cast hc
  have h1 := (pow_eq_one_iff_of_nonneg (Complex.nonneg_iff.mp hc0).1 hk).mp hrpow
  rw [Matrix.mem_unitaryGroup_iff', gram, ← hr, h1, Complex.ofReal_one, one_smul]

set_option maxHeartbeats 800000 in
/-- Faithful inclusion of the actual Weil matrices in the unitary Pauli normalizer. -/
theorem exists_clifford_inclusion (hn : 0 < n) :
  ∃ j : G n ψ hψ →* Clifford n, Function.Injective j ∧
    ∀ g, (j g).val.val = weilMatrix n ψ hψ g := by
  let ρ := weilMatrix n ψ hψ
  obtain ⟨i, p, hi, _, _, hex, _⟩ := equation_4_1 n ψ hψ hn
  have hPi (x : Pauli n) : ρ (i x) = Pauli.matrix x := by
    change operatorMatrix n ((G n ψ hψ).subtype.comp i x).val = _
    rw [hi, operatorMatrix_pauli]
  have cov (g : G n ψ hψ) (x : Pauli n) :
      ∃ y : Pauli n, ρ g * Pauli.matrix x = Pauli.matrix y * ρ g := by
    have hx := (hex (i x)).mpr ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (hex (g * i x * g⁻¹)).mp (by simp [hx])
    have h := congrArg ρ ((eq_mul_inv_iff_mul_eq.mp hy).symm)
    exact ⟨y, by simpa only [map_mul, hPi] using h⟩
  have hc : Nat.card (G n ψ hψ) ≠ 0 := by
    rw [card_weilImage n ψ hψ hn]
    exact Nat.mul_ne_zero (by decide) Nat.card_pos.ne'
  let u := ρ.codRestrict (Matrix.unitaryGroup (Bits n) ℂ) (fun g ↦
    unitary_of_pauli_covariance n (ρ g) _ hc (by rw [← map_pow, pow_card_eq_one', map_one]) (cov g))
  have conjugate (g : G n ψ hψ) (x : Pauli n) :
      ∃ y : Pauli n, u g * Pauli.unitaryHom n x * (u g)⁻¹ = Pauli.unitaryHom n y := by
    obtain ⟨y, hy⟩ := cov g x
    exact ⟨y, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext hy)⟩
  have normalizes (g : G n ψ hψ) : u g ∈ Clifford n := by
    intro v
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := conjugate g x
      exact ⟨y, hy.symm⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := conjugate g⁻¹ x
      refine ⟨y, ?_⟩
      rw [map_inv, inv_inv, hx] at hy
      simpa [mul_assoc] using hy.symm
  let j := u.codRestrict (Clifford n) normalizes
  refine ⟨j, ?_, fun _ ↦ rfl⟩
  intro g h e
  apply Subtype.ext
  apply Units.ext
  exact (operatorMatrix n).injective (congrArg (fun v : Clifford n ↦ v.val.val) e)

set_option maxHeartbeats 800000 in
/-- Weil conjugation on the Pauli matrices identifies the quotient by its scalar center. -/
theorem conjugation_equiv (hn : 0 < n) :
  ∃ (j : G n ψ hψ →* Clifford n) (E : ProjectiveG n ψ hψ ≃* PauliAut n),
    (∀ g, (j g).val.val = weilMatrix n ψ hψ g) ∧
    (∀ g, E (QuotientGroup.mk g) = cliffordAction n (j g)) ∧
    ∀ g x, weilMatrix n ψ hψ g * Pauli.matrix x =
      Pauli.matrix ((E (QuotientGroup.mk g)).val x) * weilMatrix n ψ hψ g := by
  obtain ⟨j, hj, hjM⟩ := exists_clifford_inclusion n ψ hψ hn
  let φ := (cliffordAction n).comp j
  have act (g : G n ψ hψ) (x : Pauli n) :
      (j g).val * Pauli.unitaryHom n x = Pauli.unitaryHom n ((φ g).val x) * (j g).val :=
    (eq_mul_inv_iff_mul_eq.mp (cliffordAut_formula (j g) x)).symm
  obtain ⟨i, _, hi, _, _, _, _⟩ := equation_4_1 n ψ hψ hn
  have hPi (x : Pauli n) : (j (i x)).val = Pauli.unitaryHom n x := by
    apply Subtype.ext
    rw [hjM]
    change operatorMatrix n ((G n ψ hψ).subtype.comp i x).val = Pauli.matrix x
    rw [hi, operatorMatrix_pauli]
  have ker : φ.ker = Subgroup.center (G n ψ hψ) := by
    ext g
    constructor
    · intro h
      have hg : j g ∈ (cliffordAction n).ker := h
      rw [cliffordAction_ker] at hg
      refine Subgroup.mem_center_iff.mpr (fun b ↦ hj ?_)
      simpa only [map_mul] using
        (Subgroup.mem_center_iff.mp (cliffordScalars_central n hg) (j b))
    · intro h
      change φ g = 1
      apply Subtype.ext
      apply MulEquiv.ext
      intro x
      have hc := congrArg (fun b ↦ (j b).val) (Subgroup.mem_center_iff.mp h (i x))
      simp only [map_mul, Subgroup.coe_mul, hPi] at hc
      exact Pauli.matrix_injective
        (congrArg Subtype.val (mul_right_cancel ((act g x).symm.trans hc.symm)))
  letI : Nontrivial (LocalLatticeSpace ℚ_[2] n) := (standardSpace n).toEquiv.nontrivial
  have hs : Function.Injective (latticeScalar ℚ_[2] n) := by
    intro z w h
    apply Units.ext
    exact (algebraMap ℂ (Module.End ℂ (LocalLatticeSpace ℚ_[2] n))).injective
      (congrArg Units.val h)
  have hc : Nat.card φ.ker = 4 := by
    rw [ker, ← Subgroup.card_map_of_injective (K := Subgroup.center (G n ψ hψ))
      (G n ψ hψ).subtype_injective, center_eq_mu4 n ψ hψ hn,
      Subgroup.card_map_of_injective hs, Complex.card_rootsOfUnity]
  have eqcard := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [card_weilImage n ψ hψ hn, hc, Nat.card_congr (projectiveCliffordEquiv n).toEquiv] at eqcard
  haveI : Finite (PauliAut n) := Finite.of_injective _ (projectiveCliffordEquiv n).symm.injective
  have onto : Function.Surjective φ := by
    have bij := (Nat.bijective_iff_injective_and_card (QuotientGroup.kerLift φ)).mpr
      ⟨QuotientGroup.kerLift_injective φ, by omega⟩
    intro a
    obtain ⟨q, hq⟩ := bij.surjective a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective φ.ker q
    exact ⟨g, hq⟩
  refine ⟨j, QuotientGroup.liftEquiv _ onto ker.symm, hjM, fun _ ↦ rfl, ?_⟩
  intro g x
  have h := congrArg Subtype.val (act g x)
  change (j g).val.val * Pauli.matrix x = Pauli.matrix ((φ g).val x) * (j g).val.val at h
  rw [hjM] at h
  exact h

/-- The entire Clifford normalizer consists of unitary scalars times actual Weil matrices. -/
theorem clifford_eq_scalar_mul (hn : 0 < n) :
  Set.range (fun U : Clifford n ↦ U.val.val) =
    {M | ∃ (c : unitary ℂ) (g : G n ψ hψ), M = (c : ℂ) • weilMatrix n ψ hψ g} := by
  obtain ⟨j, E, hM, hE, _⟩ := conjugation_equiv n ψ hψ hn
  have scalar_product (c : unitary ℂ) (g : G n ψ hψ) :
      (cliffordScalar n c * j g).val.val = (c : ℂ) • weilMatrix n ψ hψ g := by
    change ((c : ℂ) • 1) * (j g).val.val = _
    rw [Matrix.smul_mul, one_mul, hM]
  ext M
  constructor
  · rintro ⟨U, rfl⟩
    obtain ⟨q, hq⟩ := E.surjective (cliffordAction n U)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (G n ψ hψ)) q
    have ha : cliffordAction n (j g) = cliffordAction n U := (hE g).symm.trans hq
    have hk : U * (j g)⁻¹ ∈ (cliffordAction n).ker := by
      change cliffordAction n (U * (j g)⁻¹) = 1
      rw [map_mul, map_inv, ha, mul_inv_cancel]
    rw [cliffordAction_ker] at hk
    obtain ⟨c, hc⟩ := hk
    have he : U = cliffordScalar n c * j g := mul_inv_eq_iff_eq_mul.mp hc.symm
    exact ⟨c, g, congrArg (fun V : Clifford n ↦ V.val.val) he |>.trans (scalar_product c g)⟩
  · rintro ⟨c, g, rfl⟩
    exact ⟨cliffordScalar n c * j g, scalar_product c g⟩

/-- The quotient isomorphism sends the class of each included Weil matrix to its original class. -/
theorem projective_clifford_equiv (hn : 0 < n) :
  ∃ E : ProjectiveClifford n ≃* ProjectiveG n ψ hψ,
    ∀ (g : G n ψ hψ) (U : Clifford n), U.val.val = weilMatrix n ψ hψ g →
      E (QuotientGroup.mk U) = QuotientGroup.mk g := by
  obtain ⟨j, A, hM, hA, _⟩ := conjugation_equiv n ψ hψ hn
  refine ⟨(projectiveCliffordEquiv n).trans A.symm, ?_⟩
  intro g U hU
  have he : U = j g := Subtype.ext (Subtype.ext (hU.trans (hM g).symm))
  subst U
  apply A.injective
  change A (A.symm (cliffordAction n (j g))) = _
  rw [A.apply_symm_apply, hA]

end Char2Theta.Dyadic.Q2

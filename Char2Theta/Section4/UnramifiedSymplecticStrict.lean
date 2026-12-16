import Char2Theta.Section4.FiniteImages

/-!
# 非分歧剩余域的辛标签

专著 §7.2 用格模型的 Pauli 坐标描述限制标量后的作用，比较剩余域辛群与二元辛群。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.Unramified
open scoped Char2Theta.Dyadic.BorelTopology

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ) (ψ : AddChar F ℂˣ)
  (hψ : HasConductorFour (Integers F).toSubring ψ)
  (he : ramificationIndex (Integers F) = 1)
local notation "Q" => n * residueDegree F
local notation "k" => Residue F

def residueLabelCoordinates : W k n ≃ₗ[F₂] Labels Q := by
  let e := (unramifiedREquivResidue F he).symm
  let l : k ≃ₗ[F₂] R (Integers F) :=
    LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 2) e.bijective
  let t := LinearEquiv.piCongrRight (fun _ : Fin n ↦ l)
  have dimEq : degree F * n = Q := by
    rw [degree_eq_ramificationIndex_mul_residueDegree, he, one_mul, Nat.mul_comm]
  exact dimEq ▸ ((LinearEquiv.prodComm F₂ (Fin n → k) (Fin n → k)).trans
    ((t.trans (pauliCoordinates F n)).prodCongr (t.trans (pauliDualCoordinates F ψ hψ n))))

local notation "C" => residueLabelCoordinates F n ψ hψ he

def ActsOnResidueLabels (ι : K k n →* K F₂ Q) : Prop :=
  ∀ (g : K k n) (v : W k n),
    symplecticAction F₂ Q (ι g) (C v) = C (symplecticAction k n g v)

theorem residueLabelCoordinates_pauli (x : FullPauli F n ψ hψ) :
    let v := (fullPauliLabel F n ψ hψ x).toAdd
    let e := unramifiedREquivResidue F he
    ((coordinates F n ψ hψ he).1 x).label =
      C (fun i ↦ e (v.1 i), fun i ↦ e (v.2 i)) := by
  let e := unramifiedREquivResidue F he
  let l : k ≃ₗ[F₂] R (Integers F) :=
    LinearEquiv.ofBijective (e.symm.toAddMonoidHom.toZModLinearMap 2) e.symm.bijective
  let t := LinearEquiv.piCongrRight (fun _ : Fin n ↦ l)
  let c := (LinearEquiv.prodComm F₂ (Fin n → k) (Fin n → k)).trans
    ((t.trans (pauliCoordinates F n)).prodCongr (t.trans (pauliDualCoordinates F ψ hψ n)))
  let v := (fullPauliLabel F n ψ hψ x).toAdd
  let a := (fun i ↦ e (v.1 i), fun i ↦ e (v.2 i))
  let T (m : ℕ) := (FullPauli F n ψ hψ ≃* Pauli m) × (LocalLatticeSpace F n ≃ₗ[ℂ] Pauli.Hilbert m)
  let orig : T (degree F * n) := ⟨fullPauliEquivPauli F ψ hψ n, latticePauliEquiv F n⟩
  have transport (m : ℕ) (h : degree F * n = m) :
      (((h ▸ orig : T m)).1 x).label = (h ▸ c : W k n ≃ₗ[F₂] Labels m) a := by
    subst m
    change (fullPauliToPauli F ψ hψ n x).label =
      (pauliCoordinates F n (fun i ↦ e.symm (e (v.2 i))),
       pauliDualCoordinates F ψ hψ n (fun i ↦ e.symm (e (v.1 i))))
    simpa only [RingEquiv.symm_apply_apply] using fullPauliToPauli_label F ψ hψ n x
  exact transport Q (by rw [degree_eq_ramificationIndex_mul_residueDegree, he, one_mul, Nat.mul_comm])

theorem residueLabelCoordinates_pairing (v w : W k n) :
    binarySymplectic (C v) (C w) =
      binaryCharacter F ψ hψ ((unramifiedREquivResidue F he).symm (pairing v w)) := by
  have transport {a b : ℕ} (h : a = b) (c : W k n ≃ₗ[F₂] Labels a) :
      binarySymplectic ((h ▸ c : W k n ≃ₗ[F₂] Labels b) v)
        ((h ▸ c : W k n ≃ₗ[F₂] Labels b) w) = binarySymplectic (c v) (c w) := by
    subst b
    rfl
  unfold residueLabelCoordinates
  rw [transport]
  let e := (unramifiedREquivResidue F he).symm
  change dot (pauliCoordinates F n (fun i ↦ e (v.2 i)))
      (pauliDualCoordinates F ψ hψ n (fun i ↦ e (w.1 i))) +
    dot (pauliCoordinates F n (fun i ↦ e (w.2 i)))
      (pauliDualCoordinates F ψ hψ n (fun i ↦ e (v.1 i))) = _
  have dual (a b : Fin n → R (Integers F)) :
      dot (pauliCoordinates F n b) (pauliDualCoordinates F ψ hψ n a) =
        binaryCharacter F ψ hψ (dotProduct a b) :=
    (dotProduct_comm _ _).trans (pauliCoordinates_pairing F ψ hψ n a b)
  rw [dual, dual]
  change _ = binaryCharacter F ψ hψ (e (pairing v w))
  rw [pairing, map_sub, map_sub, CharTwo.sub_eq_add, add_comm]
  simp [dotProduct]

theorem exists_residue_symplectic_lift :
    ∃ ι : K k n →* K F₂ Q, ActsOnResidueLabels F n ψ hψ he ι := by
  let res : K k n →* Module.End F₂ (W k n) :=
    { toFun := fun g ↦ (symplecticAction k n g).toAddMonoidHom.toZModLinearMap 2
      map_one' := by
        apply LinearMap.ext
        intro x
        change symplecticAction k n 1 x = x
        rw [map_one]
        rfl
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        change symplecticAction k n (g * h) x =
          symplecticAction k n g (symplecticAction k n h x)
        rw [map_mul]
        rfl }
  let action := (((C).conjAlgEquiv F₂).toMonoidHom).comp res
  have acts (g : K k n) (v : W k n) :
      action g (C v) = C (symplecticAction k n g v) := by
    change C (symplecticAction k n g ((C).symm (C v))) = _
    rw [LinearEquiv.symm_apply_apply]
  let matrices := (LinearMap.toMatrixAlgEquiv (labelBasis Q)).toMonoidHom.comp action
  have mem (g : K k n) : matrices g ∈ K F₂ Q := by
    apply (preserves_iff_matrix (action g)).mp
    intro x y
    obtain ⟨v, rfl⟩ := (C).surjective x
    obtain ⟨w, rfl⟩ := (C).surjective y
    rw [acts, acts, residueLabelCoordinates_pairing, residueLabelCoordinates_pairing,
      symplecticAction_preserves_pairing]
  let ι := matrices.codRestrict (K F₂ Q) mem
  refine ⟨ι, ?_⟩
  intro g v
  have same : symplecticAction F₂ Q (ι g) = action g := by
    apply (LinearMap.toMatrixAlgEquiv (symplecticBasis F₂ Q)).injective
    exact symplecticAction_matrix (ι g)
  rw [same, acts]

theorem residue_symplectic_lift_injective (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) :
    Function.Injective ι := by
  intro g h eqImage
  have equalAction : symplecticAction k n g = symplecticAction k n h := by
    apply LinearMap.ext
    intro v
    apply (C).injective
    rw [← hι g v, ← hι h v, eqImage]
  apply Subtype.ext
  rw [← symplecticAction_matrix g, ← symplecticAction_matrix h, equalAction]

theorem residue_symplectic_card_lt (hn : 0 < n) (hf : 1 < residueDegree F) :
    Nat.card (K k n) < Nat.card (K F₂ Q) := by
  classical
  let f := residueDegree F
  have hf' : 0 < f := by dsimp [f]; omega
  let idx : ℕ ↪ ℕ :=
    ⟨fun j ↦ j * f + (f - 1), fun _ _ h ↦
      Nat.eq_of_mul_eq_mul_right hf' (Nat.add_right_cancel h)⟩
  have stride (j : ℕ) : idx j + 1 = (j + 1) * f := by
    change j * f + (f - 1) + 1 = _
    rw [Nat.add_mul, Nat.one_mul]
    omega
  let factor (i : ℕ) := 2 ^ (2 * (i + 1)) - 1
  have pos (i : ℕ) : 0 < factor i := by
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega))
  have subset : (Finset.range n).map idx ⊆ Finset.range (n * f) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have h : (j + 1) * f ≤ n * f := Nat.mul_le_mul_right f (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    exact Finset.mem_range.mpr (by have := stride j; omega)
  have product_le := Finset.prod_le_prod_of_subset_of_one_le (f := factor) subset
    (fun _ _ ↦ Nat.zero_le _) (fun i _ _ ↦ pos i)
  rw [Finset.prod_map] at product_le
  have sourceFactor (j : ℕ) : (2 ^ f) ^ (2 * (j + 1)) - 1 = factor (idx j) := by
    unfold factor
    rw [stride, ← pow_mul]
    congr 2
    ring
  have expo : f * n ^ 2 < (n * f) ^ 2 := by
    have h := Nat.mul_lt_mul_of_pos_left hf (show 0 < f * n ^ 2 by positivity)
    change f * n ^ 2 * 1 < f * n ^ 2 * f at h
    nlinarith only [h]
  rw [symplectic_card_finite_field, symplectic_card_finite_field]
  have q : Nat.card k = 2 ^ f := residueCard_eq_two_pow F
  simp only [q, Nat.card_zmod, sourceFactor]
  rw [← pow_mul]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) expo)
    (Finset.prod_pos fun j _ ↦ pos (idx j))).trans_le (Nat.mul_le_mul_left _ product_le)

theorem residue_symplectic_strict (hn : 0 < n) (hf : 1 < residueDegree F) :
    ∃ ι : K k n →* K F₂ Q, ActsOnResidueLabels F n ψ hψ he ι ∧
      Function.Injective ι ∧ ι.range < ⊤ := by
  obtain ⟨ι, hact⟩ := exists_residue_symplectic_lift F n ψ hψ he
  have hinj := residue_symplectic_lift_injective F n ψ hψ he ι hact
  refine ⟨ι, hact, hinj, lt_top_iff_ne_top.mpr ?_⟩
  intro htop
  have heq := Nat.card_congr (Equiv.ofBijective ι ⟨hinj, MonoidHom.range_eq_top.mp htop⟩)
  exact (residue_symplectic_card_lt F n hn hf).ne heq

end Char2Theta.Dyadic.Unramified

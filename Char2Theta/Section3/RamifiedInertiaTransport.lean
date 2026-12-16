import Char2Theta.Section3.RamifiedEigenspaceLabels

/-!
# §6.3 分歧惯性群与标签运输

在原格空间上计算中心位移的共轭相位、特征空间的运输及式 (6.7) 的稳定子和指数。
-/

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
    (∀ x y : B F, x.val * y.val = 0) ∧ ∃ δ : O, 2 * δ = (π.val ^ h F) ^ 2 := by
  have hs : (π.val ^ h F) ^ 2 ∈ rationalIdeal O 2 := by
    rw [rationalIdeal_two, π.property.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← pow_mul]
    exact pow_dvd_pow _ (by unfold h m; omega)
  have hz : (red π.val ^ h F) ^ 2 = 0 := by
    rw [← map_pow, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
  constructor
  · intro x y
    have factor (a : B F) : red π.val ^ h F ∣ a.val := by
      have ha : a.val ∈ residueIdealLayer F (h F) := a.property
      rwa [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton] at ha
    obtain ⟨u, hu⟩ := factor x
    obtain ⟨v, hv⟩ := factor y
    rw [hu, hv, mul_mul_mul_comm, ← pow_two, hz, zero_mul]
  · simp only [rationalIdeal, Nat.cast_ofNat, Ideal.mem_span_singleton] at hs
    exact ⟨hs.choose, hs.choose_spec.symm⟩

omit [FiniteDimensional ℚ_[2] F] [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
theorem mixed_vanish (k : K O n) (w : W O n) :
    let d := diagonals F n k
    red (Q₀ F n (symplecticAction O n k w) - Q₀ F n w) =
      red (dotProduct d.1 (fun i ↦ w.1 i ^ 2) + dotProduct d.2 (fun i ↦ w.2 i ^ 2)) := by
  classical
  have neg (x : R O) : -x = x := by
    apply neg_eq_of_add_eq_zero_left
    rw [← two_mul]
    have h2 : (2 : R O) = 0 := by
      rw [← map_ofNat red 2, Ideal.Quotient.eq_zero_iff_mem]
      simp [rationalIdeal]
    rw [h2, zero_mul]
  let L := symplecticAction O n k
  let b := symplecticBasis O n
  have polar (x y : W O n) :
      red (Q₀ F n (x + y)) = red (Q₀ F n x) + red (Q₀ F n y) + red (pairing x y) := by
    simp only [Q₀, pairing, Prod.fst_add, Prod.snd_add, add_dotProduct,
      dotProduct_add, map_add, map_sub]
    rw [sub_eq_add_neg, neg]
    abel
  let q : W O n →+ R O :=
    { toFun := fun x ↦ red (Q₀ F n (L x) - Q₀ F n x)
      map_zero' := by rw [map_zero, sub_self, map_zero]
      map_add' := by
        intro x y
        have hp : pairing (L x) (L y) = pairing x y :=
          symplecticAction_preserves_pairing k x y
        simp only [map_add, map_sub, polar, hp]
        abel }
  have col (j : Fin n ⊕ Fin n) (a : O) :
      q (a • b j) = red ((∑ i : Fin n, k.val (Sum.inl i) j * k.val (Sum.inr i) j) * a ^ 2) := by
    have he (i : Fin n ⊕ Fin n) : k.val i j = b.repr (L (b j)) i := by
      rw [← symplecticAction_matrix k]
      exact LinearMap.toMatrix_apply b b L i j
    have hz : Q₀ F n (b j) = 0 := by
      cases j <;> simp [Q₀, b, symplecticBasis]
    have hs (x : W O n) : Q₀ F n (a • x) = Q₀ F n x * a ^ 2 := by
      simp only [Q₀, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    change red (Q₀ F n (L (a • b j)) - Q₀ F n (a • b j)) = _
    rw [map_smul, hs, hs, hz, zero_mul, sub_zero]
    simp only [he]
    rfl
  change q w = _
  conv_lhs => rw [← b.sum_repr w, map_sum]
  simp only [col, Fintype.sum_sum_type, diagonals, Function.comp_apply,
    dotProduct, map_add, map_sum]
  rfl

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
theorem phase_sign (π : Uniformizer O) (δ : O) (_hd : 2 * δ = (π.val ^ h F) ^ 2)
    (k : K O n) (w : W O n) :
    let z := π.val ^ h F • w
    let t := linearPhase F n ψ hψ δ k
    (ψ ((Q₀ F n z - Q₀ F n (symplecticAction O n k z) : O) : F) : ℂ) =
      sign (binaryCharacter F ψ hψ
        (dotProduct t.1 (red ∘ w.1) + dotProduct t.2 (red ∘ w.2))) := by
  let L := symplecticAction O n k
  let d := diagonals F n k
  let q := Q₀ F n w - Q₀ F n (L w)
  have scale (x : W O n) : Q₀ F n (π.val ^ h F • x) = (π.val ^ h F) ^ 2 * Q₀ F n x := by
    simp only [Q₀, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hs : Q₀ F n (π.val ^ h F • w) - Q₀ F n (L (π.val ^ h F • w)) = 2 * (δ * q) := by
    rw [map_smul, scale, scale, ← mul_sub, ← _hd, mul_assoc]
  have hm : red q = red (dotProduct d.1 (fun i ↦ w.1 i ^ 2) + dotProduct d.2 (fun i ↦ w.2 i ^ 2)) := by
    refine Eq.trans ?_ (mixed_vanish F n k w)
    change red (Q₀ F n w - Q₀ F n (L w)) = red (Q₀ F n (L w) - Q₀ F n w)
    rw [map_sub, map_sub, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
  let β := binaryCharacter F ψ hψ
  let T := fun x : O ↦ residueSquareAdjoint F ψ hψ (red (δ * x))
  have coord (u x : Fin n → O) :
      β (red δ * red (dotProduct u (fun i ↦ x i ^ 2))) = β (dotProduct (T ∘ u) (red ∘ x)) := by
    simp only [dotProduct, map_sum, Finset.mul_sum, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul red, map_pow red, ← mul_assoc, ← map_mul red]
    exact (residueSquareAdjoint_spec F ψ hψ (red (δ * u i)) (red (x i))).symm
  intro z t
  change (ψ ((Q₀ F n (π.val ^ h F • w) - Q₀ F n (L (π.val ^ h F • w)) : O) : F) : ℂ) = _
  have hc : ψ ((2 * (δ * q) : O) : F) = characterModTwo F ψ hψ (red (δ * q)) := by
    rw [characterModTwo_mk]
    push_cast
    rfl
  rw [hs, hc, ← binaryCharacterValue_spec F ψ hψ]
  change sign (β (red (δ * q))) = sign (β (dotProduct t.1 (red ∘ w.1) + dotProduct t.2 (red ∘ w.2)))
  rw [map_mul red, hm, map_add red, mul_add, map_add β, coord, coord, map_add β]
  rfl

theorem displacement_conjugate (g : G) (z : W O n) :
    let y := symplecticAction O n (p g) z
    (τ).asGroupHom g * integralD F n ψ hψ z * ((τ).asGroupHom g)⁻¹ =
      latticeScalar F n (ψ ((Q₀ F n z - Q₀ F n y : O) : F)) * integralD F n ψ hψ y := by
  let ρ := (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom
  have h0 : reduceVector F n 0 = 0 := funext fun _ ↦ map_zero _
  have hd (w : W O n) : integralD F n ψ hψ w = ρ ⟨w, Q₀ F n w⟩ := by
    have hm : (⟨(w.1, 0), 0⟩ : IntegralHeisenberg F n) * ⟨(0, w.2), 0⟩ =
        ⟨w, Q₀ F n w⟩ := by
      apply BilinearExtension.ext
      · exact Prod.ext (add_zero _) (zero_add _)
      · change 0 + 0 + pairing (w.1, 0) (0, w.2) = Q₀ F n w
        simp only [pairing, Q₀, zero_dotProduct, sub_zero, zero_add]
    have hz : ρ ⟨(w.1, 0), 0⟩ = latticePauliZ F n ψ hψ (reduceVector F n w.1) := by
      refine (heisenbergLattice_unit_factor F n ψ hψ ⟨(w.1, 0), 0⟩).trans ?_
      simp only [dotProduct_zero, add_zero, Subalgebra.coe_zero, AddChar.map_zero_eq_one,
        map_one, h0, latticePauliX_zero, one_mul]
    have hx : ρ ⟨(0, w.2), 0⟩ = latticePauliX F n ψ hψ (reduceVector F n w.2) := by
      refine (heisenbergLattice_unit_factor F n ψ hψ ⟨(0, w.2), 0⟩).trans ?_
      simp only [zero_dotProduct, add_zero, Subalgebra.coe_zero, AddChar.map_zero_eq_one,
        map_one, h0, latticePauliZ_zero, one_mul, mul_one]
    exact ((congrArg ρ hm.symm).trans ((map_mul ρ _ _).trans
      (congrArg₂ (· * ·) hz hx))).symm
  have hc (a : O) : ρ ⟨(0, 0), a⟩ = latticeScalar F n (ψ (a : F)) := by
    refine (heisenbergLattice_unit_factor F n ψ hψ ⟨(0, 0), a⟩).trans ?_
    simp only [zero_dotProduct, add_zero, h0, latticePauliX_zero, latticePauliZ_zero, mul_one]
  intro y
  have hm : (⟨(0, 0), Q₀ F n z - Q₀ F n y⟩ : IntegralHeisenberg F n) * ⟨y, Q₀ F n y⟩ =
      ⟨y, Q₀ F n z⟩ := by
    apply BilinearExtension.ext
    · exact zero_add y
    · change Q₀ F n z - Q₀ F n y + Q₀ F n y + pairing (0, 0) y = Q₀ F n z
      simp only [pairing, zero_dotProduct, dotProduct_zero, sub_zero, add_zero, sub_add_cancel]
  let U := (τ).asGroupHom g
  calc
    _ = U * ρ ⟨z, Q₀ F n z⟩ * U⁻¹ :=
      congrArg (fun v : (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦ U * v * U⁻¹) (hd z)
    _ = ρ ⟨y, Q₀ F n z⟩ := tauL_heisenberg_conjugate F n ψ hψ g ⟨z, Q₀ F n z⟩
    _ = _ := (congrArg ρ hm.symm).trans ((map_mul ρ _ _).trans
      (congrArg₂ (· * ·) (hc (Q₀ F n z - Q₀ F n y)) (hd y).symm))

theorem transport_iff (π : Uniformizer O) (δ : O) (_hd : 2 * δ = (π.val ^ h F) ^ 2)
    (g : G) (a b : W O n) :
    (E (proj ∘ a.1, proj ∘ a.2)).map (τ g) = E (proj ∘ b.1, proj ∘ b.2) ↔
      scaled F n π (transposeOn F n (p g) b - a) = linearPhase F n ψ hψ δ (p g) := by
  classical
  letI : Module ℂ ↥(LocalLatticeSpace F n) := inferInstance
  letI : SMul ℂ ↥(LocalLatticeSpace F n) := inferInstance
  letI : HSMul ℂ ↥(LocalLatticeSpace F n) ↥(LocalLatticeSpace F n) := inferInstance
  letI : SMul O (W O n) := inferInstance
  letI : HSMul O (W O n) (W O n) := inferInstance
  let L := symplecticAction O n (p g)
  let r := π.val ^ h F
  let β := binaryCharacter F ψ hψ
  let A (u : W O n) : W (S F) n := (proj ∘ u.1, proj ∘ u.2)
  let P (x : W (R O) n) (w : W O n) :=
    dotProduct x.1 (red ∘ w.1) + dotProduct x.2 (red ∘ w.2)
  let C (x : W (R O) n) (w : W O n) := sign (β (P x w))
  let D (w : W O n) := (integralD F n ψ hψ (r • w)).val
  let s := scaled F n π
  have pair (u w : W O n) :
      P (s u) w = red (r * (dotProduct u.1 w.1 + dotProduct u.2 w.2)) := by
    simp only [P, s, scaled, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
    simp only [map_mul, map_add, dotProduct, map_sum, Function.comp_apply, r, mul_add]
  have mem (u : W O n) (v : LocalLatticeSpace F n) :
      v ∈ E (A u) ↔ ∀ w, D w v = C (s u) w • v := by
    simp only [V, weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, A,
      labelChar_of_lift]
    have spec (z : W (B F) n) (w : W O n)
        (hz : layerCoordinates F n z = (red ∘ (r • w).1, red ∘ (r • w).2)) :
        dotProduct (red ∘ u.1) (layerCoordinates F n z).1 +
          dotProduct (red ∘ u.2) (layerCoordinates F n z).2 = P (s u) w := by
      rw [hz, pair]
      simp only [Prod.smul_fst, Prod.smul_snd, dotProduct, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, mul_add, Finset.mul_sum]
      simp only [mul_left_comm (red r)]
    have lift (x : O) : red (r * x) ∈ B F := by
      change red (π.val ^ h F * x) ∈ residueIdealLayer F (h F)
      rw [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton, map_mul, map_pow]
      exact dvd_mul_right _ _
    constructor
    · intro hv w
      let Z (x : O) : B F := ⟨red (r * x), lift x⟩
      specialize hv (Z ∘ w.1, Z ∘ w.2)
      rw [spec _ w rfl] at hv
      exact hv
    · intro hv z
      have pre (x : B F) : ∃ y : O, x.val = red (r * y) := by
        have hx := x.property
        change x.val ∈ residueIdealLayer F (h F) at hx
        rw [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton] at hx
        obtain ⟨c, hc⟩ := hx
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨y, by unfold r; rw [map_mul, map_pow]; exact hc⟩
      let w : W O n := (fun i ↦ (pre (z.1 i)).choose, fun i ↦ (pre (z.2 i)).choose)
      have hz : layerCoordinates F n z = (red ∘ (r • w).1, red ∘ (r • w).2) :=
        Prod.ext (funext fun i ↦ (pre (z.1 i)).choose_spec) (funext fun i ↦ (pre (z.2 i)).choose_spec)
      rw [spec z w hz, hz]
      exact hv w
  let b' := transposeOn F n (p g) b
  have tr (w : W O n) : C (s b) (L w) = C (s b') w := by
    let e := symplecticBasis O n
    have dot (x y : W O n) :
        dotProduct x.1 y.1 + dotProduct x.2 y.2 = dotProduct (e.repr x) (e.repr y) := by
      simp only [dotProduct, Fintype.sum_sum_type]
      rfl
    have h1 : e.repr (L w) = (p g).val.mulVec (e.repr w) :=
      Matrix.repr_toLin e e (p g).val w
    have h2 : e.repr b' = (p g).val.transpose.mulVec (e.repr b) :=
      Matrix.repr_toLin e e (p g).val.transpose b
    unfold C
    rw [pair, pair]
    apply congrArg (fun x : O ↦ sign (β (red (r * x))))
    refine (dot b (L w)).trans (Eq.trans ?_ (dot b' w).symm)
    exact (congrArg (dotProduct (e.repr b)) h1).trans
      ((Matrix.dotProduct_mulVec (e.repr b) (p g).val (e.repr w)).trans
        (congrArg (fun z ↦ dotProduct z (e.repr w))
          (h2.trans (Matrix.mulVec_transpose (p g).val (e.repr b))).symm))
  let t := linearPhase F n ψ hψ δ (p g)
  let U := LinearMap.GeneralLinearGroup.toLinearEquiv ((τ).asGroupHom g)
  have eig (v : LocalLatticeSpace F n) (w : W O n) :
      U (D w v) = C t w • D (L w) (U v) := by
    have he := mul_inv_eq_iff_eq_mul.mp (displacement_conjugate F n ψ hψ g (r • w))
    have hh := congrArg (fun u : (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦ u.val v) he
    change τ g (D w v) = (ψ ((Q₀ F n (r • w) - Q₀ F n (L (r • w)) : O) : F) : ℂ) •
      (integralD F n ψ hψ (L (r • w))).val (τ g v) at hh
    have ph : (ψ ((Q₀ F n (r • w) - Q₀ F n (L (r • w)) : O) : F) : ℂ) = C t w :=
      phase_sign F n ψ hψ π δ _hd (p g) w
    exact hh.trans (congrArg₂ (fun (c : ℂ) (z : W O n) ↦
      c • (integralD F n ψ hψ z).val (τ g v)) ph (map_smul L r w))
  have diff (w : W O n) : C (s (b' - a)) w = C (s b') w * C (s a) w := by
    unfold C
    rw [pair, pair, pair, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, sub_dotProduct,
      sub_add_sub_comm, mul_sub, map_sub red, map_sub β, CharTwo.sub_eq_add, sign_add]
  have sq (u w) : C u w * C u w = 1 := sign_mul_self _
  have sep (x y : W (R O) n) (hc : ∀ w, C x w = C y w) : x = y := by
    have single (i : Fin n) (u : O) : red ∘ Pi.single i u = Pi.single i (red u) := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hji]
    have zero : red ∘ (0 : Fin n → O) = 0 := funext fun _ ↦ map_zero red
    apply Prod.ext <;> funext i <;> apply sub_eq_zero.mp <;>
      apply (binaryCharacter_annihilator F ψ hψ _).mp <;> intro c <;>
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective c
    · rw [sub_mul, map_sub β, sub_eq_zero]
      simpa only [P, single, zero, dotProduct_single, dotProduct_zero, add_zero] using
        sign_injective (hc (Pi.single i u, 0))
    · rw [sub_mul, map_sub β, sub_eq_zero]
      simpa only [P, single, zero, dotProduct_single, dotProduct_zero, zero_add] using
        sign_injective (hc (0, Pi.single i u))
  have cancel (u : LocalLatticeSpace F n) (hu : u ≠ 0) (c d : ℂ)
      (he : c • u = d • u) : c = d := by
    let f := latticeEquivFinite F n
    have hn : ∃ x, f u x ≠ 0 := by
      by_contra! h
      exact hu (f.injective ((funext h).trans (map_zero f).symm))
    obtain ⟨x, hx⟩ := hn
    have hc : c • f u = d • f u := congrArg f he
    exact mul_right_cancel₀ hx (congrFun hc x)
  let J := LinearMap.GeneralLinearGroup.toLinearEquiv
    ((symplecticAction O n).toHomUnits (p g))
  have test (v : LocalLatticeSpace F n) :
      U v ∈ E (A b) ↔ ∀ w, D w v = (C t w * C (s b') w) • v := by
    refine (mem b (U v)).trans (Iff.symm (J.toEquiv.forall_congr ?_))
    intro w
    symm
    change D (L w) (U v) = C (s b) (L w) • U v ↔ _
    rw [tr]
    have inj : Function.Injective (fun z : LocalLatticeSpace F n ↦ C t w • z) := by
      intro x y he
      have h := congrArg (fun z : LocalLatticeSpace F n ↦ C t w • z) he
      simpa only [smul_smul, sq, one_smul] using h
    refine inj.eq_iff.symm.trans (Iff.trans ?_ U.injective.eq_iff)
    exact iff_of_eq (congrArg₂ Eq (eig v w).symm
      ((smul_smul _ _ _).trans (map_smul U (C t w * C (s b') w) v).symm))
  change (E (A a)).map (τ g) = E (A b) ↔ s (b' - a) = t
  constructor
  · intro eq
    obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (weight_ne_bot F n ψ hψ (A a))
    have hb : U v ∈ E (A b) := eq ▸ (show U v ∈ (E (A a)).map (τ g) from ⟨v, hv, rfl⟩)
    apply sep
    intro w
    have ha := cancel v hn _ _ (((mem a v).mp hv w).symm.trans ((test v).mp hb w))
    rw [diff, ha, mul_left_comm, sq, mul_one]
  · intro eq
    have iffV (v : LocalLatticeSpace F n) : v ∈ E (A a) ↔ U v ∈ E (A b) := by
      rw [mem, test]
      apply forall_congr'
      intro w
      rw [← eq, diff, mul_right_comm, sq, one_mul]
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact (iffV v).mp hv
    · intro u hu
      exact ⟨U.symm u, (iffV _).mpr ((U.apply_symm_apply u).symm ▸ hu), U.apply_symm_apply u⟩

theorem transport_spec (g : G) (l : W (S F) n) :
    (E l).map (τ g) = E (transportLabel F n ψ hψ g l) := by
  classical
  let π : Uniformizer O := Classical.choice (uniformizerNonempty F)
  let δ := (layer_square F π).2.choose
  have hd : 2 * δ = (π.val ^ h F) ^ 2 := (layer_square F π).2.choose_spec
  have hz : red δ * (red π.val ^ m F) ^ 2 = 0 := by
    have hu : π.val ^ h F * π.val ^ m F ∈ rationalIdeal O 2 := by
      rw [← pow_add, show h F + m F = ramificationIndex O from
        Nat.sub_add_cancel (Nat.div_le_self _ _), rationalIdeal_two,
        π.property.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [rationalIdeal, Nat.cast_ofNat, Ideal.mem_span_singleton] at hu
    obtain ⟨u, hu⟩ := hu
    rw [← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    simp only [rationalIdeal, Nat.cast_ofNat, Ideal.mem_span_singleton]
    refine ⟨u ^ 2, mul_left_cancel₀ (by norm_num : (2 : O) ≠ 0) ?_⟩
    rw [← mul_assoc, hd, ← mul_pow, hu, mul_pow, pow_two (2 : O), mul_assoc]
  have factor (x : O) : ∃ y : O,
      red (π.val ^ h F) * red y = residueSquareAdjoint F ψ hψ (red (δ * x)) := by
    have hm : residueSquareAdjoint F ψ hψ (red (δ * x)) ∈ residueIdealLayer F (h F) := by
      apply (mutual_annihilators F ψ hψ _).2.mp
      intro z hzed
      rw [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton] at hzed
      obtain ⟨c, rfl⟩ := hzed
      rw [residueSquareAdjoint_spec, map_mul red, mul_pow, mul_mul_mul_comm, hz, zero_mul, map_zero]
    rw [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨y, by rw [map_pow]; exact hc.symm⟩
  let f (x : O) := (factor x).choose
  let d := diagonals F n (p g)
  let z : W O n := (f ∘ d.1, f ∘ d.2)
  have hs : scaled F n π z = linearPhase F n ψ hψ δ (p g) :=
    Prod.ext (funext fun i ↦ (factor (d.1 i)).choose_spec)
      (funext fun i ↦ (factor (d.2 i)).choose_spec)
  have lift (x : S F) : ∃ y : O, proj y = x := Ideal.Quotient.mk_surjective x
  let u (x : S F) := (lift x).choose
  let a : W O n := (u ∘ l.1, u ∘ l.2)
  have ha : (proj ∘ a.1, proj ∘ a.2) = l :=
    Prod.ext (funext fun i ↦ (lift (l.1 i)).choose_spec)
      (funext fun i ↦ (lift (l.2 i)).choose_spec)
  have solve (k : K O n) : ∃ b, transposeOn F n k b - a = z := by
    let j : K O n := ⟨k.val.transpose, SymplecticGroup.transpose_mem k.property⟩
    let T := LinearMap.GeneralLinearGroup.toLinearEquiv ((symplecticAction O n).toHomUnits j)
    exact ⟨T.symm (z + a), sub_eq_iff_eq_add.mpr (T.apply_symm_apply (z + a))⟩
  let b := (solve (p g)).choose
  have hb : transposeOn F n (p g) b - a = z := (solve (p g)).choose_spec
  have he := (transport_iff F n ψ hψ π δ hd g a b).mpr ((congrArg (scaled F n π) hb).trans hs)
  exact (Function.invFun_eq (f := E) (b := (E l).map (τ g))
    ⟨(proj ∘ b.1, proj ∘ b.2), he.symm.trans
      (congrArg (fun i ↦ (E i).map (τ g)) ha)⟩).symm

theorem mem_inertia_iff (π : Uniformizer O) (δ : O) (_hd : 2 * δ = (π.val ^ h F) ^ 2)
    (g : G) (a : W O n) :
    g ∈ inertiaSubgroup F n ψ hψ (proj ∘ a.1, proj ∘ a.2) ↔
      scaled F n π (transposeOn F n (p g) a - a) = linearPhase F n ψ hψ δ (p g) := by
  exact transport_iff F n ψ hψ π δ _hd g a a

theorem transport_transitive (l l' : W (S F) n) :
    ∃ g : G, transportLabel F n ψ hψ g l = l' := by
  classical
  have orbit {H M : Type _} [Group H] [AddCommMonoid M] [Module ℂ M]
      (ρ : Representation ℂ H M) (irr : IsSimpleOrder (Subrepresentation ρ))
      (V : Submodule ℂ M) (hne : V ≠ ⊥) :
      (⨆ g : H, V.map (ρ g)) = ⊤ := by
    let U := ⨆ g : H, V.map (ρ g)
    have stable (h : H) : U.map (ρ h) ≤ U := by
      unfold U
      rw [Submodule.map_iSup]
      refine iSup_le fun g ↦ ?_
      rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
      exact le_iSup (fun k ↦ V.map (ρ k)) (h * g)
    let S : Subrepresentation ρ := ⟨U, fun h _ hv ↦ stable h ⟨_, hv, rfl⟩⟩
    rcases irr.eq_bot_or_eq_top S with hb | ht
    · have h : V.map (ρ 1) ≤ U := le_iSup (fun k ↦ V.map (ρ k)) 1
      rw [map_one, Module.End.one_eq_id, Submodule.map_id] at h
      have hu : U = ⊥ := congrArg Subrepresentation.toSubmodule hb
      exact (hne (bot_unique (hu ▸ h))).elim
    · exact congrArg Subrepresentation.toSubmodule ht
  have top := orbit (H := ↥G) (M := ↥(LocalLatticeSpace F n)) τ
    (tauL_isIrreducible F n ψ hψ) (E l) (weight_ne_bot F n ψ hψ l)
  by_contra! hn
  have le : (⨆ g : G, (E l).map (τ g)) ≤ ⨆ (j : W (S F) n) (_ : j ≠ l'), E j := by
    refine iSup_le fun g ↦ ?_
    rw [transport_spec]
    exact le_iSup₂_of_le _ (hn g) le_rfl
  have hd := iSupIndep_def.mp (weights_internal F n ψ hψ).submodule_iSupIndep l'
  exact weight_ne_bot F n ψ hψ l' (disjoint_self.mp (hd.mono_right
    ((show E l' ≤ ⨆ g : G, (E l).map (τ g) from le_top.trans top.ge).trans le)))

theorem inertia_index (l : W (S F) n) :
    (inertiaSubgroup F n ψ hψ l).index = residueCard F ^ (2 * n * m F) := by
  classical
  have count {H M I : Type _} [Group H] [AddCommMonoid M] [Module ℂ M]
      (ρ : Representation ℂ H M) (V : Submodule ℂ M) (U : I → Submodule ℂ M)
      (hi : Function.Injective U) (f : H → I) (hs : Function.Surjective f)
      (hf : ∀ g, V.map (ρ g) = U (f g)) :
      ∀ K : Subgroup H, (∀ g, g ∈ K ↔ V.map (ρ g) = V) → K.index = Nat.card I := by
    intro K hK
    have comp (g h : H) : (V.map (ρ h)).map (ρ g) = V.map (ρ (g * h)) := by
      rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
    have same (g h : H) : (g : H ⧸ K) = h ↔ f g = f h := by
      rw [QuotientGroup.eq, hK, ← hi.eq_iff, ← hf, ← hf]
      constructor
      · intro he
        have hh := congrArg (Submodule.map (ρ g)) he
        rw [comp, mul_inv_cancel_left] at hh
        exact hh.symm
      · intro he
        rw [← comp, ← he, comp, inv_mul_cancel, map_one, Module.End.one_eq_id, Submodule.map_id]
    let q (x : H ⧸ K) := f x.out
    have hq : Function.Bijective q := by
      constructor
      · intro x y hxy
        exact (QuotientGroup.out_eq' x).symm.trans
          (((same x.out y.out).mpr hxy).trans (QuotientGroup.out_eq' y))
      · intro i
        obtain ⟨g, rfl⟩ := hs i
        exact ⟨g, (same _ g).mp (QuotientGroup.out_eq' (g : H ⧸ K))⟩
    exact Nat.card_congr (Equiv.ofBijective q hq)
  have hi := (weights_internal F n ψ hψ).submodule_iSupIndep.injective
    (weight_ne_bot F n ψ hψ)
  exact (count (H := ↥G) (M := ↥(LocalLatticeSpace F n)) τ (E l) E hi
    (fun g ↦ transportLabel F n ψ hψ g l) (transport_transitive F n ψ hψ l)
    (fun g ↦ transport_spec F n ψ hψ g l) (inertiaSubgroup F n ψ hψ l)
    (fun _ ↦ Iff.rfl)).trans (label_count F n)

end Char2Theta.Dyadic.RamifiedLabels

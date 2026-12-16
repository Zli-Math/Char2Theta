import Char2Theta.Section3.WeilCenter
import Mathlib.Data.Sym.NatCard

/-!
# 推论 3.4：有限层辛群与格表示的群阶

计算相邻均匀化元精度之间的约化核，再由实际模四覆盖和模二 Weil 像的正合列，
给出式 (3.6) 中的三个相对阶数。通过逐对选择辛基计算剩余域辛群的阶，
并识别式 (3.7) 中模四覆盖上格表示的核及其二秩。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic
open Matrix

/-- A square-zero reduction kernel is parametrized by symmetric matrices with entries in
the ring kernel. Its order is the size of that ideal raised to the symplectic dimension. -/
theorem symplecticMap_card_ker_of_square_zero {S T : Type*} [CommRing S] [CommRing T]
    (n : ℕ) (f : S →+* T) (hsq : ∀ x ∈ RingHom.ker f, ∀ y ∈ RingHom.ker f, x * y = 0) :
    Nat.card (symplecticMap n f).ker = Nat.card (RingHom.ker f) ^ (n * (2 * n + 1)) := by
  classical
  let ι := Fin n ⊕ Fin n
  let J₀ := Matrix.J (Fin n) S
  let red : Matrix ι ι S →+* Matrix ι ι T := f.mapMatrix
  have hquad (U : Matrix ι ι S) (hU : red U = 0) :
      U * J₀ * Uᵀ = 0 := by
    have hL : red (U * J₀) = 0 := by rw [map_mul, hU, Matrix.zero_mul]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    exact hsq _ (congrFun (congrFun hL i) k) _ (congrFun (congrFun hU j) k)
  have linearize (U : Matrix ι ι S) (hU : red U = 0) :
      (1 + U) ∈ K S n ↔ (U * J₀).IsSymm := by
    change (1 + U) * J₀ * (1 + U)ᵀ = J₀ ↔ (U * J₀)ᵀ = U * J₀
    rw [transpose_add, transpose_one, transpose_mul, J_transpose, Matrix.neg_mul]
    rw [add_mul, Matrix.one_mul, mul_add, Matrix.mul_one, add_mul, hquad U hU, add_zero]
    constructor
    · intro h
      apply neg_eq_of_add_eq_zero_left
      exact add_left_cancel (a := J₀) (by simpa only [← add_assoc, add_zero] using h)
    · intro h
      rw [← h]
      abel
  let B (v : Sym2 ι → RingHom.ker f) : Matrix ι ι S :=
    fun i j ↦ (v (Sym2.mk i j)).val
  have hB (v : Sym2 ι → RingHom.ker f) : (B v).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ congrArg (fun p ↦ (v p).val) Sym2.eq_swap
  have hredB (v : Sym2 ι → RingHom.ker f) : red (B v) = 0 :=
    Matrix.ext fun i j ↦ (v (Sym2.mk i j)).property
  let U (v : Sym2 ι → RingHom.ker f) := -(B v * J₀)
  have hJJ : J₀ * J₀ = -1 := Matrix.J_squared _ _
  have hUJ (v) : U v * J₀ = B v := by
    simp [U, Matrix.neg_mul, Matrix.mul_assoc, hJJ]
  have hredU (v) : red (U v) = 0 := by simp [U, hredB, map_mul]
  let param (v : Sym2 ι → RingHom.ker f) : (symplecticMap n f).ker :=
    ⟨⟨1 + U v, (linearize _ (hredU v)).mpr ((hUJ v) ▸ hB v)⟩,
      Subtype.ext (show red (1 + U v) = 1 by rw [map_add, map_one, hredU, add_zero])⟩
  have recover (v) : ((param v).val.val - 1) * J₀ = B v := by
    change (1 + U v - 1) * J₀ = B v
    simpa only [add_sub_cancel_left] using hUJ v
  have injective : Function.Injective param := by
    intro v w he
    have hb := (recover v).symm.trans ((congrArg (fun g : (symplecticMap n f).ker ↦
      (g.val.val - 1) * J₀) he).trans (recover w))
    funext p
    induction p using Sym2.ind with
    | _ i j => exact Subtype.ext (congrFun (congrFun hb i) j)
  have surjective : Function.Surjective param := by
    intro g
    let V := g.val.val - 1
    have hV : red V = 0 := by
      change red (g.val.val - 1) = 0
      rw [map_sub, map_one, show red g.val.val = 1 from congrArg Subtype.val g.property, sub_self]
    have hg : 1 + V = g.val.val := by dsimp [V]; abel
    have hs := (linearize V hV).mp (hg ▸ g.val.property)
    have hzero : red (V * J₀) = 0 := by rw [map_mul, hV, Matrix.zero_mul]
    let a (i j : ι) : RingHom.ker f := ⟨(V * J₀) i j, congrFun (congrFun hzero i) j⟩
    let v := Sym2.lift ⟨a, fun i j ↦ Subtype.ext (hs.apply j i)⟩
    have hb : B v = V * J₀ := rfl
    have hu : U v = V := by simp [U, hb, Matrix.mul_assoc, hJJ]
    exact ⟨v, Subtype.ext (Subtype.ext (show 1 + U v = g.val.val by rw [hu, hg]))⟩
  have hd : Nat.card (Sym2 ι) = n * (2 * n + 1) := by
    rw [Sym2.natCard, Nat.card_sum, Nat.card_fin, Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
  rw [← Nat.card_congr (Equiv.ofBijective param ⟨injective, surjective⟩), Nat.card_fun, hd]

/-- At positive precision t the order over O/𝔪ᵗ differs from the residue-field order by
one factor q^{n(2n+1)} for each layer above the first. -/
theorem symplectic_card_mod_maximalIdeal_pow
    (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] (n t : ℕ) :
    Nat.card (K (Integers F ⧸ IsLocalRing.maximalIdeal (Integers F) ^ (t + 1)) n) =
      residueCard F ^ (t * (n * (2 * n + 1))) * Nat.card (K (Residue F) n) := by
  classical
  let M := IsLocalRing.maximalIdeal (Integers F)
  let Q (j : ℕ) := Integers F ⧸ M ^ j
  let q := residueCard F
  let D := n * (2 * n + 1)
  have cardQ (j : ℕ) : Nat.card (Q j) = q ^ j := by
    change Submodule.cardQuot (M ^ j) = _
    rw [cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field (Integers F))]
    rfl
  have localQ (j : ℕ) (hj : 0 < j) : IsLocalRing (Q j) := by
    have hne : M ^ j ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.pow_le_self (Nat.ne_of_gt hj))
    letI : Nontrivial (Q j) := Ideal.Quotient.nontrivial_iff.mpr hne
    exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (M ^ j)) Ideal.Quotient.mk_surjective
  induction t with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, one_mul]
    exact congrArg (fun I : Ideal (Integers F) ↦ Nat.card (K (Integers F ⧸ I) n)) (pow_one M)
  | succ t ih =>
    let j := t + 1
    let f : Q (j + 1) →+* Q j := Ideal.Quotient.factor (Ideal.pow_le_pow_right j.le_succ)
    have hf : Function.Surjective f := Ideal.Quotient.factor_surjective _
    have hsq (x) (hx : x ∈ RingHom.ker f) (y) (hy : y ∈ RingHom.ker f) : x * y = 0 := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have ha : a ∈ M ^ j := Ideal.Quotient.eq_zero_iff_mem.mp hx
      have hb : b ∈ M ^ j := Ideal.Quotient.eq_zero_iff_mem.mp hy
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      apply (Ideal.pow_le_pow_right (show j + 1 ≤ j + j by omega))
      rw [pow_add]
      exact Ideal.mul_mem_mul ha hb
    have hI : Nat.card (RingHom.ker f) = q := by
      have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.toAddMonoidHom.ker
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f.toAddMonoidHom hf).toEquiv] at h
      change Nat.card (Q (j+1)) = Nat.card (Q j) * Nat.card (RingHom.ker f) at h
      rw [cardQ, cardQ, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos (residueCard_pos F) j) h).symm
    letI := localQ j (by omega)
    letI := localQ (j + 1) (by omega)
    let φ := symplecticMap n f
    have hφ := local_symplecticMap_surjective n f hf
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv,
      symplecticMap_card_ker_of_square_zero n f hsq, hI] at h
    change Nat.card (K (Q (j + 1)) n) = _
    rw [h, ih]
    change q ^ (t * D) * Nat.card (K (Residue F) n) * q ^ D =
      q ^ ((t + 1) * D) * Nat.card (K (Residue F) n)
    rw [Nat.add_mul, Nat.one_mul, pow_add]
    ac_rfl

/-- The three relative order formulas of (3.6) for the mod-two symplectic group, the actual
mod-four cover E, and the full operator image G of the original lattice representation. -/
theorem corollary_3_4_relative_orders
    (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
    (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
    [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] (hn : 0 < n) :
    let e := ramificationIndex (Integers F)
    let q := residueCard F
    let D := n * (2 * n + 1)
    let s := Nat.card (K (Residue F) n)
    Nat.card (K (R (Integers F)) n) = q ^ ((e - 1) * D) * s ∧
      Nat.card (levelFourExtension F n ψ hψ) = 2 * q ^ ((2 * e - 1) * D) * s ∧
      Nat.card (latticeWeilImage F n ψ hψ) =
        congruenceScalarOrder F * q ^ (2 * n * ((e + 1) / 2) + (e - 1) * D) * s := by
  classical
  dsimp only
  let e := ramificationIndex (Integers F)
  let q := residueCard F
  let D := n * (2 * n + 1)
  let s := Nat.card (K (Residue F) n)
  have he : 0 < e := ramificationIndex_pos F
  have hR : Nat.card (K (R (Integers F)) n) = q ^ ((e - 1) * D) * s := by
    change Nat.card (K (Integers F ⧸ rationalIdeal (Integers F) 2) n) = _
    rw [rationalIdeal_two]
    exact (congrArg (fun j ↦ Nat.card (K (Integers F ⧸ IsLocalRing.maximalIdeal _ ^ j) n))
      (Nat.sub_add_cancel he).symm).trans (symplectic_card_mod_maximalIdeal_pow F n (e - 1))
  have hA : Nat.card (K (A (Integers F)) n) = q ^ ((2 * e - 1) * D) * s := by
    change Nat.card (K (Integers F ⧸ rationalIdeal (Integers F) 4) n) = _
    rw [rationalIdeal_four]
    exact (congrArg (fun j ↦ Nat.card (K (Integers F ⧸ IsLocalRing.maximalIdeal _ ^ j) n))
      (Nat.sub_add_cancel (show 1 ≤ 2 * e by omega)).symm).trans
        (symplectic_card_mod_maximalIdeal_pow F n (2 * e - 1))
  refine ⟨hR, ?_, ?_⟩
  · let p := levelFourReduction F n ψ hψ
    obtain ⟨hi, hx, hs⟩ := equation_2_6 F n ψ hψ hn
    have hk : Nat.card p.ker = 2 := calc
      Nat.card p.ker = Nat.card (levelFourCentralSign F n ψ hψ hn).range :=
        congrArg (fun S : Subgroup (levelFourExtension F n ψ hψ) ↦ Nat.card S) hx.monoidHom_ker_eq
      _ = Nat.card (rootsOfUnity 2 ℂ) := (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm
      _ = 2 := Complex.card_rootsOfUnity 2
    calc
      _ = Nat.card _ * Nat.card p.ker := Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker
      _ = Nat.card (K (A (Integers F)) n) * 2 := congrArg₂ (· * ·)
        (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hs).toEquiv) hk
      _ = _ := by rw [hA]; exact (Nat.mul_comm _ 2).trans (Nat.mul_assoc _ _ _).symm
  · let p := latticeWeilReduction F n ψ hψ
    let G := latticeWeilImage F n ψ hψ
    have hk := Nat.card_congr (p.ker.equivMapOfInjective G.subtype Subtype.val_injective).toEquiv
    rw [show p.ker.map G.subtype = pauliJ F n ψ hψ by
      rw [latticeWeilReduction_exact, ← latticeWeilLevelTwoOperators_eq,
        latticeWeilLevelTwoOperators_eq_pauliJ F n ψ hψ hn], pauliJ_card] at hk
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p
        (latticeWeilReduction_surjective F n ψ hψ)).toEquiv, hk, hR, pow_add]
    dsimp only [D, q, s, e]
    ac_rfl

open Module

/-- Two ordered families with the standard hyperbolic Gram matrix. -/
private abbrev Frame {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (B : LinearMap.BilinForm k V) (m : ℕ) :=
  {v : (Fin m → V) × (Fin m → V) //
    (∀ i j, B (v.1 i) (v.1 j) = 0) ∧ (∀ i j, B (v.2 i) (v.2 j) = 0) ∧
    ∀ i j, B (v.1 i) (v.2 j) = if i = j then 1 else 0}

private abbrev Perp {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (B : LinearMap.BilinForm k V) (x y : V) := LinearMap.ker ((B x).prod (B y))

private theorem mem_perp {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (B : LinearMap.BilinForm k V) (x y z : V) :
    z ∈ Perp B x y ↔ B x z = 0 ∧ B y z = 0 := Prod.ext_iff

/-- Remove the first hyperbolic pair and take its common orthogonal complement. -/
private def frameSplit {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (B : LinearMap.BilinForm k V) (ha : B.IsAlt) (m : ℕ) :
    Frame B (m + 1) ≃ Σ x : {x : V // x ≠ 0}, Σ y : {y : V // B x.val y = 1},
      Frame (B.restrict (Perp B x.val y.val)) m := by
  let headX (v : Frame B (m + 1)) : {x : V // x ≠ 0} :=
    ⟨v.val.1 0, fun he ↦ by simpa [he] using v.property.2.2 0 0⟩
  let headY (v : Frame B (m + 1)) : {y : V // B (headX v).val y = 1} :=
    ⟨v.val.2 0, by simpa [headX] using v.property.2.2 0 0⟩
  let tail (v : Frame B (m + 1)) :
      Frame (B.restrict (Perp B (headX v).val (headY v).val)) m := by
    let X (i : Fin m) : Perp B (headX v).val (headY v).val := ⟨v.val.1 i.succ,
      (mem_perp B _ _ _).mpr ⟨v.property.1 _ _, by
        change B (v.val.2 0) (v.val.1 i.succ) = 0
        rw [← ha.neg_eq, v.property.2.2]; simp⟩⟩
    let Y (i : Fin m) : Perp B (headX v).val (headY v).val := ⟨v.val.2 i.succ,
      (mem_perp B _ _ _).mpr ⟨by simpa [headX, Ne.symm (Fin.succ_ne_zero i)] using v.property.2.2 0 i.succ,
        v.property.2.1 _ _⟩⟩
    exact ⟨(X, Y), fun i j ↦ v.property.1 _ _, fun i j ↦ v.property.2.1 _ _,
      fun i j ↦ by change B (v.val.1 i.succ) (v.val.2 j.succ) = _; simpa only [Fin.succ_inj] using v.property.2.2 i.succ j.succ⟩
  let join (x : {x : V // x ≠ 0}) (y : {y : V // B x.val y = 1})
      (v : Frame (B.restrict (Perp B x.val y.val)) m) : Frame B (m + 1) := by
    let X : Fin (m + 1) → V := Fin.cons x.val (fun i ↦ (v.val.1 i).val)
    let Y : Fin (m + 1) → V := Fin.cons y.val (fun i ↦ (v.val.2 i).val)
    have hX (i : Fin m) := (mem_perp B _ _ _).mp (v.val.1 i).property
    have hY (i : Fin m) := (mem_perp B _ _ _).mp (v.val.2 i).property
    refine ⟨(X, Y), ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
      · exact ha _
      · exact (hX _).1
      · exact (ha.neg_eq _ _).symm.trans ((congrArg Neg.neg (hX a).1).trans neg_zero)
      · exact v.property.1 a b
    · intro i j
      refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
      · exact ha _
      · exact (hY _).2
      · exact (ha.neg_eq _ _).symm.trans ((congrArg Neg.neg (hY a).2).trans neg_zero)
      · exact v.property.2.1 a b
    · intro i j
      refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
      · simpa [X, Y] using y.property
      · simpa [X, Y, Ne.symm (Fin.succ_ne_zero b)] using (hY b).1
      · change B (v.val.1 a).val y.val = _
        rw [← ha.neg_eq, (hX a).2]; simp
      · change B (v.val.1 a).val (v.val.2 b).val = _
        simp only [Fin.succ_inj]
        exact v.property.2.2 a b
  refine ⟨fun v ↦ ⟨headX v, headY v, tail v⟩, fun ⟨x, y, v⟩ ↦ join x y v, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> exact Fin.cases rfl (fun _ ↦ rfl) i
  · rintro ⟨x, y, v⟩
    rfl

/-- At each step there are q^(2m+2)−1 choices of x and q^(2m+1) partners y. -/
private theorem card_frame {k : Type*} [Field k] [Finite k] (m : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (B : LinearMap.BilinForm k V), B.IsAlt → B.SeparatingLeft → finrank k V = 2 * m →
      Nat.card (Frame B m) = Nat.card k ^ (m ^ 2) *
        ∏ i ∈ Finset.range m, (Nat.card k ^ (2 * (i + 1)) - 1) := by
  classical
  induction m with
  | zero =>
    intro V _ _ _ B _ _ _
    letI : Unique (Frame B 0) :=
      { default := ⟨(0,0), fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
        uniq := fun _ ↦ Subtype.ext (Subsingleton.elim ..) }
    simp
  | succ m ih =>
    intro V _ _ _ B ha hnd hdim
    letI := Fintype.ofFinite k
    letI : Finite V := Module.finite_of_finite k
    letI := Fintype.ofFinite V
    let q := Nat.card k
    have bound (x y : V) (h : B x y = 1) :
        Nat.card (Frame (B.restrict (Perp B x y)) m) =
          q ^ (m ^ 2) * ∏ i ∈ Finset.range m, (q ^ (2 * (i + 1)) - 1) := by
      let P := (B x).prod (B y)
      have h' : B y x = -1 := (ha.neg_eq _ _).symm.trans (congrArg Neg.neg h)
      have calcP (a b : k) : P (a • y - b • x) = (a, b) := by
        ext <;> simp [P, ha x, ha y, h, h']
      have hs : Function.Surjective P := fun ⟨a, b⟩ ↦ ⟨_, calcP a b⟩
      have hd := P.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_prod, finrank_self] at hd
      apply ih (B.restrict (Perp B x y)) (fun v ↦ ha v.val)
      · intro v hv
        apply Subtype.ext
        apply hnd
        intro z
        let a := B x z
        let b := B y z
        have hz : z - (a • y - b • x) ∈ Perp B x y := by
          change P (z - _) = 0
          rw [map_sub, calcP]
          exact sub_self _
        have hh : B v.val (z - (a • y - b • x)) = 0 := hv ⟨_, hz⟩
        have vp := (mem_perp B _ _ _).mp v.property
        have vx : B v.val x = 0 := (ha.neg_eq _ _).symm.trans (by simp [vp.1])
        have vy : B v.val y = 0 := (ha.neg_eq _ _).symm.trans (by simp [vp.2])
        simpa [vx, vy] using hh
      · change finrank k (LinearMap.ker P) = _
        omega
    have cy (x : {x : V // x ≠ 0}) :
        Nat.card {y : V // B x.val y = 1} = q ^ (2 * m + 1) := by
      have hn : B x.val ≠ 0 := fun hz ↦ x.property (hnd _ fun y ↦ DFunLike.congr_fun hz y)
      have hs := LinearMap.surjective hn
      have eqv := AddMonoidHom.fiberEquivKerOfSurjective (f := (B x.val).toAddMonoidHom) hs (1 : k)
      calc
        _ = Nat.card (LinearMap.ker (B x.val)) := Nat.card_congr eqv
        _ = _ := by
          rw [Module.natCard_eq_pow_finrank (K := k)]
          have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
          congr 1
          omega
    have cx : Nat.card {x : V // x ≠ 0} = q ^ (2 * (m + 1)) - 1 := by
      change Nat.card {x : V | x ≠ 0} = _
      rw [Nat.card_eq_fintype_card, Set.card_ne_eq, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := k), hdim]
    let rest := q ^ m ^ 2 * ∏ i ∈ Finset.range m, (q ^ (2 * (i + 1)) - 1)
    have inner (x : {x : V // x ≠ 0}) :
        Nat.card (Σ y : {y : V // B x.val y = 1},
          Frame (B.restrict (Perp B x.val y.val)) m) = q ^ (2 * m + 1) * rest := by
      rw [Nat.card_sigma]
      rw [Finset.sum_congr rfl (fun y _ ↦ bound x.val y.val y.property)]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, cy, nsmul_eq_mul, Nat.cast_id]
    rw [Nat.card_congr (frameSplit B ha m), Nat.card_sigma]
    simp_rw [inner]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, cx, nsmul_eq_mul, Nat.cast_id,
      Finset.prod_range_succ, show (m + 1) ^ 2 = (2 * m + 1) + m ^ 2 by ring]
    rw [pow_add (Nat.card k) (2 * m + 1) (m ^ 2)]
    dsimp only [rest, q]
    ac_rfl


/-- The order of the matrix symplectic group over any finite field, including characteristic two. -/
theorem symplectic_card_finite_field (k : Type*) [Field k] [Finite k] (n : ℕ) :
    Nat.card (K k n) = Nat.card k ^ (n ^ 2) *
      ∏ j ∈ Finset.range n, (Nat.card k ^ (2 * (j + 1)) - 1) := by
  classical
  let ι := Fin n ⊕ Fin n
  let J₀ := J (Fin n) k
  let B := (-J₀).toBilin'
  have ha : B.IsAlt := by
    intro x
    simp [B, J₀, Matrix.toBilin'_apply', Matrix.neg_mulVec, J, fromBlocks_mulVec,
      dotProduct, Fintype.sum_sum_type, mul_comm, Function.comp_def]
  have hnd : B.SeparatingLeft := (Matrix.Nondegenerate.toBilin'
    (Matrix.nondegenerate_of_det_ne_zero (M := -J₀) (by
      rw [Matrix.det_neg]; exact mul_ne_zero (by simp) (Matrix.isUnit_det_J _ _).ne_zero))).1
  have gram (M : Matrix ι ι k) (i j : ι) : (M * (-J₀) * Mᵀ) i j = B (M i) (M j) := by
    rw [Matrix.toBilin'_apply', dotProduct_mulVec]
    rfl
  have valid (M : Matrix ι ι k) : M ∈ K k n ↔
      (∀ i j, B (M (.inl i)) (M (.inl j)) = 0) ∧
      (∀ i j, B (M (.inr i)) (M (.inr j)) = 0) ∧
      ∀ i j, B (M (.inl i)) (M (.inr j)) = if i = j then 1 else 0 := by
    change M * J₀ * Mᵀ = J₀ ↔ _
    have hneg : M * J₀ * Mᵀ = J₀ ↔ M * (-J₀) * Mᵀ = -J₀ := by simp [Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg, ← Matrix.ext_iff]
    have hg : (∀ i j, (M * (-J₀) * Mᵀ) i j = (-J₀) i j) ↔
        (∀ i j, B (M i) (M j) = (-J₀) i j) :=
      forall_congr' (fun i ↦ forall_congr' (fun j ↦ (gram M i j).congr_left))
    rw [hg]
    constructor
    · intro h
      exact ⟨fun i j ↦ by simpa [J₀, J] using h (.inl i) (.inl j),
        fun i j ↦ by simpa [J₀, J] using h (.inr i) (.inr j),
        fun i j ↦ by simpa [J₀, J, Matrix.one_apply] using h (.inl i) (.inr j)⟩
    · rintro ⟨hX, hY, hXY⟩ (i|i) (j|j)
      · simpa [J₀, J] using hX i j
      · simpa [J₀, J, Matrix.one_apply] using hXY i j
      · rw [← ha.neg_eq, hXY]; simp [J₀, J, Matrix.one_apply, eq_comm]
      · simpa [J₀, J] using hY i j
  let rows : K k n ≃ Frame B n :=
    { toFun := fun M ↦ ⟨(fun i ↦ M.val (.inl i), fun i ↦ M.val (.inr i)), (valid M.val).mp M.property⟩
      invFun := fun v ↦ ⟨Sum.elim v.val.1 v.val.2, (valid _).mpr v.property⟩
      left_inv := fun M ↦ Subtype.ext (funext (fun i ↦ by cases i <;> rfl))
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr rows).trans (card_frame n B ha hnd (by
    simp [two_mul]))

/-- Squaring an integral matrix congruent to the identity modulo two gives the identity modulo four. -/
private theorem levelTwo_square_mem_levelFour {O : Type*} [CommRing O] (n : ℕ)
    (g : K O n) (hg : g ∈ Klevel n 2) : g ^ 2 ∈ Klevel n 4 := by
  classical
  let ι := Fin n ⊕ Fin n
  let red (j : ℕ) := (Ideal.Quotient.mk (rationalIdeal O j)).mapMatrix (m := ι)
  have hzero : red 2 (g.val - 1) = 0 := by
    rw [map_sub, map_one, show red 2 g.val = 1 from congrArg Subtype.val hg, sub_self]
  have hd (i j : ι) : (2 : O) ∣ (g.val - 1) i j :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hzero i) j))
  choose D hD using hd
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O := Matrix.of D
  have he : g.val = 1 + (2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O) * C := by
    rw [add_comm]
    apply sub_eq_iff_eq_add.mp
    exact Matrix.ext (fun i j ↦ by simpa [two_mul, C] using hD i j)
  have hfour : (4 : Matrix ι ι (A O)) = 0 := by
    have hz : (4 : A O) = 0 := by
      exact (map_ofNat (Ideal.Quotient.mk (rationalIdeal O 4)) 4).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
    ext i j
    simp [Matrix.ofNat_apply, hz]
  apply Subtype.ext
  change red 4 (g.val ^ 2) = 1
  rw [map_pow, he, map_add, map_one, map_mul, map_ofNat]
  calc
    _ = 1 + (4 : Matrix ι ι (A O)) * (red 4 C + (red 4 C) ^ 2) := by noncomm_ring
    _ = 1 := by rw [hfour, zero_mul, add_zero]

private theorem quotient_ker_sq {G E H : Type*} [Group G] [Group E] [Group H]
    (π : G →* E) (hπ : Function.Surjective π) (ρ : E →* H)
    (h : ∀ x, ρ (π x) = 1 → π (x ^ 2) = 1) (g : ρ.ker) : g ^ 2 = 1 := by
  obtain ⟨x, hx⟩ := hπ g.val
  apply Subtype.ext
  change (g.val : E) ^ 2 = 1
  rw [← hx, ← map_pow]
  exact h x ((congrArg ρ hx).trans g.property)

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- Every element in the kernel of the descended representation squares to the identity in E. -/
theorem levelFourTau_ker_sq (g : (levelFourTau F n ψ hψ).asGroupHom.ker) : g ^ 2 = 1 := by
  let π := QuotientGroup.mk' (levelFourSharp F n ψ hψ)
  apply quotient_ker_sq π (QuotientGroup.mk'_surjective _) _ ?_ g
  intro x hx
  have ht : (tauL F n ψ hψ).asGroupHom x = 1 := hx
  have hm := tauL_scalar_modTwo F n ψ hψ x 1 (ht.trans (map_one (latticeScalar F n)).symm)
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨?_, ?_⟩
  · exact (tauL F n ψ hψ).ker.pow_mem (congrArg Units.val ht) 2
  · change metaplecticIntegralProjection F n ψ hψ (x ^ 2) ∈ Klevel n 4
    rw [map_pow]
    exact levelTwo_square_mem_levelFour n _ hm

private theorem elementary_two_iso (N : Type*) [Group N] [Finite N] (hs : ∀ x : N, x ^ 2 = 1) :
    ∃ l : ℕ, Nat.card N = 2 ^ l ∧ Nonempty (N ≃* Multiplicative (Fin l → ZMod 2)) := by
  classical
  have hi (x : N) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hs x)
  letI : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun x y ↦ (hi (x * y)).symm.trans (by rw [_root_.mul_inv_rev, hi, hi]) }
  letI : Module (ZMod 2) (Additive N) :=
    AddCommGroup.zmodModule (fun x ↦ congrArg Additive.ofMul (hs x.toMul))
  letI : Finite (Additive N) := ‹Finite N›
  letI : Module.Finite (ZMod 2) (Additive N) := Module.Finite.of_finite
  refine ⟨finrank (ZMod 2) (Additive N), ?_, ⟨(Module.finBasis (ZMod 2) (Additive N)).equivFun.toAddEquiv.toMultiplicative⟩⟩
  change Nat.card (Additive N) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

private theorem kernel_rank_arithmetic {e f D M l p s : ℕ} (he : 0 < e) (hs : 0 < s)
    (h : 2 * (2 ^ f) ^ ((2 * e - 1) * D) * s =
      2 ^ (p + 1) * (2 ^ f) ^ (M + (e - 1) * D) * s * 2 ^ l) :
    l = f * (e * D - M) - p := by
  have heq : 2 ^ (1 + f * ((2 * e - 1) * D)) = 2 ^ ((p + 1) + f * (M + (e - 1) * D) + l) := by
    apply Nat.eq_of_mul_eq_mul_right hs
    simpa only [pow_add, pow_one, pow_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hexp := Nat.pow_right_injective (by decide : 2 ≤ 2) heq
  rw [show 2 * e - 1 = e + (e - 1) by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add] at hexp
  rw [Nat.mul_sub]
  omega

private theorem kernel_iso_of_orders (N : Type*) [Group N] [Finite N] (hsq : ∀ x : N, x ^ 2 = 1)
    {e f D M p s : ℕ} (he : 0 < e) (hs : 0 < s)
    (h : 2 * (2 ^ f) ^ ((2 * e - 1) * D) * s =
      2 ^ (p + 1) * (2 ^ f) ^ (M + (e - 1) * D) * s * Nat.card N) :
    Nonempty (N ≃* Multiplicative (Fin (f * (e * D - M) - p) → ZMod 2)) := by
  obtain ⟨l, hN, iso⟩ := elementary_two_iso N hsq
  rw [hN] at h
  rw [← kernel_rank_arithmetic he hs h]
  exact iso

private theorem card_range_mul_ker {E H : Type*} [Group E] [Group H] (ρ : E →* H) :
    Nat.card E = Nat.card ρ.range * Nat.card ρ.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ρ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv]

private theorem range_comp_surjection {G E H : Type*} [Group G] [Group E] [Group H]
    (π : G →* E) (hπ : Function.Surjective π) (ρ : E →* H) : ρ.range = (ρ.comp π).range := by
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hπ, ← MonoidHom.range_eq_map]

/-- The kernel on the finite group E is elementary abelian, with the rank of (3.7). -/
theorem corollary_3_4_kernel (hn : 0 < n) :
    let e := ramificationIndex (Integers F)
    let f := residueDegree F
    let D := n * (2 * n + 1)
    let r := f * (e * D - 2 * n * ((e + 1) / 2)) - (if Even e then 0 else 1)
    Nonempty ((levelFourTau F n ψ hψ).asGroupHom.ker ≃*
      Multiplicative (Fin r → ZMod 2)) := by
  classical
  let ρ := (levelFourTau F n ψ hψ).asGroupHom
  let N := ρ.ker
  letI := levelFourExtension_finite F n ψ hψ hn
  letI : Finite N := Subtype.finite
  let π := QuotientGroup.mk' (levelFourSharp F n ψ hψ)
  have him : ρ.range = latticeWeilImage F n ψ hψ :=
    range_comp_surjection π (QuotientGroup.mk'_surjective _) ρ
  let e := ramificationIndex (Integers F)
  let f := residueDegree F
  let D := n * (2 * n + 1)
  let M := 2 * n * ((e + 1)/2)
  let p : ℕ := if Even e then 0 else 1
  let s := Nat.card (K (Residue F) n)
  have hm : congruenceScalarOrder F = 2 ^ (p + 1) := by
    simp only [p, congruenceScalarOrder, e]
    split <;> decide
  have ord := corollary_3_4_relative_orders F n ψ hψ hn
  have qpow : residueCard F = 2 ^ f := residueCard_eq_two_pow F
  have hE : Nat.card (levelFourExtension F n ψ hψ) = 2 * (2 ^ f) ^ ((2 * e - 1) * D) * s :=
    ord.2.1.trans (congrArg (fun q : ℕ ↦ 2 * q ^ ((2 * e - 1) * D) * s) qpow)
  have hG : Nat.card ρ.range = 2 ^ (p + 1) * (2 ^ f) ^ (M + (e - 1) * D) * s :=
    (congrArg (fun S : Subgroup (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦ Nat.card S) him).trans
      (ord.2.2.trans (congrArg₂ (fun m q : ℕ ↦ m * q ^ (M + (e - 1) * D) * s) hm qpow))
  exact kernel_iso_of_orders (↥N) (levelFourTau_ker_sq F n ψ hψ)
    (D := D) (M := M) (p := p) (f := f) (ramificationIndex_pos F)
    (Nat.card_pos (α := K (Residue F) n))
    (hE.symm.trans ((card_range_mul_ker ρ).trans (congrArg (· * Nat.card N) hG)))

end Char2Theta.Dyadic

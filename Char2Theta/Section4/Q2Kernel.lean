import Char2Theta.Section4.Q2Gates
import Char2Theta.Section3.GroupOrders

/-!
# ℚ₂ 上模四格表示的核

命题 4.1 描述有限覆盖上格表示的核在模四辛群中的像。用参数为二的短根和差根
实现零对角与零迹方向，再用第三章的核阶确定整个像，并给出正秩时的初等二群同构。
-/
set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.Q2
open Matrix
open scoped Char2Theta.Dyadic.BorelTopology Classical
local notation "F" => ℚ_[2]
local notation "O" => Integers F
variable (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "B" => Matrix (Fin n) (Fin n) F₂
local notation "V" => B × B × B
local notation "M₄" => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 4)
local notation "N" => MonoidHom.ker (Representation.asGroupHom (levelFourTau F n ψ hψ))
local notation "π" => QuotientGroup.mk' (levelFourSharp F n ψ hψ)

/-- The coefficient identification from §4.1; it fixes all integer residue classes. -/
def fourCoefficients : A O ≃+* ZMod 4 := Classical.choice parameters.2.2.2.2

/-- The right arrow of (2.6) in the coordinates of Proposition 4.1. -/
def modFourProjection : levelFourExtension F n ψ hψ →* K (ZMod 4) n :=
  (symplecticMap n fourCoefficients.toRingHom).comp (levelFourReduction F n ψ hψ)

/-- The matrix I + 2T, using the additive inclusion of binary entries into ℤ/4. -/
def kernelMatrix (v : V) : M₄ :=
  1 + (fromBlocks v.1 v.2.1 v.2.2 v.1.transpose).map twoLift

/-- Binary matrix directions realized by the actual representation kernel. -/
def Realized (v : V) : Prop :=
  ∃ x : N, (modFourProjection n ψ hψ x.val).val = kernelMatrix n v

/-- The independent binary block equations in the statement of Proposition 4.1. -/
def KernelBlockConditions (v : V) : Prop :=
  v.2.1.IsSymm ∧ v.2.2.IsSymm ∧ v.2.1.diag = 0 ∧ v.2.2.diag = 0 ∧ v.1.trace = 0

local notation "D" => Realized n ψ hψ
local notation "P" => modFourProjection n ψ hψ
local notation "r₄" => fourCoefficients.toRingHom.comp (Ideal.Quotient.mk (rationalIdeal O 4))

/-- The projection is injective on the kernel of the descended lattice action. -/
theorem kernel_projection_injective :
    Function.Injective ((P).comp (N).subtype) := by
  have criterion {A U S : Type} [Group A] [Group U] [Group S] (L : Subgroup A) [L.Normal]
      (t : A ⧸ L →* U) (p : A ⧸ L →* S)
      (hk : ∀ a, t (QuotientGroup.mk' L a) = 1 → p (QuotientGroup.mk' L a) = 1 → a ∈ L) :
      Function.Injective (p.comp t.ker.subtype) := by
    refine (injective_iff_map_eq_one (p.comp t.ker.subtype)).2 ?_
    rintro ⟨x, hx⟩ hp
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective L x
    exact Subtype.ext ((QuotientGroup.eq_one_iff a).2 (hk a hx hp))
  apply criterion (levelFourSharp F n ψ hψ) (levelFourTau F n ψ hψ).asGroupHom (P)
  intro a ht hp
  have inj : Function.Injective (symplecticMap n fourCoefficients.toRingHom) := by
    intro x y he
    exact Subtype.ext (Matrix.map_injective (f := fourCoefficients.toRingHom)
      fourCoefficients.injective (congrArg Subtype.val he))
  exact ⟨congrArg (fun u : (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦ u.val) ht,
    inj (hp.trans (map_one (symplecticMap n fourCoefficients.toRingHom)).symm)⟩

/-- An integral lift's field matrix determines its matrix after projection to ℤ/4. -/
theorem integral_projection_matrix (g : metaplecticK F n ψ hψ)
    (m : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O)
    (hg : (metaplecticProjection F n ψ hψ g.val).val = m.map (Integers F).val.toRingHom) :
    (P (π g)).val = m.map r₄ := by
  let k := metaplecticIntegralProjection F n ψ hψ g
  have eq : k.val.map (Integers F).val.toRingHom = m.map (Integers F).val.toRingHom :=
    (congrArg Subtype.val (metaplecticIntegralProjection_spec F n ψ hψ g)).trans hg
  have hk : k.val = m := Matrix.map_injective Subtype.val_injective eq
  change (k.val.map (Ideal.Quotient.mk (rationalIdeal O 4))).map fourCoefficients.toRingHom = _
  rw [hk]
  rfl

/-- The difference-root matrix on both diagonal blocks, at every integral parameter. -/
theorem difference_projection (i j : Fin n) (h : i ≠ j) (t : O) :
    (P (π (integralCanonicalDifferenceRoot F n ψ hψ i j h t))).val =
      fromBlocks (transvection i j (r₄ t)) 0 0 (transvection j i (-(r₄ t))) := by
  let g := integralCanonicalDifferenceRoot F n ψ hψ i j h t
  let m := fromBlocks (transvection i j t) 0 0 (transvection j i (-t))
  have mapped {S : Type} [CommRing S] (f : O →+* S) :
      m.map f = fromBlocks (transvection i j (f t)) 0 0 (transvection j i (-(f t))) := by
    simp [m, transvection, fromBlocks_map, Matrix.map_add _ f.map_add,
      Matrix.map_one _ f.map_zero f.map_one, Matrix.map_zero _ f.map_zero, Matrix.map_single]
  have hg : (metaplecticProjection F n ψ hψ g.val).val = m.map (Integers F).val.toRingHom := by
    exact (canonicalDifferenceRoot_matrix F n ψ hψ i j h (t : F)).trans
      (mapped (Integers F).val.toRingHom).symm
  exact (integral_projection_matrix n ψ hψ g m hg).trans (mapped r₄)

/-- Square-zero products make the set of realized directions closed under addition. -/
theorem realized_add {v w : V} (hv : D v) (hw : D w) : D (v + w) := by
  obtain ⟨x, hx⟩ := hv
  obtain ⟨y, hy⟩ := hw
  let q := ((K (ZMod 4) n).subtype.comp (P)).comp (N).subtype
  refine ⟨x * y, (q.map_mul x y).trans ((congrArg₂ (· * ·) hx hy).trans ?_)⟩
  let T (u : V) := fromBlocks u.1 u.2.1 u.2.2 u.1.transpose
  have zeroProduct : (T v).map twoLift * (T w).map twoLift = 0 := by
    have h : ∀ a b : F₂, twoLift a * twoLift b = 0 := by decide
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ h (T v i k) (T w k j)
  change (1 + (T v).map twoLift) * (1 + (T w).map twoLift) = 1 + (T (v + w)).map twoLift
  have hadd : T (v + w) = T v + T w :=
    (fromBlocks_add _ _ _ _ _ _ _ _).symm
  simp only [hadd, Matrix.map_add _ twoLift.map_add, add_mul, mul_add, Matrix.one_mul,
    Matrix.mul_one, zeroProduct, add_zero]
  abel

/-- Finite sums of realized directions are realized, including the empty sum. -/
theorem realized_sum {ι : Type*} (s : Finset ι) (v : ι → V) (hv : ∀ i ∈ s, D (v i)) :
    D (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_⟩
    simp [kernelMatrix, Matrix.fromBlocks_zero, Matrix.map_zero _ twoLift.map_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact realized_add n ψ hψ (hv i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))

/-- Even difference roots and the two even short roots give the three off-diagonal directions. -/
theorem realized_off_diagonal (i j : Fin n) (h : i ≠ j) :
    D (single i j 1, 0, 0) ∧
    D (0, single i j 1 + single j i 1, 0) ∧
    D (0, 0, single i j 1 + single j i 1) := by
  have lift (g : metaplecticK F n ψ hψ) (v : V) (hg : tauLOperator F n ψ hψ g = 1)
      (hm : (P (π g)).val = kernelMatrix n v) : D v :=
    ⟨⟨π g, Units.ext hg⟩, hm⟩
  have form (v : V) : kernelMatrix n v =
      fromBlocks (1 + v.1.map twoLift) (v.2.1.map twoLift) (v.2.2.map twoLift)
        (1 + v.1.transpose.map twoLift) := by
    rw [kernelMatrix, fromBlocks_map]
    conv_lhs => lhs; rw [← fromBlocks_one (l := Fin n) (m := Fin n)]
    rw [fromBlocks_add, zero_add, zero_add]
  let s {R : Type} [Add R] [One R] [Zero R] (t : R) :=
    single i j t + single j i t
  have hc : ((2 * 1 : O) : F) = 2 := by
    change (Integers F).val.toRingHom (2 * 1) = 2
    rw [mul_one, map_ofNat]
  have negtwo : -(2 : ZMod 4) = 2 := by decide
  constructor
  · apply lift (integralCanonicalDifferenceRoot F n ψ hψ i j h (2 * 1)) _
      (tauL_differenceRoot_parameter_ideal F n ψ hψ i j h 1)
    rw [difference_projection, form, mul_one, map_ofNat]
    simp [transvection, transpose_single, Matrix.map_zero _ twoLift.map_zero, negtwo]
  have negForm : ((s (1 : F)).toBilin'.toQuadraticMap) =
      (2 : F) • (QuadraticMap.proj i j : QuadraticForm F (Fin n → F)) := by
    ext x
    simp [s, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply',
      Matrix.single_mulVec_eq, dotProduct_smul, QuadraticMap.proj_apply, smul_eq_mul]
    ring
  have hs : (s (1 : F)).IsSymm := by simp [s, Matrix.IsSymm, transpose_add, transpose_single, add_comm]
  have mapp {R : Type} [CommRing R] (f : O →+* R) :
      (s (2 : O)).map f = s (2 : R) := by
    simp [s, Matrix.map_add _ f.map_add, map_ofNat]
  constructor
  · let g := integralCanonicalShortRoot F n ψ hψ i j h (2 * 1)
    apply lift g _ (tauL_shortRoot_parameter_ideal F n ψ hψ i j h 1)
    let m : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O := fromBlocks 1 (s 2) 0 1
    have mapped {R : Type} [CommRing R] (f : O →+* R) :
        m.map f = fromBlocks 1 (s 2) 0 1 := by
      simp [m, fromBlocks_map, mapp, Matrix.map_one _ f.map_zero f.map_one, Matrix.map_zero _ f.map_zero]
    have field := canonicalShortRoot_matrix F n ψ hψ i j h ((2 * 1 : O) : F)
    have eq : (metaplecticProjection F n ψ hψ g.val).val = m.map (Integers F).val.toRingHom :=
      field.trans ((by rw [hc] : fromBlocks 1
        (single i j ((2 * 1 : O) : F) + single j i ((2 * 1 : O) : F)) 0 1 =
        fromBlocks 1 (s (2 : F)) 0 1).trans (mapped _).symm)
    refine ((integral_projection_matrix n ψ hψ g m eq).trans (mapped r₄)).trans ?_
    rw [form]
    simp [s, Matrix.map_add _ twoLift.map_add, Matrix.map_zero _ twoLift.map_zero]
  · let g := integralCanonicalNegativeShortRoot F n ψ hψ i j h (2 * 1)
    apply lift g _ (tauL_negativeShortRoot_parameter_ideal F n ψ hψ i j h 1)
    let m : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O := fromBlocks 1 0 (s 2) 1
    have mapped {R : Type} [CommRing R] (f : O →+* R) :
        m.map f = fromBlocks 1 0 (s 2) 1 := by
      simp [m, fromBlocks_map, mapp, Matrix.map_one _ f.map_zero f.map_one, Matrix.map_zero _ f.map_zero]
    have field : (metaplecticProjection F n ψ hψ g.val).val =
        fromBlocks 1 0 (s (2 : F)) 1 := by
      let pr (y : Mp F n ψ hψ) := (metaplecticProjection F n ψ hψ y).val
      let op (Q : QuadraticForm F (Fin n → F)) := pr
        (canonicalNegativeQuadraticRoot F n ψ hψ Q (.ofAdd ((2 * 1 : O) : F)))
      exact (congrArg pr (integralCanonicalNegativeShortRoot_val F n ψ hψ i j h (2 * 1))).trans
        ((congrArg op negForm.symm).trans ((canonicalNegativeQuadraticRoot_matrix F n ψ hψ
          (s (1 : F)) hs ((2 * 1 : O) : F)).trans (by
            rw [hc]; simp [s, smul_add, smul_single, smul_eq_mul])))
    have eq := field.trans (mapped (Integers F).val.toRingHom).symm
    refine ((integral_projection_matrix n ψ hψ g m eq).trans (mapped r₄)).trans ?_
    rw [form]
    simp [s, Matrix.map_add _ twoLift.map_add, Matrix.map_zero _ twoLift.map_zero]

/-- The difference-root torus at −1 realizes a pair of diagonal bits in the linear block. -/
theorem realized_diagonal_pair (i j : Fin n) (h : i ≠ j) :
    D (single i i 1 + single j j 1, 0, 0) := by
  let X := integralCanonicalDifferenceRootHom F n ψ hψ i j h
  let Y := integralCanonicalDifferenceRootHom F n ψ hψ j i h.symm
  let g := canonicalRootTorusWord X Y (-1)
  have residue : Ideal.Quotient.mk (rationalIdeal O 2) (↑(-1 : Oˣ) : O) = 1 := by
    change Ideal.Quotient.mk (rationalIdeal O 2) (-(1 : O)) = (1 : R O)
    rw [map_neg, map_one, CharTwo.neg_eq]
  have hw := canonicalRootTorusWord_trivial (tauL F n ψ hψ) X Y 2
    (tauL_differenceRoot_congr F n ψ hψ i j h)
    (tauL_differenceRoot_congr F n ψ hψ j i h.symm) (-1) residue
  refine ⟨⟨π g, Units.ext hw⟩, ?_⟩
  let f := ((K (ZMod 4) n).subtype.comp (P)).comp (π)
  have hx (t : O) : f (X (.ofAdd t)) =
      fromBlocks (transvection i j (r₄ t)) 0 0 (transvection j i (-(r₄ t))) :=
    difference_projection n ψ hψ i j h t
  have hy (t : O) : f (Y (.ofAdd t)) =
      fromBlocks (transvection j i (r₄ t)) 0 0 (transvection i j (-(r₄ t))) :=
    difference_projection n ψ hψ j i h.symm t
  have square (k l : Fin n) (hkl : k ≠ l) (s : ZMod 4) (hs : s = 1 ∨ s = -1) :
      (transvection k l s * transvection l k (-s) * transvection k l s) *
        (transvection k l s * transvection l k (-s) * transvection k l s) =
      1 + (single k k 2 + single l l 2) := by
    have kl (u v : Fin n) (x y : ZMod 4) :
        single u k x * single l v y = 0 := single_mul_single_of_ne x u k l hkl y
    have lk (u v : Fin n) (x y : ZMod 4) :
        single u l x * single k v y = 0 := single_mul_single_of_ne x u l k hkl.symm y
    rcases hs with rfl | rfl <;>
      simp only [transvection, mul_add, add_mul, add_zero, single_mul_single_same, kl, lk,
        one_mul, mul_one, neg_neg, neg_one_mul]
    all_goals
      ext u v
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      split_ifs <;> decide
  change f g = _
  simp only [g, canonicalRootTorusWord, canonicalRootWeylWord, map_mul, hx, hy, Units.val_neg, Units.val_one,
    inv_neg, inv_one, neg_neg, map_neg, map_one, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have top := square i j h (-1) (Or.inr rfl)
  have bottom := square j i h.symm 1 (Or.inl rfl)
  simp only [neg_neg] at top
  rw [top, bottom]
  rw [kernelMatrix, fromBlocks_map]
  conv_rhs => lhs; rw [← fromBlocks_one (l := Fin n) (m := Fin n)]
  rw [fromBlocks_add]
  simp [transpose_add, transpose_single,
    Matrix.map_add _ twoLift.map_add, Matrix.map_zero _ twoLift.map_zero, add_comm]

/-- All trace-zero linear blocks are sums of difference-root directions. -/
theorem realized_trace_zero (p : Fin n) (a : B) (ha : a.trace = 0) : D (a, 0, 0) := by
  let piece (i j : Fin n) := single i j (a i j) +
    (if j = i then single p p (a i j) else 0)
  have zero : D ((0 : B), (0 : B), (0 : B)) := by
    change D (0 : V)
    simpa using realized_sum n ψ hψ (∅ : Finset Unit) (fun _ ↦ (0 : V)) (by simp)
  have bit : ∀ t : F₂, t = 0 ∨ t = 1 := by decide
  have dir (i j : Fin n) : D (piece i j, 0, 0) := by
    rcases bit (a i j) with hz | ho
    · simpa [piece, hz] using zero
    by_cases hij : i = j
    · subst j
      by_cases hip : i = p
      · subst i
        simpa [piece, ho, ← single_add, show (1 : F₂) + 1 = 0 by decide] using zero
      · simpa [piece, ho] using realized_diagonal_pair n ψ hψ i p hip
    · simpa [piece, ho, Ne.symm hij] using (realized_off_diagonal n ψ hψ i j hij).1
  have total := realized_sum n ψ hψ Finset.univ (fun i ↦ ∑ j, (piece i j, (0 : B), (0 : B)))
    (fun i _ ↦ realized_sum n ψ hψ Finset.univ _ (fun j _ ↦ dir i j))
  have hm : ∑ i, ∑ j, piece i j = a := by
    simp only [piece, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← matrix_eq_sum_single a]
    change a + (∑ i, (singleAddMonoidHom p p) (a i i)) = a
    rw [← map_sum, show ∑ i, a i i = 0 from ha, map_zero, add_zero]
  convert total using 1
  apply Prod.ext
  · simpa only [Prod.fst_sum] using hm.symm
  · apply Prod.ext <;> simp [Prod.snd_sum]

/-- Every alternating binary matrix occurs in either off-diagonal block. -/
theorem realized_alternating (b : B) (hs : b.IsSymm) (hd : b.diag = 0) :
    D (0, b, 0) ∧ D (0, 0, b) := by
  let u : B := fun i j ↦ if i < j then b i j else 0
  have recov : u + u.transpose = b := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [u, h, not_lt.mpr h.le]
    · simpa [u] using (congrFun hd i).symm
    · simp [u, h, not_lt.mpr h.le, hs.apply]
  let piece (i j : Fin n) := single i j (u i j) + single j i (u i j)
  have pieces : (∑ i, ∑ j, piece i j) = b := by
    rw [← recov]
    simp only [piece, Finset.sum_add_distrib, ← matrix_eq_sum_single u]
    congr 1
    calc
      _ = ∑ i, ∑ j, (single i j (u i j)).transpose := by simp only [transpose_single]
      _ = (∑ i, ∑ j, single i j (u i j)).transpose := by simp only [transpose_sum]
      _ = _ := congrArg transpose (matrix_eq_sum_single u).symm
  have zero : D ((0 : B), (0 : B), (0 : B)) := by
    change D (0 : V)
    simpa using realized_sum n ψ hψ (∅ : Finset Unit) (fun _ ↦ (0 : V)) (by simp)
  have step (i j : Fin n) : D (0, piece i j, 0) ∧ D (0, 0, piece i j) := by
    by_cases h : i < j
    · have bit : ∀ t : F₂, t = 0 ∨ t = 1 := by decide
      rcases bit (b i j) with hz | ho
      · simpa [piece, u, h, hz] using And.intro zero zero
      · simpa [piece, u, h, ho] using (realized_off_diagonal n ψ hψ i j h.ne).2
    · simpa [piece, u, h] using And.intro zero zero
  have total (v : Fin n → Fin n → V) (hv : ∀ i j, D (v i j)) : D (∑ i, ∑ j, v i j) :=
    realized_sum n ψ hψ _ _ (fun i _ ↦ realized_sum n ψ hψ _ _ (fun j _ ↦ hv i j))
  constructor
  · convert total _ (fun i j ↦ (step i j).1) using 1
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext <;> simp [Prod.snd_sum, Prod.fst_sum, pieces]
  · convert total _ (fun i j ↦ (step i j).2) using 1
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext <;> simp [Prod.snd_sum, Prod.fst_sum, pieces]

/-- The number of block triples satisfying the equations of Proposition 4.1. -/
theorem kernel_blocks_card (hn : 0 < n) :
    Nat.card {v : V // KernelBlockConditions n v} = 2 ^ (2 * n ^ 2 - n - 1) := by
  classical
  let p : Fin n := ⟨0, hn⟩
  let Tr := {a : B // a.trace = 0}
  let Alt := {b : B // b.IsSymm ∧ b.diag = 0}
  let Edge := {q : Sym2 (Fin n) // ¬q.IsDiag}
  let split : {v : V // KernelBlockConditions n v} ≃ Tr × Alt × Alt :=
    { toFun := fun v ↦ (⟨v.val.1, v.property.2.2.2.2⟩,
                        ⟨v.val.2.1, v.property.1, v.property.2.2.1⟩,
                        ⟨v.val.2.2, v.property.2.1, v.property.2.2.2.1⟩)
      invFun := fun z ↦ ⟨(z.1.val, z.2.1.val, z.2.2.val), z.2.1.property.1,
        z.2.2.property.1, z.2.1.property.2, z.2.2.property.2, z.1.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let strip : B ≃ Tr × F₂ :=
    { toFun := fun a ↦ (⟨a - single p p a.trace, by simp⟩, a.trace)
      invFun := fun z ↦ z.1.val + single p p z.2
      left_inv := fun a ↦ sub_add_cancel _ _
      right_inv := by
        rintro ⟨⟨a, ha⟩, t⟩
        apply Prod.ext
        · apply Subtype.ext
          simp [ha]
        · simp [ha] }
  let entry (f : Edge → F₂) (q : Sym2 (Fin n)) := if h : q.IsDiag then 0 else f ⟨q, h⟩
  let alt : Alt ≃ (Edge → F₂) :=
    { toFun := fun b q ↦ Sym2.lift ⟨b.val, fun i j ↦ b.property.1.apply j i⟩ q.val
      invFun := fun f ↦ ⟨fun i j ↦ entry f (Sym2.mk i j),
        IsSymm.ext (fun i j ↦ congrArg (entry f) Sym2.eq_swap), by
          funext i; simp [diag, entry]⟩
      left_inv := by
        intro b
        apply Subtype.ext
        ext i j
        by_cases h : i = j
        · subst j
          simpa [entry] using (congrFun b.property.2 i).symm
        · simp [entry, h]
      right_inv := by
        intro f
        funext q
        obtain ⟨q, hq⟩ := q
        induction q using Sym2.ind with
        | _ i j => exact dif_neg hq }
  have hB : Nat.card B = 2 ^ (n ^ 2) := by
    change Nat.card (Fin n → Fin n → F₂) = _
    simp [← pow_mul, pow_two]
  have ht : Nat.card Tr = 2 ^ (n ^ 2 - 1) := by
    have h := (Nat.card_congr strip).symm
    rw [Nat.card_prod, Nat.card_zmod, hB] at h
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [h, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hn.ne'))]
  have hb : Nat.card Alt = 2 ^ n.choose 2 := by
    rw [Nat.card_congr alt, Nat.card_fun, Nat.card_zmod]
    rw [show Nat.card Edge = n.choose 2 by exact (Sym2.natCard_subtype_not_diag (Fin n)).trans (by rw [Nat.card_fin])]
  rw [Nat.card_congr split, Nat.card_prod, Nat.card_prod, ht, hb, ← pow_add, ← pow_add]
  congr 1
  have h := Nat.even_mul_pred_self n
  rw [Nat.choose_two_right, ← two_mul, Nat.mul_div_cancel' h.two_dvd, Nat.mul_sub_left_distrib]
  rw [pow_two, Nat.mul_one]
  have : n ≤ n * n := Nat.le_mul_of_pos_right n hn
  omega

/-- The image in the full mod-four symplectic group is exactly the displayed matrix set. -/
theorem proposition_4_1_image (hn : 0 < n) (g : K (ZMod 4) n) :
    g ∈ ((P).comp (N).subtype).range ↔ ∃ a b c : B,
      b.IsSymm ∧ c.IsSymm ∧ b.diag = 0 ∧ c.diag = 0 ∧ a.trace = 0 ∧
      g.val = 1 + (fromBlocks a b c a.transpose).map twoLift := by
  let Blocks := {v : V // KernelBlockConditions n v}
  have occurs (v : Blocks) : D v.val := by
    obtain ⟨⟨a,b,c⟩, hb, hc, db, dc, tr⟩ := v
    let p : Fin n := ⟨0, hn⟩
    have h := realized_add n ψ hψ (realized_add n ψ hψ (realized_trace_zero n ψ hψ p a tr)
      (realized_alternating n ψ hψ b hb db).1) (realized_alternating n ψ hψ c hc dc).2
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using h
  let lift (v : Blocks) : N := (occurs v).choose
  have mat (v : Blocks) : (P (lift v).val).val = kernelMatrix n v.val := (occurs v).choose_spec
  have inj : Function.Injective lift := by
    intro v w h
    have eq := (mat v).symm.trans ((congrArg (fun x : N ↦ (P x.val).val) h).trans (mat w))
    have block := Matrix.map_injective twoLift_injective (add_left_cancel eq)
    apply Subtype.ext
    exact Prod.ext (congrArg toBlocks₁₁ block) (Prod.ext (congrArg toBlocks₁₂ block)
      (congrArg toBlocks₂₁ block))
  let e := ramificationIndex O
  let f := residueDegree F
  let r := f * (e * (n * (2 * n + 1)) - 2 * n * ((e + 1) / 2)) - (if Even e then 0 else 1)
  have rank_eq : r = 2 * n ^ 2 - n - 1 := by
    dsimp only [r, e, f]
    norm_num [parameters.1, parameters.2.1]
    rw [Nat.mul_add, Nat.mul_one, show n * (2 * n) = 2 * n ^ 2 by ring]
    omega
  have known := corollary_3_4_kernel F n ψ hψ hn
  letI := levelFourExtension_finite F n ψ hψ hn
  have cardN : Nat.card N = 2 ^ (2 * n ^ 2 - n - 1) := by
    rw [Nat.card_congr (Classical.choice known).toEquiv]
    change Nat.card (Fin r → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, rank_eq]
  have onto := ((Nat.bijective_iff_injective_and_card lift).2
    ⟨inj, (kernel_blocks_card n hn).trans cardN.symm⟩).2
  change (∃ x : N, P x.val = g) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, hv⟩ := onto x
    have he : P (lift v).val = g := (congrArg (fun z : N ↦ P z.val) hv).trans hx
    exact ⟨v.val.1, v.val.2.1, v.val.2.2, v.property.1, v.property.2.1,
      v.property.2.2.1, v.property.2.2.2.1, v.property.2.2.2.2,
      (congrArg Subtype.val he.symm).trans (mat v)⟩
  · rintro ⟨a,b,c,hb,hc,db,dc,tr,he⟩
    let v : Blocks := ⟨(a,b,c), hb, hc, db, dc, tr⟩
    exact ⟨lift v, Subtype.ext ((mat v).trans he.symm)⟩

/-- The representation kernel is elementary abelian of rank 2n² − n − 1. -/
theorem proposition_4_1_rank (hn : 0 < n) :
    Nonempty (N ≃* Multiplicative (Fin (2 * n ^ 2 - n - 1) → ZMod 2)) := by
  let e := ramificationIndex O
  let f := residueDegree F
  let r := f * (e * (n * (2 * n + 1)) - 2 * n * ((e + 1) / 2)) - (if Even e then 0 else 1)
  have rank_eq : r = 2 * n ^ 2 - n - 1 := by
    dsimp only [r, e, f]
    norm_num [parameters.1, parameters.2.1]
    rw [Nat.mul_add, Nat.mul_one, show n * (2 * n) = 2 * n ^ 2 by ring]
    omega
  exact (congrArg (fun k ↦ Nonempty (N ≃* Multiplicative (Fin k → ZMod 2))) rank_eq).mp
    (corollary_3_4_kernel F n ψ hψ hn)

/-- The two group orders accompanying Proposition 4.1. -/
theorem level_four_orders (hn : 0 < n) :
    Nat.card (levelFourExtension F n ψ hψ) = 2 ^ (n * (2 * n + 1) + 1) * Nat.card (K F₂ n) ∧
    Nat.card (G n ψ hψ) = 2 ^ (2 * n + 2) * Nat.card (K F₂ n) := by
  let b := Classical.choice parameters.2.2.2.1
  have inj : Function.Injective (symplecticMap n b.toRingHom) := by
    intro x y h
    exact Subtype.ext (Matrix.map_injective (f := b.toRingHom) b.injective (congrArg Subtype.val h))
  have hR := Nat.card_eq_of_bijective (symplecticMap n b.toRingHom)
    ⟨inj, local_symplecticMap_surjective n b.toRingHom b.surjective⟩
  have ord := corollary_3_4_relative_orders F n ψ hψ hn
  simp only [parameters.1, residueCard_eq_two_pow, parameters.2.1,
    congruenceScalarOrder] at ord
  norm_num at ord
  simp only [← Nat.card_eq_fintype_card] at ord
  rw [← ord.1, hR] at ord
  constructor
  · simpa only [pow_succ, Nat.mul_comm (2 ^ _) 2] using ord.2.1
  · simpa only [pow_add, show 2 ^ 2 = 4 by decide, Nat.mul_comm (2 ^ _) 4] using ord.2.2

end Char2Theta.Dyadic.Q2

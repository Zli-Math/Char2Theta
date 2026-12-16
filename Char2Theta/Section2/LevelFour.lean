import Char2Theta.Section2.LatticeRepresentation
import Mathlib.RingTheory.LocalRing.Pullback
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# 模四下降、固定向量与有限扩张（§2.2）

本文件比较模四相同的积分辛矩阵在原格表示上的提升。整数环沿模四约化的
拉回环同时记录两个矩阵。对称剪切与 Weyl 元素在这个局部环上生成辛群，
而两次投影给出相同的格算子。这给出整个 `K(4)` 上作用平凡的唯一提升。由此构造正规分裂及其拓扑群同构，
证明有限中心扩张 (2.6) 的正合性，并把原不可约格表示下降到有限商。

继而证明完整 Schwartz–Bruhat 空间中的 `K♯(4)` 固定向量恰为 `S_L`，
在实际有限商中构造中心负符号的交换子，得到中心核包含于导出群及扩张不分裂。
最后选取归一化集合截面，构造 `μ₂` 值 2-cocycle，证明截面无关性与
复系数二上同调类非零。命题 2.2–2.4 及式 (2.6) 的后续结论集中在本文件。
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Char2Theta.Dyadic
noncomputable section
open Matrix

/-- Symplectic matrices lift through a surjective homomorphism of commutative local rings. -/
theorem local_symplecticMap_surjective {O S : Type*} [CommRing O] [IsLocalRing O]
    [CommRing S] [IsLocalRing S] (n : ℕ) (f : O →+* S) (hf : Function.Surjective f) :
    Function.Surjective (symplecticMap n f) := by
  classical
  letI := IsLocalHom.of_surjective f hf
  let s (x : S) := (hf x).choose
  have hs (x : S) : f (s x) = x := (hf x).choose_spec
  have liftM (A : Matrix (Fin n) (Fin n) S) : (A.map s).map f = A :=
    Matrix.ext fun i j ↦ hs (A i j)
  let H := (K O n).map f.mapMatrix.toMonoidHom
  have hu (A : Matrix (Fin n) (Fin n) S) (hA : A.IsSymm) : fromBlocks 1 A 0 1 ∈ H := by
    refine ⟨fromBlocks 1 (A.map s) 0 1, ?_, ?_⟩
    · change fromBlocks 1 (A.map s) 0 1 ∈ K O n
      rw [SymplecticGroup.fromBlocks_mem_iff]
      simp [(hA.map s).eq]
    · change (fromBlocks 1 (A.map s) 0 1).map f = _
      simp [fromBlocks_map, liftM]
  have hl (A : Matrix (Fin n) (Fin n) S) (hA : A.IsSymm) : fromBlocks 1 0 A 1 ∈ H := by
    refine ⟨fromBlocks 1 0 (A.map s) 1, ?_, ?_⟩
    · change fromBlocks 1 0 (A.map s) 1 ∈ K O n
      rw [SymplecticGroup.fromBlocks_mem_iff]
      simp [(hA.map s).eq]
    · change (fromBlocks 1 0 (A.map s) 1).map f = _
      simp [fromBlocks_map, liftM]
  have hd (A : Matrix (Fin n) (Fin n) S) (hA : IsUnit A) :
      fromBlocks A 0 0 (A⁻¹)ᵀ ∈ H := by
    let B := A.map s
    have he : f.mapMatrix B = A := liftM A
    have hB : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_of_map_unit f B.det (by
      rw [RingHom.map_det, he]
      exact (isUnit_iff_isUnit_det A).mp hA))
    letI := hB.invertible
    letI := hA.invertible
    have hi : f.mapMatrix B⁻¹ = A⁻¹ := by
      have hx : f.mapMatrix B⁻¹ * A = 1 := by
        rw [← he, ← map_mul]
        simp
      calc
        _ = f.mapMatrix B⁻¹ * A * A⁻¹ := (mul_inv_cancel_right_of_invertible _ _).symm
        _ = A⁻¹ := by rw [hx, Matrix.one_mul]
    refine ⟨fromBlocks B 0 0 (B⁻¹)ᵀ, ?_, ?_⟩
    · change fromBlocks B 0 0 (B⁻¹)ᵀ ∈ K O n
      rw [SymplecticGroup.fromBlocks_mem_iff]
      simp [← transpose_mul]
    · change (fromBlocks B 0 0 (B⁻¹)ᵀ).map f = _
      change B.map f = A at he
      change (B⁻¹).map f = A⁻¹ at hi
      simp [fromBlocks_map, transpose_map, he, hi]
  intro g
  obtain ⟨M, hM, hx⟩ := local_symplectic_mem_of_shears_levi H hu hl hd g
  exact ⟨⟨M, hM⟩, Subtype.ext hx⟩

/-- Symmetric shears generate over local rings, including the pullback along reduction. -/
theorem local_ring_symplectic_shears {O : Type*} [CommRing O] [IsLocalRing O]
    {n : ℕ} (H : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O))
    (hu : ∀ S : Matrix (Fin n) (Fin n) O, S.IsSymm → Matrix.fromBlocks 1 S 0 1 ∈ H)
    (hl : ∀ S : Matrix (Fin n) (Fin n) O, S.IsSymm → Matrix.fromBlocks 1 0 S 1 ∈ H)
    (g : K O n) : g.val ∈ H := by
  classical
  -- Present the local ring as a quotient of a local domain so that integral elimination applies.
  let T := MvPolynomial O ℤ
  let e : T →+* O := MvPolynomial.eval₂Hom (Int.castRingHom O) id
  have he (x : O) : e (MvPolynomial.X x) = x := MvPolynomial.eval₂Hom_X' _ _ x
  let P := (IsLocalRing.maximalIdeal O).comap e
  letI : P.IsPrime := Ideal.IsPrime.comap e
  let D := Localization.AtPrime P
  have hunit (x : P.primeCompl) : IsUnit (e x) := by
    by_contra hn
    exact x.property (show (x : T) ∈ P from hn)
  let f : D →+* O := IsLocalization.lift hunit
  have hf : Function.Surjective f := fun x ↦
    ⟨algebraMap T D (MvPolynomial.X x), (IsLocalization.lift_eq hunit _).trans (he x)⟩
  obtain ⟨g', hg'⟩ := local_symplecticMap_surjective n f hf g
  let H' := H.comap f.mapMatrix.toMonoidHom
  have hU (S : Matrix (Fin n) (Fin n) D) (hS : S.IsSymm) : fromBlocks 1 S 0 1 ∈ H' := by
    change (fromBlocks 1 S 0 1).map f ∈ H
    simpa [fromBlocks_map] using hu (S.map f) (hS.map f)
  have hL (S : Matrix (Fin n) (Fin n) D) (hS : S.IsSymm) : fromBlocks 1 0 S 1 ∈ H' := by
    change (fromBlocks 1 0 S 1).map f ∈ H
    simpa [fromBlocks_map] using hl (S.map f) (hS.map f)
  rw [← hg']
  exact local_symplectic_mem_of_upper_lower H' hU hL g'

/-- Upper long and sum roots, together with the standard Weyl matrix, suffice. -/
theorem local_ring_symplectic_root_matrices {O : Type*} [CommRing O] [IsLocalRing O]
    {n : ℕ} (H : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O))
    (hd : ∀ (i : Fin n) (t : O), Matrix.fromBlocks 1 (Matrix.single i i t) 0 1 ∈ H)
    (hs : ∀ (i j : Fin n), i ≠ j → ∀ t : O,
      Matrix.fromBlocks 1 (Matrix.single i j t + Matrix.single j i t) 0 1 ∈ H)
    (hw : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O) ∈ H)
    (g : K O n) : g.val ∈ H := by
  classical
  let U (S : Matrix (Fin n) (Fin n) O) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    fromBlocks (1 : Matrix (Fin n) (Fin n) O) S 0 1
  have hz : U 0 ∈ H := by simp [U, fromBlocks_one]
  have hadd {A B : Matrix (Fin n) (Fin n) O} (ha : U A ∈ H) (hb : U B ∈ H) :
      U (A + B) ∈ H := by simpa [U, fromBlocks_multiply, add_comm] using H.mul_mem ha hb
  have hsum (s : Finset (Fin n)) (v : Fin n → Matrix (Fin n) (Fin n) O)
      (hv : ∀ i ∈ s, U (v i) ∈ H) : U (∑ i ∈ s, v i) ∈ H := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd (hv a (Finset.mem_insert_self a s)) (ih (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)))
  have hu (S : Matrix (Fin n) (Fin n) O) (hS : S.IsSymm) : U S ∈ H := by
    rw [symmetric_matrix_root_decomposition S hS]
    apply hadd
    · exact hsum _ _ (fun i _ ↦ hd i _)
    · apply hsum
      intro i _
      apply hsum
      intro j _
      split_ifs with h
      · exact hs i j h.ne _
      · exact hz
  have hw' : (fromBlocks 0 (-1) 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O) ∈ H := by
    simpa [fromBlocks_multiply] using H.mul_mem (H.mul_mem hw hw) hw
  apply local_ring_symplectic_shears H hu _ g
  intro S hS
  simpa [U, fromBlocks_multiply] using H.mul_mem (H.mul_mem hw' (hu (-S) hS.neg)) hw

/-- Two symplectic matrices with the same reduction form a symplectic matrix over the pullback. -/
theorem symplectic_pullback_pair {O S : Type*} [CommRing O] [CommRing S]
    {n : ℕ} (f : O →+* S) (g h : K O n) (he : symplecticMap n f g = symplecticMap n f h) :
    ∃ z : K (f.pullback f) n, symplecticMap n (f.pullbackFst f) z = g ∧
      symplecticMap n (f.pullbackSnd f) z = h := by
  classical
  let P := f.pullback f
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) P := Matrix.of fun i j ↦
    ⟨(g.val i j, h.val i j), congrArg (fun z : K S n ↦ z.val i j) he⟩
  have check (u : P →+* O) (a : K O n) (ha : M.map u = a.val) :
      u.mapMatrix (M * J (Fin n) P * Mᵀ) = u.mapMatrix (J (Fin n) P) := by
    simp only [map_mul, RingHom.mapMatrix_apply, transpose_map, map_J, ha]
    exact SymplecticGroup.mem_iff.mp a.property
  have h₁ := check (f.pullbackFst f) g rfl
  have h₂ := check (f.pullbackSnd f) h rfl
  have hm : M ∈ K P n := by
    rw [SymplecticGroup.mem_iff]
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : Matrix _ _ O ↦ z i j) h₁)
      (congrArg (fun z : Matrix _ _ O ↦ z i j) h₂)
  exact ⟨⟨M, hm⟩, Subtype.ext rfl, Subtype.ext rfl⟩

/-- Matrix words admitting lifts whose two actions agree form a submonoid. -/
def equalActionMatrixMonoid {O S G E ι : Type*} [CommRing O] [CommRing S]
    [Monoid G] [Monoid E] [Fintype ι] [DecidableEq ι] (p : G →* Matrix ι ι S)
    (ρ : G →* E) (f₁ f₂ : O →+* S) : Submonoid (Matrix ι ι O) where
  carrier := {M | ∃ x y : G, p x = f₁.mapMatrix M ∧ p y = f₂.mapMatrix M ∧ ρ x = ρ y}
  one_mem' := ⟨1, 1, by simp, by simp, rfl⟩
  mul_mem' := by
    rintro M N ⟨x, y, hx, hy, he⟩ ⟨x', y', hx', hy', he'⟩
    exact ⟨x * x', y * y', by rw [map_mul, hx, hx', map_mul],
      by rw [map_mul, hy, hy', map_mul], by rw [map_mul, map_mul, he, he']⟩

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The projection from the actual integral cover, with integral target. -/
def metaplecticIntegralProjection : metaplecticK F n ψ hψ →* K (Integers F) n :=
  (MonoidHom.ofInjective (integralSymplecticMap_continuous_injective F n).2).symm.toMonoidHom.comp
    (((metaplecticProjection F n ψ hψ).comp (metaplecticK F n ψ hψ).subtype).codRestrict
      (integralSymplecticSubgroup F n) (fun g ↦ g.property))

/-- Its field-valued matrix is the original metaplectic projection. -/
theorem metaplecticIntegralProjection_spec (g : metaplecticK F n ψ hψ) :
    symplecticMap n (Integers F).val.toRingHom (metaplecticIntegralProjection F n ψ hψ g) =
      metaplecticProjection F n ψ hψ g.val := by
  exact MonoidHom.apply_ofInjective_symm (integralSymplecticMap_continuous_injective F n).2
    ⟨metaplecticProjection F n ψ hψ g.val, g.property⟩

/-- Every integral symplectic matrix has an actual integral metaplectic lift. -/
theorem metaplecticIntegralProjection_surjective :
    Function.Surjective (metaplecticIntegralProjection F n ψ hψ) := by
  intro g
  have hex := derivedIntertwinerProjection_surjective F n ψ hψ
    (symplecticMap n (Integers F).val.toRingHom g)
  let a := hex.choose
  have ha := hex.choose_spec
  let x : metaplecticK F n ψ hψ := ⟨a, ⟨g, ha.symm⟩⟩
  exact ⟨x, (integralSymplecticMap_continuous_injective F n).2
    ((metaplecticIntegralProjection_spec F n ψ hψ x).trans ha)⟩

/-- Congruent integral symplectic matrices admit actual lifts with identical lattice action. -/
theorem congruent_integral_lifts (g h : K (Integers F) n)
    (he : symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 4)) g =
      symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 4)) h) :
    ∃ x y : metaplecticK F n ψ hψ,
      metaplecticIntegralProjection F n ψ hψ x = g ∧
      metaplecticIntegralProjection F n ψ hψ y = h ∧
      tauLOperator F n ψ hψ x = tauLOperator F n ψ hψ y := by
  classical
  let f := Ideal.Quotient.mk (rationalIdeal (Integers F) 4)
  let P := f.pullback f
  letI : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  letI : IsLocalRing P := RingHom.isLocalRing_pullback f f
  let v := (Integers F).val.toRingHom
  let p := (K F n).subtype.comp
    ((metaplecticProjection F n ψ hψ).comp (metaplecticK F n ψ hψ).subtype)
  let k₁ := f.pullbackFst f
  let k₂ := f.pullbackSnd f
  let H := equalActionMatrixMonoid p (tauL F n ψ hψ) (v.comp k₁) (v.comp k₂)
  have diag (k : P →+* Integers F) (i : Fin n) (t : P) :
      p (integralCanonicalLongRoot F n ψ hψ i (k t)) =
        (v.comp k).mapMatrix (fromBlocks 1 (single i i t) 0 1) := by
    change (metaplecticProjection F n ψ hψ (canonicalLongRoot F n ψ hψ i
      (Multiplicative.ofAdd (k t : F)))).val = (fromBlocks 1 (single i i t) 0 1).map (v.comp k)
    rw [canonicalLongRoot_matrix]
    simp only [fromBlocks_map, Matrix.map_one _ (map_zero (v.comp k)) (map_one (v.comp k)),
      Matrix.map_zero _ (map_zero (v.comp k)), Matrix.map_single]
    rfl
  have short (k : P →+* Integers F) (i j : Fin n) (hij : i ≠ j) (t : P) :
      p (integralCanonicalShortRoot F n ψ hψ i j hij (k t)) =
        (v.comp k).mapMatrix (fromBlocks 1 (single i j t + single j i t) 0 1) := by
    change (metaplecticProjection F n ψ hψ (canonicalShortRoot F n ψ hψ i j hij
      (Multiplicative.ofAdd (k t : F)))).val =
      (fromBlocks 1 (single i j t + single j i t) 0 1).map (v.comp k)
    rw [canonicalShortRoot_matrix]
    simp only [fromBlocks_map, Matrix.map_one _ (map_zero (v.comp k)) (map_one (v.comp k)),
      Matrix.map_zero _ (map_zero (v.comp k)), Matrix.map_add _ (map_add (v.comp k)), Matrix.map_single]
    rfl
  have weyl (k : P →+* Integers F) :
      p (integralCanonicalWeyl F n ψ hψ) = (v.comp k).mapMatrix (fromBlocks 0 1 (-1) 0) := by
    change (derivedIntertwinerProjection F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ)).val =
      (fromBlocks 0 1 (-1) 0).map (v.comp k)
    rw [derivedIntertwinerWeyl_projection, symplecticWeyl_matrix]
    simp only [fromBlocks_map, Matrix.map_one _ (map_zero (v.comp k)) (map_one (v.comp k)),
      Matrix.map_zero _ (map_zero (v.comp k)), Matrix.map_neg _ (map_neg (v.comp k))]
  have pair := symplectic_pullback_pair f g h he
  let z := pair.choose
  have hz₁ := pair.choose_spec.1
  have hz₂ := pair.choose_spec.2
  have hz : z.val ∈ H := by
    apply local_ring_symplectic_root_matrices H _ _ _ z
    · intro i t
      exact ⟨integralCanonicalLongRoot F n ψ hψ i (k₁ t), integralCanonicalLongRoot F n ψ hψ i (k₂ t),
        diag k₁ i t, diag k₂ i t,
        tauL_longRoot_congr F n ψ hψ i (k₁ t) (k₂ t) t.property⟩
    · intro i j hij t
      exact ⟨integralCanonicalShortRoot F n ψ hψ i j hij (k₁ t),
        integralCanonicalShortRoot F n ψ hψ i j hij (k₂ t), short k₁ i j hij t, short k₂ i j hij t,
        tauL_shortRoot_congr F n ψ hψ i j hij (k₁ t) (k₂ t)
          (modTwo_eq_of_modFour_eq F _ _ t.property)⟩
    · exact ⟨integralCanonicalWeyl F n ψ hψ, integralCanonicalWeyl F n ψ hψ, weyl k₁, weyl k₂, rfl⟩
  change ∃ x y : metaplecticK F n ψ hψ, p x = (v.comp k₁).mapMatrix z.val ∧
    p y = (v.comp k₂).mapMatrix z.val ∧ tauLOperator F n ψ hψ x = tauLOperator F n ψ hψ y at hz
  let x := hz.choose
  let y := hz.choose_spec.choose
  have hx := hz.choose_spec.choose_spec.1
  have hy := hz.choose_spec.choose_spec.2.1
  have hxy := hz.choose_spec.choose_spec.2.2
  have lift_eq (k : P →+* Integers F) (x : metaplecticK F n ψ hψ)
      (a : K (Integers F) n) (hk : symplecticMap n k z = a)
      (hx : p x = (v.comp k).mapMatrix z.val) : metaplecticIntegralProjection F n ψ hψ x = a := by
    have hm : metaplecticProjection F n ψ hψ x.val = symplecticMap n v (symplecticMap n k z) :=
      Subtype.ext hx
    exact (integralSymplecticMap_continuous_injective F n).2
      ((metaplecticIntegralProjection_spec F n ψ hψ x).trans (hm.trans (congrArg (symplecticMap n v) hk)))
  exact ⟨x, y, lift_eq k₁ x g hz₁ hx, lift_eq k₂ y h hz₂ hy, hxy⟩

/-- The two central signs act differently on the original lattice space. -/
theorem tauL_epsilon_ne_one (hn : 0 < n) :
    tauLOperator F n ψ hψ (metaplecticKEpsilon F n ψ hψ hn) ≠ 1 := by
  classical
  intro he
  let δ := latticeDelta F n 0
  have h : δ = -δ := by
    have hε := tauL_genuine F n ψ hψ hn δ
    change tauLOperator F n ψ hψ _ δ = -δ at hε
    rwa [he] at hε
  let e := latticeEquivFinite F n
  have hfun : e δ = -e δ := (congrArg e h).trans (e.map_neg δ)
  have hzero := congrFun hfun (0 : Fin n → R (Integers F))
  change e δ 0 = -(e δ 0) at hzero
  have hδ : e δ 0 = 1 := by simp [e, δ, latticeDelta]
  rw [hδ] at hzero
  norm_num at hzero

/-- The actual integral projection has the same two signs over the identity. -/
theorem metaplecticIntegralProjection_ker_cases (hn : 0 < n) (g : metaplecticK F n ψ hψ)
    (hg : metaplecticIntegralProjection F n ψ hψ g = 1) :
    g = 1 ∨ g = metaplecticKEpsilon F n ψ hψ hn := by
  have he : derivedIntertwinerProjection F n ψ hψ g.val = 1 :=
    (metaplecticIntegralProjection_spec F n ψ hψ g).symm.trans
      ((congrArg (symplecticMap n (Integers F).val.toRingHom) hg).trans (map_one _))
  exact (derivedIntertwinerKernel_eq_one_or_neg_one F n ψ hψ g.val he).imp
    (fun h ↦ Subtype.ext (Subtype.ext h)) (fun h ↦ Subtype.ext (Subtype.ext h))

/-- Proposition 2.2 on the entire level-four subgroup. -/
theorem levelFour_unique_trivial_lift (hn : 0 < n) (g : Klevel (O := Integers F) n 4) :
    ∃! x : metaplecticK F n ψ hψ, metaplecticIntegralProjection F n ψ hψ x = g.val ∧
      tauLOperator F n ψ hψ x = 1 := by
  classical
  let p := metaplecticIntegralProjection F n ψ hψ
  let ρ := tauL F n ψ hψ
  have hk (z : metaplecticK F n ψ hψ) (hp : p z = 1) (hρ : ρ z = 1) : z = 1 := by
    rcases metaplecticIntegralProjection_ker_cases F n ψ hψ hn z hp with h | h
    · exact h
    · exact False.elim ((tauL_epsilon_ne_one F n ψ hψ hn) (h ▸ hρ))
  have criterion {G B E : Type _} [Group G] [Group B] [Monoid E] (p : G →* B) (ρ : G →* E)
      (hk : ∀ z, p z = 1 → ρ z = 1 → z = 1) (b : B)
      (h : ∃ x y : G, p x = b ∧ p y = 1 ∧ ρ x = ρ y) :
      ∃! z : G, p z = b ∧ ρ z = 1 := by
    obtain ⟨x, y, hx, hy, he⟩ := h
    have hp : p (x * y⁻¹) = b := by simp [hx, hy]
    have hr : ρ (x * y⁻¹) = 1 := by rw [map_mul, he, ← map_mul, mul_inv_cancel, map_one]
    refine ⟨x * y⁻¹, ⟨hp, hr⟩, ?_⟩
    rintro z ⟨hz, hρ⟩
    apply mul_inv_eq_one.mp
    apply hk
    · rw [map_mul, map_inv, hp, hz, mul_inv_cancel]
    · rw [map_mul, hρ.trans hr.symm, ← map_mul, mul_inv_cancel, map_one]
  apply criterion p ρ hk g.val
  exact congruent_integral_lifts F n ψ hψ g.val 1 (g.property.trans (map_one _).symm)


/-- The subgroup of level-four lifts which act trivially on the lattice space. -/
def levelFourSharp : Subgroup (metaplecticK F n ψ hψ) :=
  (tauL F n ψ hψ).ker ⊓ (Klevel (O := Integers F) n 4).comap
    (metaplecticIntegralProjection F n ψ hψ)

/-- Membership agrees with the original lifted congruence subgroup and lattice kernel. -/
theorem mem_levelFourSharp_iff (x : metaplecticK F n ψ hψ) :
    x ∈ levelFourSharp F n ψ hψ ↔
      tauLOperator F n ψ hψ x = 1 ∧ x.val ∈ metaplecticKlevel F n ψ hψ 4 := by
  let f := symplecticMap n (Integers F).val.toRingHom
  let H : Subgroup (K (Integers F) n) := Klevel n 4
  let p := metaplecticIntegralProjection F n ψ hψ
  change (tauLOperator F n ψ hψ x = 1 ∧ p x ∈ H) ↔
    (tauLOperator F n ψ hψ x = 1 ∧ metaplecticProjection F n ψ hψ x.val ∈ H.map f)
  have h := congrArg (fun g : K F n ↦ g ∈ H.map f) (metaplecticIntegralProjection_spec F n ψ hψ x)
  exact and_congr Iff.rfl ((Subgroup.mem_map_iff_mem (K := H) (x := p x)
    (integralSymplecticMap_continuous_injective F n).2).symm.trans h.to_iff)

instance levelFourSharp_normal : (levelFourSharp F n ψ hψ).Normal := by
  unfold levelFourSharp Klevel congruence
  infer_instance

/-- The original projection restricted to the trivial-acting lifts. -/
def levelFourSharpProjection :
    levelFourSharp F n ψ hψ →* Klevel (O := Integers F) n 4 :=
  ((metaplecticIntegralProjection F n ψ hψ).comp (levelFourSharp F n ψ hψ).subtype).codRestrict
    _ (fun x ↦ x.property.2)

/-- The restricted projection is a bijection onto the entire level-four group. -/
theorem levelFourSharpProjection_bijective (hn : 0 < n) :
    Function.Bijective (levelFourSharpProjection F n ψ hψ) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact (levelFour_unique_trivial_lift F n ψ hψ hn (levelFourSharpProjection F n ψ hψ x)).unique
      ⟨rfl, x.property.1⟩ ⟨congrArg Subtype.val h.symm, y.property.1⟩
  · intro g
    have h := (levelFour_unique_trivial_lift F n ψ hψ hn g).exists
    let x := h.choose
    have hx := h.choose_spec
    refine ⟨⟨x, hx.2, ?_⟩, Subtype.ext hx.1⟩
    change metaplecticIntegralProjection F n ψ hψ x ∈ Klevel n 4
    rw [show metaplecticIntegralProjection F n ψ hψ x = g.val from hx.1]
    exact g.property

/-- The normal splitting, oriented as the projection onto the integral congruence subgroup. -/
def levelFourSharpEquiv (hn : 0 < n) : levelFourSharp F n ψ hψ ≃* Klevel (O := Integers F) n 4 :=
  MulEquiv.ofBijective _ (levelFourSharpProjection_bijective F n ψ hψ hn)

/-- The splitting homomorphism into the actual integral cover. -/
def levelFourSection (hn : 0 < n) : Klevel (O := Integers F) n 4 →* metaplecticK F n ψ hψ :=
  (levelFourSharp F n ψ hψ).subtype.comp (levelFourSharpEquiv F n ψ hψ hn).symm.toMonoidHom

/-- The section lifts each matrix and acts as the identity on the lattice. -/
theorem levelFourSection_spec (hn : 0 < n) (g : Klevel (O := Integers F) n 4) :
    metaplecticIntegralProjection F n ψ hψ (levelFourSection F n ψ hψ hn g) = g.val ∧
      tauLOperator F n ψ hψ (levelFourSection F n ψ hψ hn g) = 1 := by
  let e := levelFourSharpEquiv F n ψ hψ hn
  exact ⟨congrArg Subtype.val (e.apply_symm_apply g), (e.symm g).property.1⟩

/-- Continuity of the integral projection for the original cover and matrix topologies. -/
theorem metaplecticIntegralProjection_continuous (hn : 0 < n) :
    letI := derivedIntertwinerTopology F n ψ hψ
    Continuous (metaplecticIntegralProjection F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  have hp := (metaplecticProjection_isProperMap F n ψ hψ hn).continuous
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_induced_rng.mpr
  have h : Continuous (fun x : metaplecticK F n ψ hψ ↦
      (metaplecticProjection F n ψ hψ x.val).val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp (hp.comp continuous_subtype_val)))
  convert h using 1
  exact funext fun x ↦ congrArg (fun k : K F n ↦ k.val i j)
    (metaplecticIntegralProjection_spec F n ψ hψ x)

/-- The normal splitting is a topological group isomorphism. -/
theorem levelFourSharpEquiv_continuous (hn : 0 < n) :
    letI := derivedIntertwinerTopology F n ψ hψ
    Continuous (levelFourSharpEquiv F n ψ hψ hn) ∧
      Continuous (levelFourSharpEquiv F n ψ hψ hn).symm := by
  letI := derivedIntertwinerTopology F n ψ hψ
  let p := metaplecticIntegralProjection F n ψ hψ
  let ρ := tauL F n ψ hψ
  let H := ρ.ker
  let e := levelFourSharpEquiv F n ψ hψ hn
  letI : CompactSpace (metaplecticK F n ψ hψ) :=
    isCompact_iff_compactSpace.mp (metaplecticK_compact_open F n ψ hψ hn).1
  have hp : Continuous p := metaplecticIntegralProjection_continuous F n ψ hψ hn
  have hfix (v : LocalLatticeSpace F n) : IsClosed {g : metaplecticK F n ψ hψ | ρ g v = v} := by
    have ho := ((continuous_representationTopology_iff (metaplecticProjection F n ψ hψ)
      (omegaPsi F n ψ hψ) id).mp continuous_id).2 v.val
    have hc := (ho.comp_continuous (continuous_subtype_val
      (p := fun x ↦ x ∈ metaplecticK F n ψ hψ))).isClosed_fiber v.val
    convert hc using 1
    ext g
    exact Subtype.ext_iff
  have hclosed : IsClosed (H : Set (metaplecticK F n ψ hψ)) := by
    have he : (H : Set (metaplecticK F n ψ hψ)) = ⋂ v, {g | ρ g v = v} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      change ρ g = 1 ↔ ∀ v, ρ g v = v
      exact ⟨fun h v ↦ by rw [h]; rfl, fun h ↦ LinearMap.ext h⟩
    rw [he]
    exact isClosed_iInter hfix
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
  let q := p.comp H.subtype
  have restrict_injective {G B : Type _} [Group G] [Group B] (p : G →* B) (H : Subgroup G)
      (hk : ∀ z ∈ H, p z = 1 → z = 1) : Function.Injective (p.comp H.subtype) := by
    apply (p.comp H.subtype).ker_eq_bot_iff.mp
    refine le_antisymm ?_ bot_le
    intro z hz
    exact Subgroup.mem_bot.mpr (Subtype.ext (hk z.val z.property hz))
  have hi : Function.Injective q := restrict_injective p H (fun z hρ hz ↦
    (metaplecticIntegralProjection_ker_cases F n ψ hψ hn z hz).elim id (fun h ↦
      False.elim ((tauL_epsilon_ne_one F n ψ hψ hn) ((congrArg ρ h).symm.trans hρ))))
  have hq : Continuous q := hp.comp continuous_subtype_val
  have emb := (hq.isClosedEmbedding hi).isEmbedding
  let s (g : Klevel (O := Integers F) n 4) : H := ⟨(e.symm g).val, (e.symm g).property.1⟩
  have hs : Continuous s := by
    apply emb.continuous_iff.mpr
    have he : q ∘ s = Subtype.val := funext fun g ↦ congrArg Subtype.val (e.apply_symm_apply g)
    rw [he]
    exact continuous_subtype_val
  constructor
  · exact continuous_induced_rng.mpr (hp.comp continuous_subtype_val)
  · have hv : Continuous (fun g : Klevel (O := Integers F) n 4 ↦ (s g).val) :=
      (continuous_subtype_val (p := fun x : metaplecticK F n ψ hψ ↦ x ∈ H)).comp hs
    exact (continuous_induced_rng (f := (Subtype.val : levelFourSharp F n ψ hψ →
      metaplecticK F n ψ hψ)) (g := fun g ↦ e.symm g)).mpr hv

/-- The group `E_{F,n} = K̃ / K♯(4)` of equation (2.6). -/
abbrev levelFourExtension := metaplecticK F n ψ hψ ⧸ levelFourSharp F n ψ hψ

/-- Reduction of the projection modulo four induces the right arrow in (2.6). -/
def levelFourReduction : levelFourExtension F n ψ hψ →* K (A (Integers F)) n :=
  QuotientGroup.lift (levelFourSharp F n ψ hψ)
    ((symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 4))).comp
      (metaplecticIntegralProjection F n ψ hψ)) (fun _ hx ↦ hx.2)

/-- The right arrow in (2.6) is surjective onto the full symplectic group over the finite ring. -/
theorem levelFourReduction_surjective : Function.Surjective (levelFourReduction F n ψ hψ) := by
  let f := Ideal.Quotient.mk (rationalIdeal (Integers F) 4)
  intro g
  have h := (local_symplecticMap_surjective n f Ideal.Quotient.mk_surjective).comp
    (metaplecticIntegralProjection_surjective F n ψ hψ) g
  exact ⟨QuotientGroup.mk' (levelFourSharp F n ψ hψ) h.choose, h.choose_spec⟩

/-- The two complex square roots of unity as unitary scalars. -/
def levelFourSignScalar : rootsOfUnity 2 ℂ →* unitary ℂ where
  toFun z := ⟨(z.val : ℂ), by
    rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 z.val).mp z.property) with h | h
    · rw [h]; exact (unitary ℂ).one_mem
    · rw [h]; exact (-1 : unitary ℂ).property⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The sign −1 in the source of (2.6). -/
def levelFourMinusSign : rootsOfUnity 2 ℂ := ⟨-1, by rw [mem_rootsOfUnity]; simp⟩

/-- The scalar sign lies in the original derived group. -/
theorem levelFourSign_mem_derived (hn : 0 < n) (z : rootsOfUnity 2 ℂ) :
    localIntertwinerScalar F n ψ hψ (levelFourSignScalar z) ∈ localIntertwinerDerived F n ψ hψ := by
  apply (localIntertwinerScalar_mem_derived_iff F n ψ hψ hn _).mpr
  exact (sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 z.val).mp z.property)).imp
    Subtype.ext Subtype.ext

/-- The scalar embedding of μ₂ in the actual integral cover. -/
def integralSignLift (hn : 0 < n) : rootsOfUnity 2 ℂ →* metaplecticK F n ψ hψ where
  toFun z := ⟨⟨localIntertwinerScalar F n ψ hψ (levelFourSignScalar z),
    levelFourSign_mem_derived F n ψ hψ hn z⟩, ⟨1, by
      rw [map_one]
      exact (localIntertwinerScalar_projection F n ψ hψ (levelFourSignScalar z)).symm⟩⟩
  map_one' := Subtype.ext (Subtype.ext (map_one ((localIntertwinerScalar F n ψ hψ).comp
    levelFourSignScalar)))
  map_mul' a b := Subtype.ext (Subtype.ext (map_mul ((localIntertwinerScalar F n ψ hψ).comp
    levelFourSignScalar) a b))

/-- The negative complex sign lifts to the original distinguished kernel element. -/
theorem integralSignLift_minus (hn : 0 < n) :
    integralSignLift F n ψ hψ hn levelFourMinusSign = metaplecticKEpsilon F n ψ hψ hn := by
  rfl

/-- Every sign projects to the identity integral matrix. -/
theorem integralSignLift_projection (hn : 0 < n) (z : rootsOfUnity 2 ℂ) :
    metaplecticIntegralProjection F n ψ hψ (integralSignLift F n ψ hψ hn z) = 1 := by
  apply (integralSymplecticMap_continuous_injective F n).2
  exact (metaplecticIntegralProjection_spec F n ψ hψ _).trans
    ((localIntertwinerScalar_projection F n ψ hψ (levelFourSignScalar z)).trans (map_one _).symm)

/-- The left arrow in the finite exact sequence (2.6). -/
def levelFourCentralSign (hn : 0 < n) : rootsOfUnity 2 ℂ →* levelFourExtension F n ψ hψ :=
  (QuotientGroup.mk' (levelFourSharp F n ψ hψ)).comp (integralSignLift F n ψ hψ hn)

/-- Equation (2.6), with the actual quotient group and the two complex signs. -/
theorem equation_2_6 (hn : 0 < n) :
    Function.Injective (levelFourCentralSign F n ψ hψ hn) ∧
    Function.MulExact (levelFourCentralSign F n ψ hψ hn) (levelFourReduction F n ψ hψ) ∧
    Function.Surjective (levelFourReduction F n ψ hψ) := by
  classical
  have criterion {G B C : Type _} {Z : Type _} [Group G] [Group B] [Group C] [Group Z]
      (N : Subgroup G) [N.Normal] (p : G →* B) (r : B →* C) (j : Z →* G)
      (D : G ⧸ N →* C) (hD : ∀ x, D (QuotientGroup.mk' N x) = r (p x))
      (hj : ∀ z, p (j z) = 1) (hN : ∀ z, j z ∈ N → z = 1)
      (hk : ∀ x, p x = 1 → ∃ z, j z = x)
      (hs : ∀ x, r (p x) = 1 → ∃ y ∈ N, p y = p x) :
      let L := (QuotientGroup.mk' N).comp j
      Function.Injective L ∧ Function.MulExact L D := by
    let q := QuotientGroup.mk' N
    let L := q.comp j
    change Function.Injective L ∧ Function.MulExact L D
    constructor
    · apply L.ker_eq_bot_iff.mp
      apply le_antisymm _ bot_le
      intro z hz
      exact Subgroup.mem_bot.mpr (hN z ((QuotientGroup.eq_one_iff (N := N) (j z)).mp hz))
    · apply MonoidHom.mulExact_of_comp_of_mem_range
      · exact MonoidHom.ext fun z ↦ (hD (j z)).trans ((congrArg r (hj z)).trans (map_one r))
      · intro z hz
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
        obtain ⟨y, hy, he⟩ := hs x ((hD x).symm.trans hz)
        have hq : q y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
        have hp : p (x * y⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
        obtain ⟨z, hz⟩ := hk (x * y⁻¹) hp
        have hquot : q (x * y⁻¹) = q x := by rw [map_mul, map_inv, hq, inv_one, mul_one]
        exact ⟨z, (congrArg q hz).trans hquot⟩
  let N := levelFourSharp F n ψ hψ
  let p := metaplecticIntegralProjection F n ψ hψ
  let j := integralSignLift F n ψ hψ hn
  let r := symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 4))
  let D := levelFourReduction F n ψ hψ
  have hN (z : rootsOfUnity 2 ℂ) (hz : j z ∈ N) : z = 1 := by
    rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 z.val).mp z.property) with h | h
    · exact Subtype.ext (Units.ext h)
    · have hc : z = levelFourMinusSign := Subtype.ext (Units.ext h)
      have he := (congrArg j hc).trans (integralSignLift_minus F n ψ hψ hn)
      have hr : tauLOperator F n ψ hψ (j z) = 1 := hz.1
      exact False.elim ((tauL_epsilon_ne_one F n ψ hψ hn)
        ((congrArg (tauLOperator F n ψ hψ) he).symm.trans hr))
  have hk (x : metaplecticK F n ψ hψ) (hx : p x = 1) : ∃ z, j z = x := by
    exact (metaplecticIntegralProjection_ker_cases F n ψ hψ hn x hx).elim
      (fun h ↦ ⟨1, (map_one j).trans h.symm⟩)
      (fun h ↦ ⟨levelFourMinusSign, (integralSignLift_minus F n ψ hψ hn).trans h.symm⟩)
  have hs (x : metaplecticK F n ψ hψ) (hx : r (p x) = 1) : ∃ y ∈ N, p y = p x := by
    let g : Klevel (O := Integers F) n 4 := ⟨p x, hx⟩
    let y := (levelFourSharpEquiv F n ψ hψ hn).symm g
    exact ⟨y.val, y.property, (levelFourSection_spec F n ψ hψ hn g).1⟩
  have h := criterion N p r j D (fun _ ↦ rfl) (integralSignLift_projection F n ψ hψ hn) hN hk hs
  exact ⟨h.1, h.2, levelFourReduction_surjective F n ψ hψ⟩

/-- Its kernel is central in the finite covering group. -/
theorem levelFourCentralSign_central (hn : 0 < n) (z : rootsOfUnity 2 ℂ)
    (g : levelFourExtension F n ψ hψ) : Commute (levelFourCentralSign F n ψ hψ hn z) g := by
  let q := QuotientGroup.mk' (levelFourSharp F n ψ hψ)
  have hrep := QuotientGroup.mk'_surjective (levelFourSharp F n ψ hψ) g
  let x := hrep.choose
  have hx : q x = g := hrep.choose_spec
  have he : Commute (integralSignLift F n ψ hψ hn z) x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (localIntertwinerScalar_central F n ψ hψ (levelFourSignScalar z) x.val.val).eq
  exact hx ▸ he.map q

/-- The group in the middle of (2.6) is finite. -/
theorem levelFourExtension_finite (hn : 0 < n) : Finite (levelFourExtension F n ψ hψ) := by
  classical
  letI : Fintype (rootsOfUnity 2 ℂ) := Fintype.ofFinite _
  letI : Fintype (K (A (Integers F)) n) := Fintype.ofFinite _
  letI := Group.fintypeOfKerEqRange (levelFourCentralSign F n ψ hψ hn)
    (levelFourReduction F n ψ hψ) (equation_2_6 F n ψ hψ hn).2.1.monoidHom_ker_eq
  infer_instance

/-- Descent of the original lattice representation to `E_{F,n}`. -/
def levelFourTau : Representation ℂ (levelFourExtension F n ψ hψ) (LocalLatticeSpace F n) :=
  QuotientGroup.lift (levelFourSharp F n ψ hψ) (tauL F n ψ hψ) (fun _ hx ↦ hx.1)

/-- Pulling the descended action back along the quotient recovers the original lattice action. -/
theorem levelFourTau_mk (g : metaplecticK F n ψ hψ) :
    levelFourTau F n ψ hψ (QuotientGroup.mk' (levelFourSharp F n ψ hψ) g) =
      tauLOperator F n ψ hψ g := by
  rfl

/-- The descended representation is genuine for the central embedding of (2.6). -/
theorem levelFourTau_genuine (hn : 0 < n) :
    Genuine (V := LocalLatticeSpace F n) (levelFourTau F n ψ hψ)
      (levelFourCentralSign F n ψ hψ hn levelFourMinusSign) := by
  intro v
  change tauLOperator F n ψ hψ (integralSignLift F n ψ hψ hn levelFourMinusSign) v = -v
  rw [integralSignLift_minus]
  exact tauL_genuine F n ψ hψ hn v

/-- The descended action is irreducible on the same lattice space. -/
theorem levelFourTau_isIrreducible :
    Representation.IsIrreducible (k := ℂ) (G := levelFourExtension F n ψ hψ)
      (V := LocalLatticeSpace F n) (levelFourTau F n ψ hψ) := by
  have of_comp {G H V : Type _} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
      (p : G →* H) (hp : Function.Surjective p) (ρ : Representation ℂ H V)
      (h : Representation.IsIrreducible (ρ.comp p)) : Representation.IsIrreducible ρ := by
    let e : Subrepresentation ρ ≃o Subrepresentation (ρ.comp p) :=
      { toFun := fun W ↦ ⟨W.toSubmodule, fun g _ hv ↦ W.apply_mem_toSubmodule (p g) hv⟩
        invFun := fun W ↦ ⟨W.toSubmodule, fun h _ hv ↦ by
          obtain ⟨g, rfl⟩ := hp h
          exact W.apply_mem_toSubmodule g hv⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.isSimpleOrder_iff.mpr h
  let q := QuotientGroup.mk' (levelFourSharp F n ψ hψ)
  have h : (levelFourTau F n ψ hψ).comp q = tauL F n ψ hψ := rfl
  refine of_comp (G := metaplecticK F n ψ hψ) (H := levelFourExtension F n ψ hψ)
    (V := LocalLatticeSpace F n) q (QuotientGroup.mk'_surjective _) (levelFourTau F n ψ hψ) ?_
  exact (congrArg (fun a : Representation ℂ (metaplecticK F n ψ hψ) (LocalLatticeSpace F n) ↦
    Representation.IsIrreducible (k := ℂ) (G := metaplecticK F n ψ hψ)
      (V := LocalLatticeSpace F n) a) h).mpr (tauL_isIrreducible F n ψ hψ)

end
end Char2Theta.Dyadic

/-! ## 深同余固定向量与有限扩张不分裂（命题 2.3、2.4）

长根相位与导子条件控制支撑，Fourier 共轭控制周期。随后用剩余域 Frobenius
构造积分根参数，在实际有限商中实现中心负符号的交换子。
-/

namespace Char2Theta.Dyadic
noncomputable section
open scoped Classical commutatorElement
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- All integral long roots with parameter in `4𝒪` belong to the original splitting subgroup. -/
theorem integralLongRoot_mem_levelFourSharp (i : Fin n) (u : Integers F) :
    integralCanonicalLongRoot F n ψ hψ i (4 * u) ∈ levelFourSharp F n ψ hψ := by
  refine ⟨tauL_longRoot_parameter_ideal F n ψ hψ i u, ?_⟩
  let g := integralCanonicalLongRoot F n ψ hψ i (4 * u)
  let p := metaplecticIntegralProjection F n ψ hψ g
  have he : p.val = Matrix.fromBlocks 1 (Matrix.single i i (4 * u)) 0 1 := by
    have h := congrArg (fun a : K F n ↦ a.val) (metaplecticIntegralProjection_spec F n ψ hψ g)
    change p.val.map (Integers F).val.toRingHom =
      (metaplecticProjection F n ψ hψ
        (canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd ((4 * u : Integers F) : F)))).val at h
    rw [canonicalLongRoot_matrix] at h
    apply Matrix.ext
    intro a b
    apply Subtype.val_injective
    have h' := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F ↦ M a b) h
    rcases a with a | a <;> rcases b with b | b <;>
      simpa [symplecticMap, Matrix.fromBlocks, Matrix.single, Matrix.one_apply,
        apply_ite] using h'
  change symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 4)) p = 1
  apply Subtype.ext
  change p.val.map _ = 1
  rw [he]
  have hu : Ideal.Quotient.mk (rationalIdeal (Integers F) 4) (4 * u) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr ⟨u, rfl⟩
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.fromBlocks, Matrix.single, Matrix.one_apply, apply_ite, hu]

/-- Long-root fixed vectors have integral support, by the full conductor condition. -/
theorem longRoot_fixed_integral_support (f : SchwartzBruhat (Fin n → F))
    (hf : ∀ (i : Fin n) (u : Integers F), omegaPsi F n ψ hψ
      (integralCanonicalLongRoot F n ψ hψ i (4 * u)).val f = f) :
    ∀ z, (∃ i, z i ∉ Integers F) → f.val z = 0 := by
  intro z hz
  by_contra hnonzero
  obtain ⟨i, hi⟩ := hz
  have hc : ∀ a : (Integers F).toSubring, ψ ((4 * z i ^ 2) * a.val) = 1 := by
    intro a
    let u : Integers F := ⟨a.val, a.property⟩
    have he := congrArg (fun v : SchwartzBruhat (Fin n → F) ↦ v.val z) (hf i u)
    change (omegaPsi F n ψ hψ (canonicalLongRoot F n ψ hψ i
      (Multiplicative.ofAdd ((4 * u : Integers F) : F))) f).val z = f.val z at he
    rw [omegaPsi_canonicalLongRoot] at he
    have he' : (ψ ((4 * z i ^ 2) * a.val) : ℂ) * f.val z = 1 * f.val z := by
      have ht : ((4 * u : Integers F) : F) * z i ^ 2 = (4 * z i ^ 2) * a.val := by
        change (4 * a.val) * z i ^ 2 = _
        ring
      simpa only [ht, one_mul] using he
    exact Units.val_injective (mul_right_cancel₀ hnonzero he')
  obtain ⟨a, ha⟩ := (conductor_mem_iff (Integers F).toSubring ψ hψ (4 * z i ^ 2)).mp hc
  have hs : z i ^ 2 = a.val := mul_left_cancel₀ (by norm_num : (4 : F) ≠ 0) ha
  have ha' : IsIntegral ℤ_[2] (z i ^ 2) := hs ▸ a.property
  exact hi (ha'.of_pow (by norm_num : 0 < (2 : ℕ)))

/-- Integral support of a function and its Fourier transform implies the lattice periods. -/
theorem lattice_mem_of_integral_fourier_support (f : SchwartzBruhat (Fin n → F))
    (hf : ∀ z, (∃ i, z i ∉ Integers F) → f.val z = 0)
    (hF : ∀ z, (∃ i, z i ∉ Integers F) →
      (localFourierEquiv F n ψ hψ f).val z = 0) : f ∈ LocalLatticeSpace F n := by
  refine ⟨hf, ?_⟩
  intro z u
  let a : Fin n → F := fun i ↦ 2 * (u i : F)
  let v := localFourierEquiv F n ψ hψ f
  have hm : schwartzModulate F n ψ hψ (-a) v = v := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro y
    change localFourierKernel F n ψ hψ (-a) y * v.val y = v.val y
    by_cases hy : ∀ i, y i ∈ Integers F
    · have he : localFourierKernel F n ψ hψ (-a) y = 1 := by
        rw [localFourierKernel_symm]
        convert localFourierKernel_integral_two F n ψ hψ
          (fun i ↦ ⟨y i, hy i⟩) (-u) using 1
        congr 1
        funext i
        simp [a]
      rw [he, one_mul]
    · have hz : v.val y = 0 := hF y (not_forall.mp hy)
      rw [hz, mul_zero]
  have ht : schwartzTranslate F n a f = f := by
    apply (localFourierEquiv F n ψ hψ).injective
    change localFourierOperator F n ψ hψ (latticeFourierHaar F n)
      (schwartzTranslate F n a f) = v
    rw [localFourierOperator_translate]
    exact hm
  exact congrArg (fun g : SchwartzBruhat (Fin n → F) ↦ g.val z) ht

/-- Proposition 2.3, expressed using the original subgroup and original ambient Weil action. -/
theorem levelFourSharp_fixed_iff (f : SchwartzBruhat (Fin n → F)) :
    (∀ g : levelFourSharp F n ψ hψ, omegaPsi F n ψ hψ g.val.val f = f) ↔
      f ∈ LocalLatticeSpace F n := by
  constructor
  · intro hf
    let H := levelFourSharp F n ψ hψ
    let ρ := (omegaPsi F n ψ hψ).comp (metaplecticK F n ψ hψ).subtype
    have stable (k : metaplecticK F n ψ hψ) (g : H) :
        ρ g.val (ρ k f) = ρ k f := by
      have hg : k⁻¹ * g.val * k ∈ H := (inferInstance : H.Normal).conj_mem' g.val g.property k
      have he := hf ⟨k⁻¹ * g.val * k, hg⟩
      change ρ (k⁻¹ * g.val * k) f = f at he
      calc
        ρ g.val (ρ k f) = ρ k (ρ (k⁻¹ * g.val * k) f) := by
          simp only [← Module.End.mul_apply, ← map_mul]
          congr 2
          group
        _ = ρ k f := congrArg (ρ k) he
    have hs := longRoot_fixed_integral_support F n ψ hψ f
      (fun i u ↦ hf ⟨_, integralLongRoot_mem_levelFourSharp F n ψ hψ i u⟩)
    apply lattice_mem_of_integral_fourier_support F n ψ hψ f hs
    let w := integralCanonicalWeyl F n ψ hψ
    have hw := longRoot_fixed_integral_support F n ψ hψ (ρ w f)
      (fun i u ↦ stable w ⟨_, integralLongRoot_mem_levelFourSharp F n ψ hψ i u⟩)
    intro z hz
    have he := hw z hz
    change (omegaPsi F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ) f).val z = 0 at he
    rw [omegaPsi_canonicalWeyl] at he
    have hn : localWeilIndex F n ψ hψ (standardQuadraticDatum F n) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_localWeilIndex]; exact one_ne_zero)
    exact (mul_eq_zero.mp he).resolve_left hn
  · intro hf g
    have he := DFunLike.congr_fun g.property.1 (⟨f, hf⟩ : LocalLatticeSpace F n)
    exact congrArg Subtype.val he

/-- Over a finite field of characteristic two, a nontrivial character has a Frobenius adjoint. -/
theorem residue_character_frobenius_adjoint {k : Type*} [Field k] [Fintype k] [CharP k 2]
    (χ : AddChar k ℂ) (hχ : χ ≠ 1) : ∃ t : k, ∀ y : k, χ (t * y ^ 2) = χ y := by
  let φ : k → AddChar k ℂ := fun t ↦ (χ.mulShift t).compAddMonoidHom
    (frobenius k 2).toAddMonoidHom
  have hi : Function.Injective φ := by
    intro a b he
    apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hχ)
    apply AddChar.ext
    intro x
    obtain ⟨y, rfl⟩ := surjective_frobenius k 2 x
    exact congrArg (fun f : AddChar k ℂ ↦ f y) he
  have hs : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hi, le_antisymm (Fintype.card_le_of_injective φ hi) (AddChar.card_addChar_le k ℂ)⟩).2
  obtain ⟨t, ht⟩ := hs χ
  exact ⟨t, fun y ↦ congrArg (fun f : AddChar k ℂ ↦ f y) ht⟩

include hψ in
/-- Integral parameters giving the anticommuting root operators of Proposition 2.4. -/
theorem exists_anticommuting_root_parameters :
    ∃ a b c : Integers F, (∃ w : Integers F, a * b = 4 * w) ∧
      (∀ y : Integers F, ψ ((b : F) * (y : F) ^ 2) = ψ (2 * (c : F) * (y : F))) ∧
      ψ ((a : F) * (c : F) ^ 2) = -1 ∧
      ∀ y : Integers F, ψ (2 * (a : F) * (c : F) * (y : F)) = 1 := by
  classical
  obtain ⟨π⟩ := uniformizerNonempty F
  let O := Integers F
  let r := IsLocalRing.residue O
  have hπ : (π.val : F) ≠ 0 := Subtype.coe_ne_coe.mpr π.property.ne_zero
  have h2 : (2 : O) ∈ IsLocalRing.maximalIdeal O := mem_nonunits_iff.mpr
    (two_not_isUnit F)
  rw [π.property.maximalIdeal_eq, Ideal.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  have hcF : (π.val : F) * (c : F) = 2 := by
    exact (congrArg (fun x : O ↦ (x : F)) hc).symm
  obtain ⟨χ, hχ, hχr⟩ := exists_residue_character F π ψ hψ
  obtain ⟨t₀, ht₀⟩ := residue_character_frobenius_adjoint χ hχ
  obtain ⟨t, ht⟩ := IsLocalRing.residue_surjective (R := O) t₀
  have hex : ∃ s₀, χ s₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (AddChar.ext χ 1 h)
  obtain ⟨s₀, hs₀⟩ := hex
  obtain ⟨s, hs⟩ := IsLocalRing.residue_surjective (R := O) s₀
  have hχs : χ (r s) = -1 := by
    have he : χ s₀ ^ 2 = 1 := by
      rw [pow_two, ← χ.map_add_eq_mul]
      have hzero : s₀ + s₀ = 0 := by linear_combination (CharP.cast_eq_zero (Residue F) 2) * s₀
      rw [hzero, χ.map_zero_eq_one]
    rw [show r s = s₀ from hs]
    exact (sq_eq_one_iff.mp he).resolve_left hs₀
  refine ⟨π.val * s, 2 * c * t, c, ⟨s * t, ?_⟩, ?_, ?_, ?_⟩
  · calc
      (π.val * s) * (2 * c * t) = 2 * (π.val * c) * (s * t) := by ring
      _ = 4 * (s * t) := by rw [← hc]; ring
  · intro y
    apply Units.val_injective
    have hb : ((2 * c * t : O) : F) * (y : F) ^ 2 =
        4 / (π.val : F) * ((t * y ^ 2 : O) : F) := by
      change (2 * (c : F) * (t : F)) * (y : F) ^ 2 =
        4 / (π.val : F) * ((t : F) * (y : F) ^ 2)
      field_simp
      linear_combination 2 * (t : F) * (y : F) ^ 2 * hcF
    have hy : 2 * (c : F) * (y : F) = 4 / (π.val : F) * (y : F) := by
      field_simp
      linear_combination 2 * (y : F) * hcF
    rw [hb, hy, ← hχr, ← hχr, map_mul, map_pow, ht]
    exact ht₀ (r y)
  · apply Units.val_injective
    have he : ((π.val * s : O) : F) * (c : F) ^ 2 =
        4 / (π.val : F) * (s : F) := by
      change ((π.val : F) * (s : F)) * (c : F) ^ 2 = _
      field_simp
      linear_combination (s : F) * ((π.val : F) * (c : F) + 2) * hcF
    rw [he, ← hχr, hχs]
    rfl
  · intro y
    have he : 2 * ((π.val * s : O) : F) * (c : F) * (y : F) =
        4 * ((s * y : O) : F) := by
      change 2 * ((π.val : F) * (s : F)) * (c : F) * (y : F) =
        4 * ((s : F) * (y : F))
      linear_combination 2 * (s : F) * (y : F) * hcF
    rw [he]
    exact trivial_on_four O.toSubring ψ hψ (s * y)

/-- The integral upper and lower long roots have the expected integral matrices. -/
theorem integralLongRoot_projection_matrices (i : Fin n) (t : Integers F) :
    (metaplecticIntegralProjection F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i t)).val =
      Matrix.fromBlocks 1 (Matrix.single i i t) 0 1 ∧
    (metaplecticIntegralProjection F n ψ hψ (integralCanonicalNegativeLongRoot F n ψ hψ i t)).val =
      Matrix.fromBlocks 1 0 (Matrix.single i i t) 1 := by
  have lift (g : metaplecticK F n ψ hψ)
      (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F))
      (h : (metaplecticProjection F n ψ hψ g.val).val = M.map (Integers F).val.toRingHom) :
      (metaplecticIntegralProjection F n ψ hψ g).val = M := by
    have he := (congrArg (fun a : K F n ↦ a.val)
      (metaplecticIntegralProjection_spec F n ψ hψ g)).trans h
    apply Matrix.ext
    intro a b
    exact Subtype.val_injective (congrArg (fun M : Matrix _ _ F ↦ M a b) he)
  constructor
  · apply lift
    change (metaplecticProjection F n ψ hψ
      (canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd (t : F)))).val = _
    rw [canonicalLongRoot_matrix]
    simp only [Matrix.fromBlocks_map, Matrix.map_single, Matrix.map_one, Matrix.map_zero,
      map_zero, map_one]
    rfl
  · apply lift
    rw [integralCanonicalNegativeLongRoot_val]
    have hQ : (Matrix.single i i (1 : F)).toBilin'.toQuadraticMap = QuadraticMap.proj i i := by
      ext z
      simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply',
        Matrix.single_mulVec_eq, dotProduct_smul, QuadraticMap.proj_apply]
    rw [← hQ, canonicalNegativeQuadraticRoot_matrix F n ψ hψ _ (by
      simp [Matrix.IsSymm, Matrix.transpose_single])]
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [Matrix.fromBlocks_map, Matrix.map_single, Matrix.map_one, Matrix.map_zero,
      map_zero, map_one]
    rfl

/-- A long-root phase which is linear on the integral lattice becomes a translation. -/
theorem negativeLongRoot_lattice_translation (i : Fin n) (b c : Integers F)
    (hp : ∀ y : Integers F, ψ ((b : F) * (y : F) ^ 2) = ψ (2 * (c : F) * (y : F)))
    (f : LocalLatticeSpace F n) :
    (tauL F n ψ hψ (integralCanonicalNegativeLongRoot F n ψ hψ i (-b)) f).val =
      schwartzTranslate F n (-(Pi.single i (c : F))) f.val := by
  let d : Fin n → F := Pi.single i (c : F)
  have phase (v : LocalLatticeSpace F n) :
      quadraticPhase F n ψ hψ ((b : F) • QuadraticMap.proj i i) v.val =
        schwartzModulate F n ψ hψ d v.val := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro z
    change (ψ ((b : F) * (z i * z i)) : ℂ) * v.val.val z =
      localFourierKernel F n ψ hψ d z * v.val.val z
    by_cases hz : ∀ j, z j ∈ Integers F
    · have h := hp ⟨z i, hz i⟩
      rw [← pow_two, h]
      simp [localFourierKernel_apply, d, Pi.single_apply, mul_comm, mul_left_comm, mul_assoc]
    · rw [v.property.1 z (not_forall.mp hz), mul_zero, mul_zero]
  change omegaPsi F n ψ hψ (integralCanonicalNegativeLongRoot F n ψ hψ i (-b)).val f.val = _
  rw [integralCanonicalNegativeLongRoot_val, omegaPsi_canonicalNegativeQuadraticRoot]
  have hQ : -(((-b : Integers F) : F) • (QuadraticMap.proj i i : QuadraticForm F (Fin n → F))) =
      (b : F) • QuadraticMap.proj i i := by
    ext z
    simp only [QuadraticMap.neg_apply, QuadraticMap.smul_apply, Subalgebra.coe_neg, smul_eq_mul]
    ring
  rw [hQ, localFourierEquiv_lattice, phase]
  apply (localFourierEquiv F n ψ hψ).injective
  rw [LinearEquiv.apply_symm_apply]
  change schwartzModulate F n ψ hψ d _ =
    localFourierOperator F n ψ hψ (latticeFourierHaar F n) (schwartzTranslate F n (-d) f.val)
  rw [localFourierOperator_translate, neg_neg]
  congr 1
  exact (localFourierEquiv_lattice F n ψ hψ f).symm

/-- The finite covering group contains a commutator equal to its nontrivial central sign. -/
theorem levelFour_exists_sign_commutator (hn : 0 < n) :
    ∃ x y : levelFourExtension F n ψ hψ,
      Commute (levelFourReduction F n ψ hψ x) (levelFourReduction F n ψ hψ y) ∧
      ⁅x, y⁆ = levelFourCentralSign F n ψ hψ hn levelFourMinusSign := by
  classical
  have hp₀ := exists_anticommuting_root_parameters F ψ hψ
  let a := hp₀.choose
  let b := hp₀.choose_spec.choose
  let c := hp₀.choose_spec.choose_spec.choose
  have hp₁ := hp₀.choose_spec.choose_spec.choose_spec
  let t := hp₁.1.choose
  have ht : a * b = 4 * t := hp₁.1.choose_spec
  have hp := hp₁.2.1
  have hsign := hp₁.2.2.1
  let i : Fin n := ⟨0, hn⟩
  let X := integralCanonicalLongRoot F n ψ hψ i a
  let Y := integralCanonicalNegativeLongRoot F n ψ hψ i (-b)
  let q := QuotientGroup.mk' (levelFourSharp F n ψ hψ)
  let D := levelFourReduction F n ψ hψ
  let r := Ideal.Quotient.mk (rationalIdeal (Integers F) 4)
  have hprod : r a * r (-b) = 0 := by
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨-t, by rw [mul_neg, ht]; ring⟩
  have hcomm : Commute (D (q X)) (D (q Y)) := by
    apply Subtype.ext
    change (metaplecticIntegralProjection F n ψ hψ X).val.map r *
        (metaplecticIntegralProjection F n ψ hψ Y).val.map r =
      (metaplecticIntegralProjection F n ψ hψ Y).val.map r *
        (metaplecticIntegralProjection F n ψ hψ X).val.map r
    have hx := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F) ↦ M.map r)
      (integralLongRoot_projection_matrices F n ψ hψ i a).1
    have hy := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F) ↦ M.map r)
      (integralLongRoot_projection_matrices F n ψ hψ i (-b)).2
    apply (congrArg₂ (· * ·) hx hy).trans
    apply Eq.trans _ (congrArg₂ (· * ·) hy hx).symm
    simp only [Matrix.fromBlocks_map, Matrix.map_one, Matrix.map_zero, Matrix.map_single,
      map_zero, map_one, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, zero_add, add_zero, Matrix.single_mul_single_same,
      hprod, mul_comm (r (-b)) (r a), Matrix.single_zero]
  have hnot : ¬ Commute (q X) (q Y) := by
    intro he
    let δ := latticeDelta F n 0
    let d : Fin n → F := Pi.single i (c : F)
    have hδ : δ.val.val 0 = 1 := by
      change (latticeDelta F n 0).val.val (integralVector F n 0) = 1
      rw [latticeDelta_integralVector]
      have hz : reduceVector F n (0 : Fin n → Integers F) = 0 := by
        funext j
        exact map_zero (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
      rw [hz, if_pos rfl]
    have hx (v : LocalLatticeSpace F n) (z : Fin n → F) :
        (tauL F n ψ hψ X v).val.val z = (ψ ((a : F) * z i ^ 2) : ℂ) * v.val.val z :=
      omegaPsi_canonicalLongRoot F n ψ hψ i (a : F) v.val z
    have hy (v : LocalLatticeSpace F n) (z : Fin n → F) :
        (tauL F n ψ hψ Y v).val.val z = v.val.val (z + -d) :=
      congrArg (fun g : SchwartzBruhat (Fin n → F) ↦ g.val z)
        (negativeLongRoot_lattice_translation F n ψ hψ i b c hp v)
    have hv := congrArg (fun U : Module.End ℂ (LocalLatticeSpace F n) ↦ (U δ).val.val d)
      (he.map (levelFourTau F n ψ hψ)).eq
    change (tauL F n ψ hψ X (tauL F n ψ hψ Y δ)).val.val d =
      (tauL F n ψ hψ Y (tauL F n ψ hψ X δ)).val.val d at hv
    have hl := hx (tauL F n ψ hψ Y δ) d
    have hr := hy (tauL F n ψ hψ X δ) d
    have hv' := hl.symm.trans (hv.trans hr)
    have hyδ := hy δ d
    have hxδ := hx δ (d + -d)
    have hvalue := (congrArg (fun z : ℂ ↦ (ψ ((a : F) * d i ^ 2) : ℂ) * z) hyδ).symm.trans
      (hv'.trans hxδ)
    simp only [add_neg_cancel, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      mul_zero, ψ.map_zero_eq_one, Units.val_one, hδ, mul_one] at hvalue
    have hd : d i = (c : F) := by simp [d]
    rw [hd, hsign] at hvalue
    norm_num at hvalue
  have select_sign {G B : Type _} [Group G] [Group B] (p : G →* B)
      (j : rootsOfUnity 2 ℂ →* G) (hk : p.ker = j.range) (x y : G)
      (hc : Commute (p x) (p y)) (hne : ¬ Commute x y) : ⁅x, y⁆ = j levelFourMinusSign := by
    have hp : p ⁅x, y⁆ = 1 := (map_commutatorElement p x y).trans hc.commutator_eq
    have hr : ⁅x, y⁆ ∈ j.range := hk ▸ hp
    obtain ⟨z, hz⟩ := hr
    rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 z.val).mp z.property) with h | h
    · have he : z = 1 := Subtype.ext (Units.ext h)
      rw [he, map_one] at hz
      exact False.elim (hne (commutatorElement_eq_one_iff_commute.mp hz.symm))
    · have he : z = levelFourMinusSign := Subtype.ext (Units.ext h)
      exact hz.symm.trans (congrArg j he)
  exact ⟨q X, q Y, hcomm, select_sign D (levelFourCentralSign F n ψ hψ hn)
    (equation_2_6 F n ψ hψ hn).2.1.monoidHom_ker_eq (q X) (q Y) hcomm hnot⟩

/-- Proposition 2.4: the full central kernel of (2.6) lies in the derived subgroup. -/
theorem levelFour_kernel_le_commutator (hn : 0 < n) :
    (levelFourReduction F n ψ hψ).ker ≤ commutator (levelFourExtension F n ψ hψ) := by
  have criterion {G : Type _} [Group G] (j : rootsOfUnity 2 ℂ →* G)
      (hex : ∃ x y : G, ⁅x, y⁆ = j levelFourMinusSign) : j.range ≤ commutator G := by
    rintro _ ⟨z, rfl⟩
    rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 z.val).mp z.property) with h | h
    · have he : z = 1 := Subtype.ext (Units.ext h)
      rw [he, map_one]
      exact (commutator G).one_mem
    · have he : z = levelFourMinusSign := Subtype.ext (Units.ext h)
      rw [he]
      obtain ⟨x, y, hxy⟩ := hex
      rw [← hxy]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have h := levelFour_exists_sign_commutator F n ψ hψ hn
  have hex : ∃ x y : levelFourExtension F n ψ hψ,
      ⁅x, y⁆ = levelFourCentralSign F n ψ hψ hn levelFourMinusSign :=
    ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.2⟩
  exact (le_of_eq (equation_2_6 F n ψ hψ hn).2.1.monoidHom_ker_eq).trans
    (criterion _ hex)

/-- Proposition 2.4: the actual finite central extension admits no homomorphic section. -/
theorem levelFour_extension_nonsplit (hn : 0 < n) :
    ¬ ∃ s : K (A (Integers F)) n →* levelFourExtension F n ψ hψ,
      (levelFourReduction F n ψ hψ).comp s = MonoidHom.id _ := by
  letI : One (levelFourExtension F n ψ hψ) :=
    (QuotientGroup.Quotient.group (levelFourSharp F n ψ hψ)).toOne
  have criterion {G B : Type _} [Group G] [Group B] (p : G →* B)
      (hc : ∀ z, p z = 1 → ∀ w, Commute z w) (x y : G)
      (hxy : Commute (p x) (p y)) (hnot : ¬ Commute x y) :
      ¬ ∃ s : B →* G, p.comp s = MonoidHom.id B := by
    rintro ⟨s, hs⟩
    have right (z : B) : p (s z) = z := DFunLike.congr_fun hs z
    have split (z : G) : p (z * (s (p z))⁻¹) = 1 := by
      rw [map_mul, map_inv, right, mul_inv_cancel]
    have hx := hc (x * (s (p x))⁻¹) (split x)
    have hy := hc (y * (s (p y))⁻¹) (split y)
    apply hnot
    have h := (hx (y * (s (p y))⁻¹)).mul_right (hx (s (p y)))
    have h' := ((hy (s (p x))).symm).mul_right (hxy.map s)
    simpa only [inv_mul_cancel_right] using h.mul_left h'
  have hex := levelFour_exists_sign_commutator F n ψ hψ hn
  let x := hex.choose
  let y := hex.choose_spec.choose
  have hxy := hex.choose_spec.choose_spec
  refine criterion (levelFourReduction F n ψ hψ) ?_ x y hxy.1 ?_
  · intro z hz w
    have hr : z ∈ (levelFourCentralSign F n ψ hψ hn).range :=
      (equation_2_6 F n ψ hψ hn).2.1.monoidHom_ker_eq ▸ hz
    let t := hr.choose
    have ht : levelFourCentralSign F n ψ hψ hn t = z := hr.choose_spec
    exact ht ▸ levelFourCentralSign_central F n ψ hψ hn t w
  · intro hc
    have he := hxy.2.symm.trans
      ((commutatorElement_eq_one_iff_commute.mpr hc).trans
        (map_one (levelFourCentralSign F n ψ hψ hn)).symm)
    have hminus := (equation_2_6 F n ψ hψ hn).1 he
    have hval := congrArg (fun z : rootsOfUnity 2 ℂ ↦ (z.val : ℂ)) hminus
    norm_num [levelFourMinusSign] at hval

end
end Char2Theta.Dyadic

/-! ## 有限扩张的二上同调类（式 (2.6) 之后）

复系数采用乘法群 `ℂˣ` 的平凡作用，以 `Additive ℂˣ` 的整数模表示接入
mathlib 的 `groupCohomology.H2`；`ULift` 仅协调宇宙层级。
-/

namespace Char2Theta
noncomputable section
open scoped Classical commutatorElement

namespace CentralExtension
variable {N : Type*} {E : Type*} {G M : Type _}
  [CommGroup N] [Group E] [Group G] (S : GroupExtension N E G)

/-- Normalize mathlib's chosen set-theoretic section at the identity. -/
def normalizedSection : S.Section where
  toFun g := S.surjInvRightHom g * (S.surjInvRightHom 1)⁻¹
  rightInverse_rightHom g := by simp

/-- The normalized section sends the identity to the identity. -/
theorem normalizedSection_one : normalizedSection S 1 = 1 := by
  exact mul_inv_cancel _

variable (s : S.Section)

/-- The factor set is the unique kernel element in `s(g)s(h)s(gh)⁻¹`. -/
def factor (g h : G) : N :=
  (s.mul_mul_mul_inv_mem_range_inl g h).choose

/-- The factor set uses the given inclusion of the original extension. -/
theorem inl_factor (g h : G) :
    S.inl (factor S s g h) = s g * s h * (s (g * h))⁻¹ := by
  exact (s.mul_mul_mul_inv_mem_range_inl g h).choose_spec

/-- Multiplication of section representatives is twisted by the factor set. -/
theorem factor_mul_section (g h : G) :
    S.inl (factor S s g h) * s (g * h) = s g * s h := by
  rw [inl_factor, inv_mul_cancel_right]

/-- A section normalized at one has a normalized factor set. -/
theorem factor_normalized (hs : s 1 = 1) (g : G) :
    factor S s 1 g = 1 ∧ factor S s g 1 = 1 := by
  constructor <;> apply S.inl_injective <;> simp [inl_factor, hs]

/-- Centrality and associativity give the multiplicative 2-cocycle identity. -/
theorem factor_cocycle (hc : ∀ z x, Commute (S.inl z) x) (g h j : G) :
    factor S s (g * h) j * factor S s g h =
      factor S s h j * factor S s g (h * j) := by
  apply S.inl_injective
  apply mul_right_cancel (b := s (g * (h * j)))
  calc
    S.inl (factor S s (g * h) j * factor S s g h) * s (g * (h * j)) =
        S.inl (factor S s g h) * (S.inl (factor S s (g * h) j) * s ((g * h) * j)) := by
      rw [mul_comm (factor S s (g * h) j), map_mul, mul_assoc, mul_assoc g h j]
    _ = (s g * s h) * s j := by
      rw [factor_mul_section, ← mul_assoc, factor_mul_section]
    _ = S.inl (factor S s h j) * (s g * s (h * j)) := by
      rw [mul_assoc, ← factor_mul_section S s h j, ← mul_assoc,
        ← (hc (factor S s h j) (s g)).eq, mul_assoc]
    _ = S.inl (factor S s h j * factor S s g (h * j)) * s (g * (h * j)) := by
      rw [map_mul S.inl, mul_assoc, factor_mul_section]

/-- On commuting base elements a symmetric factor set forces all lifts to commute. -/
theorem commute_of_factor_symmetric (hc : ∀ z x, Commute (S.inl z) x)
    (x y : E) (hxy : Commute (S.rightHom x) (S.rightHom y))
    (hf : factor S s (S.rightHom x) (S.rightHom y) =
      factor S s (S.rightHom y) (S.rightHom x)) : Commute x y := by
  have hs : Commute (s (S.rightHom x)) (s (S.rightHom y)) := by
    change _ * _ = _ * _
    rw [← factor_mul_section, hf, hxy.eq, factor_mul_section]
  have rep (z : E) : ∃ a : N, z = S.inl a * s (S.rightHom z) := by
    have hz : z * (s (S.rightHom z))⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      simp
    obtain ⟨a, ha⟩ := hz
    exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
  obtain ⟨a, ha⟩ := rep x
  obtain ⟨b, hb⟩ := rep y
  have hcomm := ((hc a (S.inl b)).mul_right (hc a (s (S.rightHom y)))).mul_left
    (((hc b (s (S.rightHom x))).symm).mul_right hs)
  simpa only [← ha, ← hb] using hcomm

/-- The central change between two sections. -/
def transition (t : S.Section) (g : G) : N :=
  (s.mul_inv_mem_range_inl t g).choose

/-- The transition function records the actual change of representatives. -/
theorem inl_transition (t : S.Section) (g : G) :
    S.inl (transition S s t g) = s g * (t g)⁻¹ := by
  exact (s.mul_inv_mem_range_inl t g).choose_spec

/-- Changing section multiplies the factor set by a coboundary. -/
theorem factor_change_section (hc : ∀ z x, Commute (S.inl z) x)
    (t : S.Section) (g h : G) :
    factor S s g h = transition S s t g * transition S s t h /
      transition S s t (g * h) * factor S t g h := by
  apply S.inl_injective
  have repr (x : G) : s x = S.inl (transition S s t x) * t x := by
    rw [inl_transition, inv_mul_cancel_right]
  rw [map_mul, map_div, map_mul, inl_factor, inl_factor, repr g, repr h, repr (g * h)]
  have he := (hc (transition S s t h) (t g)).eq
  have he' := (hc (transition S s t (g * h)) (t g * t h * (t (g * h))⁻¹)).inv_left.eq
  simp only [mul_inv_rev, div_eq_mul_inv]
  calc
    _ = S.inl (transition S s t g) * S.inl (transition S s t h) *
        (t g * t h * (t (g * h))⁻¹) * (S.inl (transition S s t (g * h)))⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc (t g) (S.inl (transition S s t h)), ← he, mul_assoc]
    _ = _ := by rw [mul_assoc, ← he']; group

variable [CommGroup M] (χ : N →* M)
  (hc : ∀ z x, Commute (S.inl z) x)
  (k : Type _) [CommRing k] [Module k (Additive M)]

/-- The coefficient-pushed factor set as a mathlib 2-cocycle for trivial action. -/
def cocycle : groupCohomology.cocycles₂ (Rep.trivial k G (Additive M)) :=
  ⟨fun p ↦ Additive.ofMul (χ (factor S s p.1 p.2)), by
    apply (groupCohomology.mem_cocycles₂_iff _).mpr
    intro g h j
    change χ (factor S s (g * h) j) * χ (factor S s g h) =
      χ (factor S s h j) * χ (factor S s g (h * j))
    simpa only [← map_mul] using congrArg χ (factor_cocycle S s hc g h j)⟩

/-- The class of the extension's factor set in mathlib's actual second cohomology. -/
def cohomologyClass : groupCohomology.H2 (Rep.trivial k G (Additive M)) :=
  groupCohomology.H2π _ (cocycle S s χ hc k)

/-- The cohomology class is independent of the chosen set-theoretic section. -/
theorem cohomologyClass_section_independent (t : S.Section) :
    cohomologyClass S s χ hc k = cohomologyClass S t χ hc k := by
  apply (groupCohomology.H2π_eq_iff _ _).mpr
  refine ⟨fun g ↦ Additive.ofMul (χ (transition S s t g)), ?_⟩
  funext p
  obtain ⟨g, h⟩ := p
  change χ (transition S s t h) / χ (transition S s t (g * h)) *
      χ (transition S s t g) = χ (factor S s g h) / χ (factor S t g h)
  rw [factor_change_section S s hc t g h]
  simp only [map_mul, map_div]
  rw [mul_div_cancel_right]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- An injective coefficient inclusion detects noncommuting lifts of commuting elements. -/
theorem cohomologyClass_ne_zero (hχ : Function.Injective χ)
    (x y : E) (hxy : Commute (S.rightHom x) (S.rightHom y))
    (hne : ¬ Commute x y) : cohomologyClass S s χ hc k ≠ 0 := by
  intro hz
  have hb := (groupCohomology.H2π_eq_zero_iff (cocycle S s χ hc k)).mp hz
  obtain ⟨b, hb⟩ := hb
  have value (g h : G) : b h - b (g * h) + b g =
      Additive.ofMul (χ (factor S s g h)) := congrFun hb (g, h)
  have he : χ (factor S s (S.rightHom x) (S.rightHom y)) =
      χ (factor S s (S.rightHom y) (S.rightHom x)) := by
    apply Additive.ofMul.injective
    rw [← value, ← value, hxy.eq]
    abel
  exact hne (commute_of_factor_symmetric S s hc x y hxy (hχ he))

/-- Trivial multiplicative coefficients, keeping the universes required by mathlib aligned. -/
abbrev trivialCoefficients.{u} (G M k : Type u) [Group G] [CommGroup M]
    [CommRing k] [Module k (Additive M)] : Rep k G :=
  Rep.trivial k G (Additive M)

end CentralExtension

namespace Dyadic
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Equation (2.6), with its original inclusion and projection, as a mathlib extension. -/
def levelFourGroupExtension (hn : 0 < n) :
    GroupExtension (rootsOfUnity 2 ℂ) (levelFourExtension F n ψ hψ)
      (K (A (Integers F)) n) where
  inl := levelFourCentralSign F n ψ hψ hn
  rightHom := levelFourReduction F n ψ hψ
  inl_injective := (equation_2_6 F n ψ hψ hn).1
  range_inl_eq_ker_rightHom := (equation_2_6 F n ψ hψ hn).2.1.monoidHom_ker_eq.symm
  rightHom_surjective := (equation_2_6 F n ψ hψ hn).2.2

/-- A set-theoretic section, normalized at one, of the actual finite quotient. -/
def levelFourSetSection (hn : 0 < n) : (levelFourGroupExtension F n ψ hψ hn).Section :=
  CentralExtension.normalizedSection _

/-- The `μ₂`-valued cocycle representing the actual finite metaplectic extension. -/
def levelFourCocycle (hn : 0 < n) (g h : K (A (Integers F)) n) : rootsOfUnity 2 ℂ :=
  CentralExtension.factor _ (levelFourSetSection F n ψ hψ hn) g h

/-- The chosen cocycle is the actual multiplication defect of the section. -/
theorem levelFourCocycle_spec (hn : 0 < n) (g h : K (A (Integers F)) n) :
    levelFourCentralSign F n ψ hψ hn (levelFourCocycle F n ψ hψ hn g h) *
      levelFourSetSection F n ψ hψ hn (g * h) =
      levelFourSetSection F n ψ hψ hn g * levelFourSetSection F n ψ hψ hn h := by
  exact CentralExtension.factor_mul_section (levelFourGroupExtension F n ψ hψ hn)
    (levelFourSetSection F n ψ hψ hn) g h

/-- Both normalizations hold for every base element. -/
theorem levelFourCocycle_normalized (hn : 0 < n) (g : K (A (Integers F)) n) :
    levelFourCocycle F n ψ hψ hn 1 g = 1 ∧
      levelFourCocycle F n ψ hψ hn g 1 = 1 := by
  exact CentralExtension.factor_normalized _ _ (CentralExtension.normalizedSection_one _) g

/-- The normalized `μ₂` factor set satisfies the 2-cocycle identity. -/
theorem levelFourCocycle_identity (hn : 0 < n) (g h j : K (A (Integers F)) n) :
    levelFourCocycle F n ψ hψ hn (g * h) j * levelFourCocycle F n ψ hψ hn g h =
      levelFourCocycle F n ψ hψ hn h j * levelFourCocycle F n ψ hψ hn g (h * j) := by
  exact CentralExtension.factor_cocycle _ _ (levelFourCentralSign_central F n ψ hψ hn) g h j

/-- The usual coefficient inclusion, with a universe lift only. -/
def levelFourComplexInclusion : rootsOfUnity 2 ℂ →* ULift ℂˣ :=
  MulEquiv.ulift.symm.toMonoidHom.comp (rootsOfUnity 2 ℂ).subtype

/-- Complex-unit coefficients, with trivial symplectic action and the usual integer module. -/
abbrev levelFourComplexCoefficients :=
  CentralExtension.trivialCoefficients (K (A (Integers F)) n) (ULift ℂˣ) (ULift ℤ)

/-- The image of the `μ₂` cocycle under the usual inclusion into `ℂˣ`. -/
def levelFourComplexCocycle (hn : 0 < n) :
    groupCohomology.cocycles₂ (levelFourComplexCoefficients F n) :=
  CentralExtension.cocycle (levelFourGroupExtension F n ψ hψ hn)
    (levelFourSetSection F n ψ hψ hn) levelFourComplexInclusion
    (levelFourCentralSign_central F n ψ hψ hn) (ULift ℤ)

/-- The complex-unit second cohomology class attached to (2.6). -/
def levelFourCohomologyClass (hn : 0 < n) :
    groupCohomology.H2 (levelFourComplexCoefficients F n) :=
  groupCohomology.H2π _ (levelFourComplexCocycle F n ψ hψ hn)

/-- Every section of (2.6) gives the same complex cohomology class. -/
theorem levelFourCohomologyClass_eq_section (hn : 0 < n)
    (s : (levelFourGroupExtension F n ψ hψ hn).Section) :
    levelFourCohomologyClass F n ψ hψ hn =
      CentralExtension.cohomologyClass (levelFourGroupExtension F n ψ hψ hn) s
        levelFourComplexInclusion (levelFourCentralSign_central F n ψ hψ hn)
        (ULift ℤ) := by
  exact CentralExtension.cohomologyClass_section_independent _ _ _ _ _ s

/-- The class stays nonzero after enlarging coefficients from `μ₂` to `ℂˣ`. -/
theorem levelFourCohomologyClass_ne_zero (hn : 0 < n) :
    levelFourCohomologyClass F n ψ hψ hn ≠ 0 := by
  letI : One (levelFourExtension F n ψ hψ) :=
    (QuotientGroup.Quotient.group (levelFourSharp F n ψ hψ)).toOne
  have hex := levelFour_exists_sign_commutator F n ψ hψ hn
  let x := hex.choose
  let y := hex.choose_spec.choose
  have hxy := hex.choose_spec.choose_spec
  apply CentralExtension.cohomologyClass_ne_zero (levelFourGroupExtension F n ψ hψ hn)
    (levelFourSetSection F n ψ hψ hn) levelFourComplexInclusion
    (levelFourCentralSign_central F n ψ hψ hn) (ULift ℤ)
    (MulEquiv.ulift.symm.injective.comp Subtype.val_injective) x y hxy.1
  intro hc
  have he := hxy.2.symm.trans
    (hc.commutator_eq.trans (map_one (levelFourCentralSign F n ψ hψ hn)).symm)
  have hminus := (equation_2_6 F n ψ hψ hn).1 he
  have hval := congrArg (fun z : rootsOfUnity 2 ℂ ↦ (z.val : ℂ)) hminus
  norm_num [levelFourMinusSign] at hval

end Dyadic
end
end Char2Theta

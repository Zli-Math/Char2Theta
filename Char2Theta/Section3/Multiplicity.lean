import Char2Theta.Section3.Restriction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# 模二同余原像的重数空间

重数空间取原格表示与给定表示在模二同余原像上的交织映射。非分歧时，
剩余域辛群通过共轭作用在该空间上，张量评价给出式 (3.8) 的等变同构。
射影下降取约化到剩余域后相差一个非零复标量的意义。
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace Char2Theta.Dyadic

section Multiplicity
variable {G S U V : Type*} [Group G] [Group S] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] (N : Subgroup G) (r : G →* S)
  (τ : Representation ℂ G U) (π : Representation ℂ G V)

/-- Hom on the normal subgroup before descent of its conjugation action. -/
abbrev MultiplicityHom := Representation.IntertwiningMap (A := ℂ) (G := ↥N) (V := U) (W := V)
    (τ.comp N.subtype) (π.comp N.subtype)

/-- The sum of all copies of the restricted source inside the target. -/
def multiplicityIsotype : Submodule ℂ V :=
  ⨆ T : MultiplicityHom N τ π, LinearMap.range T.toLinearMap

/-- The descended action and evaluation in the isotypic decomposition. -/
structure ResidueMultiplicityModel where
  action : Representation ℂ S (MultiplicityHom N τ π)
  conjugation (g : G) (T : MultiplicityHom N τ π) (w : U) :
    (action (r g) T) w = π g (T (τ g⁻¹ w))
  evaluation : (U ⊗[ℂ] MultiplicityHom N τ π) ≃ₗ[ℂ] multiplicityIsotype N τ π
  evaluation_tmul (w : U) (T : MultiplicityHom N τ π) :
    (evaluation (w ⊗ₜ[ℂ] T)).val = T w
  equivariant (g : G) (x) :
    (evaluation (Representation.tprod τ (action.comp r) g x)).val = π g (evaluation x).val
end Multiplicity


variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- Reduction of the original integral metaplectic group to the residue field. -/
def metaplecticResidueReduction : metaplecticK F n ψ hψ →* K (Residue F) n :=
  (symplecticMap n (IsLocalRing.residue (Integers F))).comp
    (metaplecticIntegralProjection F n ψ hψ)

/-- The preimage of the level of the rational integer two, viewed inside the integral cover. -/
abbrev levelTwoInK := (metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (metaplecticK F n ψ hψ) V)

/-- The multiplicity space for the original lattice action. -/
abbrev levelTwoMultiplicity :=
  MultiplicityHom (G := ↥(metaplecticK F n ψ hψ)) (U := LocalLatticeSpace F n) (V := V)
    (levelTwoInK F n ψ hψ) (tauL F n ψ hψ) π
/-- The corresponding isotypic component in the target. -/
abbrev levelTwoIsotype :=
  multiplicityIsotype (G := ↥(metaplecticK F n ψ hψ)) (U := LocalLatticeSpace F n) (V := V)
    (levelTwoInK F n ψ hψ) (tauL F n ψ hψ) π
/-- The model in (3.8) for the dyadic residue projection. -/
abbrev LatticeMultiplicityModel :=
  ResidueMultiplicityModel (G := ↥(metaplecticK F n ψ hψ)) (U := LocalLatticeSpace F n) (V := V)
    (levelTwoInK F n ψ hψ)
    (metaplecticResidueReduction F n ψ hψ) (tauL F n ψ hψ) π

end Char2Theta.Dyadic

open scoped MonoidAlgebra
namespace Char2Theta.Dyadic

section NormalAction
variable {G S U V : Type*} [Group G] [Group S] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] (N : Subgroup G) [N.Normal]
  (τ : Representation ℂ G U) (π : Representation ℂ G V)

private theorem act_mul {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (a b : G) (x : W) : ρ a (ρ b x) = ρ (a * b) x := by
  rw [map_mul]; rfl

private def conjugateIntertwiner (g : G) (T : MultiplicityHom N τ π) : MultiplicityHom N τ π :=
  ((τ.linHom π) g T.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro n w
    let h : N := ⟨g⁻¹ * n.val * g, (inferInstance : N.Normal).conj_mem' _ n.property g⟩
    have e := T.isIntertwining (τ.comp N.subtype) (π.comp N.subtype) h (τ g⁻¹ w)
    change T (τ h.val (τ g⁻¹ w)) = π h.val (T (τ g⁻¹ w)) at e
    change π g (T (τ g⁻¹ (τ n.val w))) = π n.val (π g (T (τ g⁻¹ w)))
    have eq : τ h.val (τ g⁻¹ w) = τ g⁻¹ (τ n.val w) := by
      simp only [act_mul, h, mul_assoc, mul_inv_cancel, mul_one]
    rw [← eq, e, act_mul, act_mul]
    simp [h, ← mul_assoc])

private def intertwinerConjugation : Representation ℂ G (MultiplicityHom N τ π) where
  toFun g :=
    { toFun := conjugateIntertwiner N τ π g
      map_add' T T' := Representation.IntertwiningMap.toLinearMap_injective _ _
        (map_add ((τ.linHom π) g) T.toLinearMap T'.toLinearMap)
      map_smul' c T := Representation.IntertwiningMap.toLinearMap_injective _ _
        (map_smul ((τ.linHom π) g) c T.toLinearMap) }
  map_one' := LinearMap.ext fun T ↦ Representation.IntertwiningMap.toLinearMap_injective _ _
    (congrArg (fun f : Module.End ℂ (U →ₗ[ℂ] V) ↦ f T.toLinearMap) (map_one (τ.linHom π)))
  map_mul' g h := LinearMap.ext fun T ↦ Representation.IntertwiningMap.toLinearMap_injective _ _
    (congrArg (fun f : Module.End ℂ (U →ₗ[ℂ] V) ↦ f T.toLinearMap) (map_mul (τ.linHom π) g h))

private theorem quotientMultiplicityAction (r : G →* S) (hs : Function.Surjective r) (hk : r.ker = N) :
    ∃ μ : Representation ℂ S (MultiplicityHom N τ π), ∀ g T w,
      (μ (r g) T) w = π g (T (τ g⁻¹ w)) := by
  let c := intertwinerConjugation N τ π
  have trivial : r.ker ≤ c.asGroupHom.ker := by
    intro g hg
    apply Units.ext
    apply LinearMap.ext
    intro T
    apply Representation.IntertwiningMap.toLinearMap_injective _ _
    apply LinearMap.ext
    intro w
    let k : N := ⟨g, hk.le hg⟩
    have h := T.isIntertwining (τ.comp N.subtype) (π.comp N.subtype) k (τ g⁻¹ w)
    change T (τ g (τ g⁻¹ w)) = π g (T (τ g⁻¹ w)) at h
    change π g (T (τ g⁻¹ w)) = T w
    simpa only [act_mul, mul_inv_cancel, map_one, Module.End.one_apply] using h.symm
  let lift := r.liftOfSurjective hs ⟨c.asGroupHom, trivial⟩
  refine ⟨(Units.coeHom _).comp lift, fun g T w ↦ ?_⟩
  have h : lift (r g) = c.asGroupHom g := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  exact congrArg (fun u : (Module.End ℂ (MultiplicityHom N τ π))ˣ ↦ (u.val T) w) h

end NormalAction

section Evaluation
variable {H U V : Type*} [Group H] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] (η : Representation ℂ H U) (σ : Representation ℂ H V)

private def intertwinerEvaluation : (U ⊗[ℂ] η.IntertwiningMap σ) →ₗ[ℂ] V :=
  TensorProduct.lift (Representation.IntertwiningMap.toLinearMapl η σ).flip

/-- Schur's lemma identifies the commutant with the scalars, so Jacobson density
realizes any linear operator on a specified finite set by the group algebra. -/
private theorem finiteDensity [FiniteDimensional ℂ U] [η.IsIrreducible]
    (L : U →ₗ[ℂ] U) (s : Finset U) :
    ∃ r : ℂ[H], ∀ w ∈ s, η.asAlgebraHom r w = L w := by
  classical
  let W := η.asModule
  let e := η.asModuleEquiv
  let B := (e.symm.toLinearMap.comp L).comp e.toLinearMap
  let C : Module.End (Module.End ℂ[H] W) W :=
    { toFun := B
      map_add' := B.map_add
      map_smul' := by
        intro f x
        obtain ⟨a, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed
          (A := ℂ[H]) (V := η.asModule) ℂ).surjective f
        exact B.map_smul a x }
  obtain ⟨r, hr⟩ := jacobson_density (R := ℂ[H]) C (s.image e.symm)
  refine ⟨r, fun w hw ↦ ?_⟩
  have h := congrArg e (hr (e.symm w) (Finset.mem_image_of_mem _ hw))
  change e (e.symm (L (e (e.symm w)))) = e (r • e.symm w) at h
  simpa only [LinearEquiv.apply_symm_apply, e, η.asModuleEquiv_map_smul] using h.symm

private theorem intertwinerEvaluation_injective [FiniteDimensional ℂ U] [η.IsIrreducible] :
    Function.Injective (intertwinerEvaluation η σ) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let b := Module.finBasis ℂ U
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b x
  rw [Finsupp.sum_fintype _ _ (fun i ↦ TensorProduct.tmul_zero _ _)] at hc
  rw [← hc, map_sum] at hx
  change ∑ i, c i (b i) = 0 at hx
  have comm (T : η.IntertwiningMap σ) (r : ℂ[H]) (w : U) :
      T (η.asAlgebraHom r w) = σ.asAlgebraHom r (T w) :=
    (Representation.IntertwiningMap.equivLinearMapAsModule η σ T).map_smul r (η.asModuleEquiv.symm w)
  have coeff (i : Fin (Module.finrank ℂ U)) (w : U) : c i w = 0 := by
    let L := b.constr ℂ (Pi.single i w)
    obtain ⟨r, hr⟩ := finiteDensity η L (Finset.univ.image b)
    have h : ∑ j, c j (L (b j)) = 0 := by
      calc
        _ = ∑ j, c j (η.asAlgebraHom r (b j)) := Finset.sum_congr rfl fun j _ ↦
          congrArg (c j) (hr (b j) (Finset.mem_image_of_mem b (Finset.mem_univ j))).symm
        _ = σ.asAlgebraHom r (∑ j, c j (b j)) := by simp only [comm, map_sum]
        _ = 0 := by rw [hx, map_zero]
    simpa [L, Pi.single_apply, apply_ite] using h
  have cz (i : Fin (Module.finrank ℂ U)) : c i = 0 :=
    Representation.IntertwiningMap.toLinearMap_injective _ _ (LinearMap.ext (coeff i))
  rw [← hc]
  simp [cz]

private theorem intertwinerEvaluation_range :
    (intertwinerEvaluation η σ).range =
      ⨆ T : η.IntertwiningMap σ, LinearMap.range T.toLinearMap := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w T =>
      exact (le_iSup (fun T : η.IntertwiningMap σ ↦ T.toLinearMap.range) T)
        (show T w ∈ T.toLinearMap.range from ⟨w, rfl⟩)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · apply iSup_le
    intro T y hy
    obtain ⟨w, rfl⟩ := hy
    exact ⟨w ⊗ₜ[ℂ] T, rfl⟩
end Evaluation

section Model
variable {G S U V : Type*} [Group G] [Group S] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] (N : Subgroup G) (r : G →* S)
  (τ : Representation ℂ G U) (π : Representation ℂ G V)

private def residueMultiplicityModelOfIrreducible [FiniteDimensional ℂ U]
    (hs : Function.Surjective r) (hk : r.ker = N)
    (hirr : Representation.IsIrreducible (k := ℂ) (G := ↥N) (V := U) (τ.comp N.subtype)) :
    ResidueMultiplicityModel N r τ π := by
  classical
  letI : N.Normal := (congrArg (fun K : Subgroup G ↦ K.Normal) hk).mp inferInstance
  let η : Representation ℂ N U := τ.comp N.subtype
  let σ : Representation ℂ N V := π.comp N.subtype
  letI : η.IsIrreducible := hirr
  let act := quotientMultiplicityAction N τ π r hs hk
  let μ := act.choose
  have hμ := act.choose_spec
  let ev := intertwinerEvaluation η σ
  let E := (LinearEquiv.ofInjective ev (intertwinerEvaluation_injective η σ)).trans
    (LinearEquiv.ofEq _ _ (intertwinerEvaluation_range η σ))
  refine ⟨μ, hμ, E, fun _ _ ↦ rfl, fun g x ↦ ?_⟩
  let left := ev.comp ((Representation.tprod τ (μ.comp r)) g)
  let right := (π g).comp ev
  have e : left = right := TensorProduct.ext' fun w T ↦ by
    change (μ (r g) T) (τ g w) = π g (T w)
    rw [hμ]
    have cancel : τ g⁻¹ (τ g w) = w := by
      change (τ g⁻¹ * τ g) w = w
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [cancel]
  exact LinearMap.congr_fun e x

/-- A scalar coordinate identifies the self-intertwining space with the trivial line. -/
abbrev HasTrivialSelfMultiplicity (D : ResidueMultiplicityModel N r τ τ) : Prop :=
  ∃ E : MultiplicityHom N τ τ ≃ₗ[ℂ] ℂ, ∀ g T, E (D.action g T) = E T

/-- Schur's scalar identification sends the descended conjugation on End to the identity. -/
private theorem selfMultiplicityOfIrreducible [FiniteDimensional ℂ U]
    (hs : Function.Surjective r)
    (hirr : Representation.IsIrreducible (k := ℂ) (G := ↥N) (V := U) (τ.comp N.subtype))
    (D : ResidueMultiplicityModel N r τ τ) :
    HasTrivialSelfMultiplicity N r τ D := by
  let η : Representation ℂ N U := τ.comp N.subtype
  letI : η.IsIrreducible := hirr
  let E := LinearEquiv.ofBijective (Algebra.linearMap ℂ (η.IntertwiningMap η))
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := η))
  refine ⟨E.symm, fun s T ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hs s
  obtain ⟨a, rfl⟩ := E.surjective T
  apply congrArg E.symm
  apply Representation.IntertwiningMap.toLinearMap_injective _ _
  apply LinearMap.ext
  intro w
  have h := D.conjugation g (E a) w
  change _ = τ g (a • τ g⁻¹ w) at h
  change (D.action (r g) (E a)) w = a • w
  rw [h, map_smul]
  change a • ((τ g * τ g⁻¹) w) = a • w
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

end Model

section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

private theorem symplecticMap_injective_of_injective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (symplecticMap n f) := by
  intro g h e
  exact Subtype.ext (Matrix.ext fun i j ↦ hf (congrArg (fun m : K B n ↦ m.val i j) e))

/-- In the unramified case the residue map is onto and has exactly the level-two kernel. -/
theorem unramified_residue_quotient (he : ramificationIndex (Integers F) = 1) :
    Function.Surjective (metaplecticResidueReduction F n ψ hψ) ∧
    (metaplecticResidueReduction F n ψ hψ).ker = levelTwoInK F n ψ hψ := by
  refine ⟨(local_symplecticMap_surjective n _ IsLocalRing.residue_surjective).comp
    (metaplecticIntegralProjection_surjective F n ψ hψ), ?_⟩
  let E := unramifiedREquivResidue F he
  let f := symplecticMap n E.toRingHom
  have inj := symplecticMap_injective_of_injective n E.toRingHom E.injective
  ext g
  change f (metaplecticReductionTwo F n ψ hψ g) = 1 ↔ g.val ∈ metaplecticKlevel F n ψ hψ 2
  exact (show f (metaplecticReductionTwo F n ψ hψ g) = 1 ↔ metaplecticReductionTwo F n ψ hψ g = 1 from
    ⟨fun h ↦ inj (h.trans (map_one f).symm), fun h ↦ (congrArg f h).trans (map_one f)⟩).trans
    (mem_metaplecticReductionTwo_ker F n ψ hψ g)

private theorem residue_of_levelTwo (g : metaplecticK F n ψ hψ) (hg : g ∈ levelTwoInK F n ψ hψ) :
    metaplecticResidueReduction F n ψ hψ g = 1 := by
  have le : rationalIdeal (Integers F) 2 ≤ IsLocalRing.maximalIdeal (Integers F) := by
    rw [rationalIdeal_two]
    exact Ideal.pow_le_self (ramificationIndex_pos F).ne'
  let f := symplecticMap n (Ideal.Quotient.factor le)
  have h : metaplecticReductionTwo F n ψ hψ g = 1 :=
    (mem_metaplecticReductionTwo_ker F n ψ hψ g).mpr hg
  exact (congrArg f h).trans (map_one f)

private theorem liftPauliTranslation (b : Fin n → R (Integers F))
    (hb : ∀ i, b i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) (hn : 0 < n) :
    ∃ g : levelTwoInK F n ψ hψ, (tauL F n ψ hψ).asGroupHom g.val = latticePauliX F n ψ hψ b := by
  let τ := (tauL F n ψ hψ).asGroupHom
  let N := levelTwoInK F n ψ hψ
  have eq : (τ.restrict N).range = pauliJ F n ψ hψ :=
    (MonoidHom.restrict_range N τ).trans (metaplecticLevelTwo_tauL_image F n ψ hψ hn)
  exact MonoidHom.mem_range.mp (eq.ge (latticePauliX_mem_pauliJ F n ψ hψ b hb))
end

section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (metaplecticK F n ψ hψ) V)

/-- The model of (3.8), including its residue symplectic action and evaluation map. -/
def unramifiedMultiplicityModel (hn : 0 < n) (he : ramificationIndex (Integers F) = 1) :
    LatticeMultiplicityModel F n ψ hψ π := by
  have ih := (levelTwoTau_irreducible_iff F n ψ hψ hn).2 he
  let r := metaplecticResidueReduction F n ψ hψ
  let N := levelTwoInK F n ψ hψ
  have q := unramified_residue_quotient F n ψ hψ he
  exact @residueMultiplicityModelOfIrreducible (metaplecticK F n ψ hψ) (K (Residue F) n)
    (LocalLatticeSpace F n) V inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance N r (tauL F n ψ hψ) π inferInstance q.1 q.2 ih

/-- Formula (3.8), with the residue action, actual evaluation and full integral equivariance. -/
theorem equation_3_8 (hn : 0 < n) (he : ramificationIndex (Integers F) = 1) :
    Nonempty (LatticeMultiplicityModel F n ψ hψ π) :=
  ⟨unramifiedMultiplicityModel F n ψ hψ π hn he⟩

/-- The multiplicity space of the lattice representation itself affords the trivial character. -/
theorem lattice_self_multiplicity (hn : 0 < n) (he : ramificationIndex (Integers F) = 1)
    (D : @LatticeMultiplicityModel F _ _ _ n ψ hψ _ _ (LocalLatticeSpace F n)
      inferInstance inferInstance (tauL F n ψ hψ)) :
    @HasTrivialSelfMultiplicity (metaplecticK F n ψ hψ) (K (Residue F) n) (LocalLatticeSpace F n)
      inferInstance inferInstance inferInstance inferInstance (levelTwoInK F n ψ hψ)
      (metaplecticResidueReduction F n ψ hψ) (tauL F n ψ hψ) D := by
  have ih := (levelTwoTau_irreducible_iff F n ψ hψ hn).2 he
  have q := unramified_residue_quotient F n ψ hψ he
  have self := @selfMultiplicityOfIrreducible (metaplecticK F n ψ hψ) (K (Residue F) n) (LocalLatticeSpace F n)
    inferInstance inferInstance inferInstance inferInstance (levelTwoInK F n ψ hψ)
    (metaplecticResidueReduction F n ψ hψ) (tauL F n ψ hψ) inferInstance q.1
    ih D
  exact self

end

section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

private theorem exists_translation_label (hn : 0 < n) :
    ∃ b : Fin n → R (Integers F), (∀ i, b i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) ∧ b ≠ 0 := by
  classical
  let e := ramificationIndex (Integers F)
  let J := residueIdealLayer F (e / 2)
  have he : 0 < e := ramificationIndex_pos F
  have hc : Nat.card J = residueCard F ^ (e - e / 2) := residueIdealLayer_card F _ (Nat.div_le_self _ _)
  haveI : Nontrivial J := Finite.one_lt_card_iff_nontrivial.mp
    (hc.symm ▸ one_lt_pow₀ (residueCard_gt_one F) (show e - e / 2 ≠ 0 by omega))
  obtain ⟨c, hc0⟩ := exists_ne (0 : J)
  exact ⟨fun _ ↦ c.val, fun _ ↦ c.property, fun h ↦ hc0 (Subtype.ext (congrFun h ⟨0, hn⟩))⟩

private theorem translation_nonscalar (b : Fin n → R (Integers F)) (hb : b ≠ 0) (z : ℂˣ) :
    latticePauliX F n ψ hψ b ≠ latticeScalar F n z := by
  intro h
  have labels := latticePauli_normalForm_injective F n ψ hψ (a₁ := (1, b, 0)) (a₂ := (z, 0, 0))
  apply hb
  exact congrArg (fun t : ℂˣ × (Fin n → R (Integers F)) × (Fin n → R (Integers F)) ↦ t.2.1)
    (labels (by simpa only [map_one, latticePauliX_zero, latticePauliZ_zero, one_mul, mul_one] using h))

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- A nonscalar in level two acts trivially after reduction to the residue field. -/
theorem levelTwo_nonscalar_in_residue_kernel (hn : 0 < n) :
    ∃ g : metaplecticK F n ψ hψ, g ∈ levelTwoInK F n ψ hψ ∧
      metaplecticResidueReduction F n ψ hψ g = 1 ∧
      ∀ z : ℂˣ, (tauL F n ψ hψ).asGroupHom g ≠ latticeScalar F n z := by
  let labels := exists_translation_label F n hn
  let b := labels.choose
  let lift := liftPauliTranslation F n ψ hψ b labels.choose_spec.1 hn
  let g := lift.choose
  exact ⟨g.val, g.property, residue_of_levelTwo F n ψ hψ g.val g.property,
    fun z h ↦ translation_nonscalar F n ψ hψ b labels.choose_spec.2 z (lift.choose_spec.symm.trans h)⟩

private theorem no_scalar_factor {G H U Z : Type*} [Group G] [Group H] [Group U] [Group Z]
    (r : G →* H) (τ : G →* U) (s : Z →* U) {N : Subgroup G}
    (w : ∃ g : G, g ∈ N ∧ r g = 1 ∧ ∀ z, τ g ≠ s z) :
    ¬ ∃ P : H → U, ∀ g : G, ∃ z : Z, τ g = s z * P (r g) := by
  rintro ⟨P, hP⟩
  obtain ⟨g, _, hr, hns⟩ := w
  obtain ⟨a, ha⟩ := hP 1
  obtain ⟨b, hb⟩ := hP g
  simp only [map_one] at ha
  rw [hr] at hb
  have h1 : P 1 = (s a)⁻¹ := by
    calc P 1 = (s a)⁻¹ * (s a * P 1) := by simp
         _ = (s a)⁻¹ := by rw [← ha, mul_one]
  apply hns (b * a⁻¹)
  simpa only [h1, map_mul, map_inv] using hb

/-- The projective class of the full lattice action does not factor through residue reduction,
even if representatives over the residue group are chosen set-theoretically. -/
theorem lattice_no_projective_descent (hn : 0 < n) :
    ¬ ∃ P : K (Residue F) n → (Module.End ℂ (LocalLatticeSpace F n))ˣ,
      ∀ g : metaplecticK F n ψ hψ, ∃ z : ℂˣ,
        (tauL F n ψ hψ).asGroupHom g = latticeScalar F n z * P (metaplecticResidueReduction F n ψ hψ g) := by
  exact no_scalar_factor (metaplecticResidueReduction F n ψ hψ) (tauL F n ψ hψ).asGroupHom
    (latticeScalar F n) (levelTwo_nonscalar_in_residue_kernel F n ψ hψ hn)
end

end Char2Theta.Dyadic

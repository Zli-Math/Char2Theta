import Char2Theta

/-! Source-facing uses of the published results (Char2Theta, 2026-10-09, pp. 2–10).
The harness elaborates this file against the project root after building the candidate. -/

set_option autoImplicit false
open Char2Theta Char2Theta.Dyadic
open scoped BigOperators
noncomputable section

-- (1.1) and the two central/label conventions of §1.2.
example (N : ℕ) :
    Function.Injective (projectivePauli N) ∧
    Function.MulExact (projectivePauli N) (projectiveSymplectic N) ∧
    Function.Surjective (projectiveSymplectic N) := equation_1_1 N

example (N : ℕ) (v : Labels N) (U : Clifford N) :
    projectivePauli N (.ofAdd v) = QuotientGroup.mk (pauliClifford N (PauliAut.rep v)) ∧
    projectiveSymplectic N (QuotientGroup.mk U) =
      labelSymplecticMatrixEquiv N (PauliAut.toSymplectic N (cliffordAction N U)) :=
  ⟨projectivePauli_eq_mk N v, projectiveSymplectic_mk N U⟩

example (N : ℕ) (h : Heisenberg₄ N) :
    heisenbergEquivPauli N h = ⟨(h.label.2, h.label.1), h.central⟩ := rfl
example : phase 1 = Complex.I ∧ twoLift 1 = (2 : ZMod 4) ∧ sign 1 = (-1 : ℂ) :=
  ⟨phase_one, twoLift_one, sign_one⟩

-- The sign of the form itself, including rings in which 1 and -1 differ.
example {O : Type*} [CommRing O] {n : ℕ} (v w : W O n) :
    pairingForm O n v w = dotProduct v.1 w.2 - dotProduct w.1 v.2 :=
  pairingForm_apply v w

variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] (n : ℕ)
local notation "O" => Integers F
local notation "e" => ramificationIndex O
variable (ψ : AddChar F ℂˣ)
-- Supply exactly (1.2) on the source side, including its quantifier over all integers.
private abbrev conductor (F : Type*) [Field F] [Algebra ℚ_[2] F] (ψ : AddChar F ℂˣ) :=
  {a : F | ∀ x : Integers F, ψ (a * (x : F)) = 1} =
    Set.range (fun x : Integers F ↦ (4 : F) * (x : F))
variable (hψ : conductor F ψ)

open scoped Char2Theta.Dyadic.SpectralTopology Char2Theta.Dyadic.BorelTopology

-- No independent topology, measure space, unramified hypothesis or finite field model is input.
example (π : Uniformizer O) (hr : 1 < e) :
    Ideal.Quotient.mk (Ideal.span {(2 : O)}) π.val ≠ 0 := uniformizer_ne_zero_in_R F hr π

example (r : ℕ) : metaplecticKlevel F n ψ hψ r =
    Subgroup.comap (metaplecticProjection F n ψ hψ)
      (Subgroup.map (symplecticMap n (Integers F).val.toRingHom)
        (symplecticMap n (Ideal.Quotient.mk (Ideal.span {(r : O)}))).ker) := rfl

-- §1.3: the actual cover has two lifts of every base point at positive rank.
example (hn : 0 < n) (g : K F n) :
    Nat.card {a : Mp F n ψ hψ | metaplecticProjection F n ψ hψ a = g} = 2 :=
  derivedIntertwinerProjection_fiber_card F n ψ hψ hn g

example (hn : 0 < n) :
    letI := derivedIntertwinerTopology F n ψ hψ
    IsCoveringMap (metaplecticProjection F n ψ hψ) :=
  derivedIntertwinerProjection_isCoveringMap F n ψ hψ hn

example (hn : 0 < n) (f : SchwartzBruhat (Fin n → F)) :
    omegaPsi F n ψ hψ (metaplecticEpsilon F n ψ hψ hn) f = -f :=
  derivedIntertwinerSchwartz_genuine F n ψ hψ hn f

-- (2.1) on the full local space detects translations and signs before reducing modulo two.
example (x y z : Fin n → F) (t : F) (f : SchwartzBruhat (Fin n → F)) :
    (localSchrodinger F n ψ hψ ⟨(x, y), t⟩ f).val z =
      (ψ (t + 2 * dotProduct x z - dotProduct x y) : ℂ) * f.val (z - y) :=
  localSchrodinger_apply F n ψ hψ _ f z

-- All three formulas in (2.2), for arbitrary field parameters.
example (i j : Fin n) (hij : i ≠ j) (t : F) (f : SchwartzBruhat (Fin n → F)) (y : Fin n → F) :
    (omegaPsi F n ψ hψ (canonicalDifferenceRoot F n ψ hψ i j hij (.ofAdd t)) f).val y =
      f.val (fun k ↦ if k = j then y j + t * y i else y k) :=
  omegaPsi_canonicalDifferenceRoot F n ψ hψ i j hij t f y

example (i j : Fin n) (hij : i ≠ j) (t : F) (f : SchwartzBruhat (Fin n → F)) (y : Fin n → F) :
    (omegaPsi F n ψ hψ (canonicalShortRoot F n ψ hψ i j hij (.ofAdd t)) f).val y =
      (ψ (2 * t * y i * y j) : ℂ) * f.val y := omegaPsi_canonicalShortRoot F n ψ hψ i j hij t f y

example (i : Fin n) (t : F) (f : SchwartzBruhat (Fin n → F)) (y : Fin n → F) :
    (omegaPsi F n ψ hψ (canonicalLongRoot F n ψ hψ i (.ofAdd t)) f).val y =
      (ψ (t * y i ^ 2) : ℂ) * f.val y := omegaPsi_canonicalLongRoot F n ψ hψ i t f y

example (x y : Fin n → F) : localFourierKernel F n ψ hψ y x =
    (ψ (2 * dotProduct x y) : ℂ) := localFourierKernel_apply F n ψ hψ x y

example (x y : Fin n → O) :
    fourierPairingChar F ψ hψ n (reduceVector F n x) (reduceVector F n y) =
      (ψ (2 * ∑ i, (x i : F) * (y i : F)) : ℂ) := fourierPairingChar_integral F n ψ hψ x y

-- The actual Weyl lift keeps its Gaussian scalar and the finite transform its positive scale.
example (f : LocalLatticeSpace F n) :
    tauLOperator F n ψ hψ (integralCanonicalWeyl F n ψ hψ) f =
      localWeilIndex F n ψ hψ (standardQuadraticDatum F n) • normalizedLatticeFourier F n ψ hψ f :=
  tauL_integralCanonicalWeyl F n ψ hψ f

example (f : LocalLatticeSpace F n) (y : Fin n → O) :
    (normalizedLatticeFourier F n ψ hψ f).val.val (integralVector F n y) =
      (((Real.sqrt ((residueCard F : ℝ) ^ (e * n)))⁻¹ : ℝ) : ℂ) *
        ∑ a, latticeEquivFinite F n f a * fourierPairingChar F ψ hψ n a (reduceVector F n y) := by
  rw [normalizedLatticeFourier_apply, latticeFourierScale_eq]

-- Proposition 2.1, including the exponent en rather than fn.
example (g : metaplecticK F n ψ hψ) (f : LocalLatticeSpace F n) :
    (tauL F n ψ hψ g f).val = omegaPsi F n ψ hψ g.val f.val := rfl

example : Representation.IsIrreducible (k := ℂ) (G := metaplecticK F n ψ hψ)
    (V := LocalLatticeSpace F n) (tauL F n ψ hψ) ∧
    Module.finrank ℂ (LocalLatticeSpace F n) = residueCard F ^ (e * n) :=
  ⟨tauL_isIrreducible F n ψ hψ, tauL_finrank F n⟩

-- Propositions 2.2–2.4: a rational level, the full test space and the actual finite extension.
example (hn : 0 < n) (g : congruence n (Ideal.span {(4 : O)})) :
    ∃! x : metaplecticK F n ψ hψ, metaplecticIntegralProjection F n ψ hψ x = g.val ∧
      tauLOperator F n ψ hψ x = 1 := levelFour_unique_trivial_lift F n ψ hψ hn g

example (f : SchwartzBruhat (Fin n → F)) :
    (∀ g : levelFourSharp F n ψ hψ, omegaPsi F n ψ hψ g.val.val f = f) ↔
      (∀ z, (∃ i, z i ∉ Integers F) → f.val z = 0) ∧
      ∀ z (u : Fin n → O), f.val (z + fun i ↦ 2 * (u i : F)) = f.val z :=
  levelFourSharp_fixed_iff F n ψ hψ f

example (hn : 0 < n) : Function.Injective (levelFourCentralSign F n ψ hψ hn) ∧
    Function.MulExact (levelFourCentralSign F n ψ hψ hn) (levelFourReduction F n ψ hψ) ∧
    Function.Surjective (levelFourReduction F n ψ hψ) := equation_2_6 F n ψ hψ hn

example (hn : 0 < n) :
    (¬ ∃ s : K (O ⧸ Ideal.span {(4 : O)}) n →* levelFourExtension F n ψ hψ,
      (levelFourReduction F n ψ hψ).comp s = MonoidHom.id _) ∧
    (levelFourReduction F n ψ hψ).ker ≤ commutator (levelFourExtension F n ψ hψ) :=
  ⟨levelFour_extension_nonsplit F n ψ hψ hn, levelFour_kernel_le_commutator F n ψ hψ hn⟩

example (hn : 0 < n) :
    (levelFourCohomologyClass F n ψ hψ hn :
      groupCohomology.H2 (CentralExtension.trivialCoefficients
        (K (O ⧸ Ideal.span {(4 : O)}) n) (ULift ℂˣ) (ULift ℤ))) ≠ 0 :=
  levelFourCohomologyClass_ne_zero F n ψ hψ hn

-- (3.1) counts the quotient by the central character kernel; its labels have dn binary coordinates.
example : Nat.card (FullPauli F n ψ hψ) = 4 * residueCard F ^ (2 * e * n) :=
  card_fullPauli F n ψ hψ

example : Function.Injective (fullPauliCenter F n ψ hψ) ∧
    Subgroup.center (FullPauli F n ψ hψ) = (fullPauliCenter F n ψ hψ).range :=
  ⟨fullPauliCenter_injective F n ψ hψ, fullPauli_center_eq F n ψ hψ⟩

example (z : rootsOfUnity 4 ℂ) (f : LocalLatticeSpace F n) :
    fullPauliRepresentation F n ψ hψ (fullPauliCenter F n ψ hψ z) f = (z.val : ℂ) • f :=
  fullPauliRepresentation_center F n ψ hψ z f

example (g : FullPauli F n ψ hψ) (f : LocalLatticeSpace F n) :
    latticePauliEquiv F n (fullPauliRepresentation F n ψ hψ g f) =
    Pauli.representation (Module.finrank ℚ_[2] F * n) (fullPauliEquivPauli F ψ hψ n g)
      (latticePauliEquiv F n f) := latticePauliEquiv_intertwines F n ψ hψ g f

example (x : O) : sign (binaryCharacter F ψ hψ (Ideal.Quotient.mk (rationalIdeal O 2) x)) =
    (ψ (2 * (x : F)) : ℂ) := binaryCharacterValue_spec F ψ hψ _

-- (3.2) tests the actual lattice operators after passage to finite coordinates.
example (c y : Fin n → R O) (f : LocalLatticeSpace F n) :
    latticeEquivFinite F n ((latticePauliX F n ψ hψ c).val f) y = latticeEquivFinite F n f (y - c) ∧
    latticeEquivFinite F n ((latticePauliZ F n ψ hψ c).val f) y =
      sign (binaryCharacter F ψ hψ (dotProduct c y)) * latticeEquivFinite F n f y := by
  rw [latticePauliX_finite, latticePauliZ_finite]
  exact ⟨rfl, rfl⟩

-- Lemma 3.1: use the ideal generated by the reduction of *any* uniformizer in O/(2).
private abbrev layer (π : Uniformizer O) (s : ℕ) : Ideal (R O) :=
  Ideal.span {(Ideal.Quotient.mk (rationalIdeal O 2) π.val) ^ s}
example (a x : R O) : binaryCharacter F ψ hψ (residueSquareAdjoint F ψ hψ a * x) =
    binaryCharacter F ψ hψ (a * x ^ 2) := residueSquareAdjoint_spec F ψ hψ a x

example (π : Uniformizer O) (a : R O) :
    (a ^ 2 = 0 ↔ a ∈ layer F π ((e + 1) / 2)) ∧
    (LinearMap.range (residueSquareAdjoint F ψ hψ) : Set (R O)) = layer F π (e / 2) := by
  simpa only [residueIdealLayer_uniformizer F π, layer] using
    And.intro (residueSquare_eq_zero_iff F a) (residueSquareAdjoint_range F ψ hψ)

-- Theorem 3.2, image clause: from the original lifted level to the generators on S_L.
example (hn : 0 < n) (π : Uniformizer O) :
    ((metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)).map
      (tauL F n ψ hψ).asGroupHom = Subgroup.closure
        ({u | ∃ z : ℂˣ, z ^ (if Even e then 2 else 4 : ℕ) = 1 ∧ u = latticeScalar F n z} ∪
         {u | ∃ c : Fin n → R O, (∀ i, c i ∈ layer F π (e / 2)) ∧ u = latticePauliX F n ψ hψ c} ∪
         {u | ∃ c : Fin n → R O, (∀ i, c i ∈ layer F π (e / 2)) ∧ u = latticePauliZ F n ψ hψ c}) := by
  simpa only [residueIdealLayer_uniformizer F π, layer, congruenceScalarOrder] using
    (metaplecticLevelTwo_tauL_image F n ψ hψ hn).trans (pauliJ_eq_closure F n ψ hψ)

example (hn : 0 < n) (z : ℂˣ) :
    latticeScalar F n z ∈ ((metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)).map
      (tauL F n ψ hψ).asGroupHom ↔ z ∈ rootsOfUnity (if Even e then 2 else 4) ℂ := by
  rw [metaplecticLevelTwo_tauL_image F n ψ hψ hn, latticeScalar_mem_pauliJ_iff,
    mem_rootsOfUnity]
  rfl

-- Theorem 3.2 counts the actual image. The size of the residue field and both
-- parity cases are stated independently of the project's order abbreviations.
example (hn : 0 < n) :
    Nat.card (((metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)).map
      (tauL F n ψ hψ).asGroupHom) =
      (if Even e then 2 else 4) * Nat.card (IsLocalRing.ResidueField O) ^
        (2 * n * ((e + 1) / 2)) :=
  metaplecticLevelTwo_tauL_image_card F n ψ hψ hn

-- Implemented reduction and kernel in Theorem 3.3, in the actual operator image.
example (g : metaplecticK F n ψ hψ) :
    latticeWeilReduction F n ψ hψ ((tauL F n ψ hψ).asGroupHom.rangeRestrict g) =
      symplecticMap n (Ideal.Quotient.mk (rationalIdeal O 2))
        (metaplecticIntegralProjection F n ψ hψ g) := latticeWeilReduction_spec F n ψ hψ g

example (hn : 0 < n) : Function.Surjective (latticeWeilReduction F n ψ hψ) ∧
    (latticeWeilReduction F n ψ hψ).ker.map (latticeWeilImage F n ψ hψ).subtype =
      pauliJ F n ψ hψ := by
  refine ⟨latticeWeilReduction_surjective F n ψ hψ, ?_⟩
  rw [latticeWeilReduction_exact, ← latticeWeilLevelTwoOperators_eq,
    latticeWeilLevelTwoOperators_eq_pauliJ F n ψ hψ hn]

-- Theorem 3.3: take the center before inclusion, in the range of the original representation.
example (hn : 0 < n) :
    (Subgroup.center (tauL F n ψ hψ).asGroupHom.range).map (tauL F n ψ hψ).asGroupHom.range.subtype =
      (rootsOfUnity (if Even e then 2 else 4) ℂ).map (latticeScalar F n) :=
  latticeWeilImage_center F n ψ hψ hn

-- Remark after Theorem 3.3. Use any uniformizer in O/(2), and the actual level-two image.
example (π : Uniformizer O) (he : Even e) : (layer F π (e / 2)) ^ 2 = ⊥ := by
  simpa only [residueIdealLayer_uniformizer F π, layer] using
    (residueIdealLayer_half_sq_of_even (K := F) he)

example (hn : 0 < n) (he : Even e)
    (u v : ((metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)).map
      (tauL F n ψ hψ).asGroupHom) : u.val * v.val = v.val * u.val :=
  congrArg Subtype.val (isMulCommutative_iff.mp
    (metaplecticLevelTwo_tauL_image_isMulCommutative_of_even F n ψ hψ hn he) u v)

-- Corollary 3.4, (3.6), relative to the symplectic group of the residue field.
example (hn : 0 < n) :
    let q := Nat.card (IsLocalRing.ResidueField O)
    let D := n * (2 * n + 1)
    let s := Nat.card (Matrix.symplecticGroup (Fin n) (IsLocalRing.ResidueField O))
    Nat.card (Matrix.symplecticGroup (Fin n) (O ⧸ Ideal.span {(2 : O)})) =
      q ^ ((e - 1) * D) * s ∧
    Nat.card (metaplecticK F n ψ hψ ⧸ levelFourSharp F n ψ hψ) =
      2 * q ^ ((2 * e - 1) * D) * s ∧
    Nat.card (tauL F n ψ hψ).asGroupHom.range =
      (if Even e then 2 else 4) * q ^ (2 * n * ((e + 1) / 2) + (e - 1) * D) * s :=
  corollary_3_4_relative_orders F n ψ hψ hn

-- (3.6), first line, on the residue field itself.
example : Nat.card (Matrix.symplecticGroup (Fin n) (IsLocalRing.ResidueField O)) =
    (Nat.card (IsLocalRing.ResidueField O)) ^ (n ^ 2) *
      ∏ i ∈ Finset.range n, ((Nat.card (IsLocalRing.ResidueField O)) ^ (2 * (i + 1)) - 1) :=
  symplectic_card_finite_field _ n

-- (3.7), with the representation descended to the finite quotient E of (2.6).
example (hn : 0 < n) :
    let r := residueDegree F * (e * (n * (2 * n + 1)) - 2 * n * ((e + 1) / 2)) -
      (if Odd e then 1 else 0)
    Nonempty ((levelFourTau F n ψ hψ).asGroupHom.ker ≃* Multiplicative (Fin r → ZMod 2)) := by
  have h : (if Even e then 0 else 1 : ℕ) = (if Odd e then 1 else 0) := by
    by_cases he : Even e <;> simp [← Nat.not_even_iff_odd, he]
  exact (congrArg (fun b : ℕ ↦ Nonempty ((levelFourTau F n ψ hψ).asGroupHom.ker ≃*
    Multiplicative (Fin (residueDegree F *
      (e * (n * (2 * n + 1)) - 2 * n * ((e + 1) / 2)) - b) → ZMod 2))) h).mp
    (corollary_3_4_kernel F n ψ hψ hn)

-- Theorem 3.5, expanded on the original level-two subgroup of the metaplectic cover.
example (hn : 0 < n) :
    let N := (metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)
    let q := Nat.card (IsLocalRing.ResidueField O)
    let I := Fin (q ^ (2 * n * (e / 2)))
    let W := Fin (q ^ (n * (e % 2))) → ℂ
    ∃ (σ : I → Representation ℂ N W) (E : LocalLatticeSpace F n ≃ₗ[ℂ] (I → W)),
      (∀ (g : N) v i, E (tauL F n ψ hψ g.val v) i = σ i g (E v i)) ∧
      (∀ i, (σ i).IsIrreducible) ∧ Pairwise (fun i j ↦ IsEmpty ((σ i).Equiv (σ j))) :=
  theorem_3_5 F n ψ hψ hn

-- §§3.3.1–3.3.2, before choosing any constituent or multiplicity space.
example (hn : 0 < n) :
    let N := (metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)
    Representation.IsIrreducible (k := ℂ) (G := ↥N) (V := LocalLatticeSpace F n)
      ((tauL F n ψ hψ).comp N.subtype) ↔ e = 1 :=
  levelTwoTau_irreducible_iff F n ψ hψ hn

-- Proof-free statement types for §3.3, checked in the original field and conductor context.
namespace MultiplicityTargets
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (metaplecticK F n ψ hψ) V)

/-- In the unramified case the residue map is onto and has exactly the level-two kernel. -/
def unramified_residue_quotient (_he : ramificationIndex (Integers F) = 1) : Prop :=
    Function.Surjective (metaplecticResidueReduction F n ψ hψ) ∧
    (metaplecticResidueReduction F n ψ hψ).ker = levelTwoInK F n ψ hψ

/-- Formula (3.8), with the residue action, actual evaluation and full integral equivariance. -/
def equation_3_8 (_hn : 0 < n) (_he : ramificationIndex (Integers F) = 1) : Prop :=
    Nonempty (LatticeMultiplicityModel F n ψ hψ π)

/-- The multiplicity space of the lattice representation itself affords the trivial character. -/
def lattice_self_multiplicity (_hn : 0 < n) (_he : ramificationIndex (Integers F) = 1)
    (D : @LatticeMultiplicityModel F _ _ _ n ψ hψ _ _ (LocalLatticeSpace F n)
      inferInstance inferInstance (tauL F n ψ hψ)) : Prop :=
    ∃ E : @levelTwoMultiplicity F _ _ _ n ψ hψ _ _ (LocalLatticeSpace F n)
      inferInstance inferInstance (tauL F n ψ hψ) ≃ₗ[ℂ] ℂ,
      ∀ g T, E (D.action g T) = E T

/-- A nonscalar in level two acts trivially after reduction to the residue field. -/
def levelTwo_nonscalar_in_residue_kernel (_hn : 0 < n) : Prop :=
    ∃ g : metaplecticK F n ψ hψ, g ∈ levelTwoInK F n ψ hψ ∧
      metaplecticResidueReduction F n ψ hψ g = 1 ∧
      ∀ z : ℂˣ, (tauL F n ψ hψ).asGroupHom g ≠ latticeScalar F n z

/-- The projective class of the full lattice action does not factor through residue reduction,
even if representatives over the residue group are chosen set-theoretically. -/
def lattice_no_projective_descent (_hn : 0 < n) : Prop :=
    ¬ ∃ P : K (Residue F) n → (Module.End ℂ (LocalLatticeSpace F n))ˣ,
      ∀ g : metaplecticK F n ψ hψ, ∃ z : ℂˣ,
        (tauL F n ψ hψ).asGroupHom g = latticeScalar F n z * P (metaplecticResidueReduction F n ψ hψ g)


end MultiplicityTargets
end

noncomputable section
set_option Elab.async false
open scoped TensorProduct Char2Theta.Dyadic.SpectralTopology Char2Theta.Dyadic.BorelTopology
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : conductor F ψ)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (metaplecticK F n ψ hψ) V)

example (he : ramificationIndex (Integers F) = 1) :
    MultiplicityTargets.unramified_residue_quotient F n ψ hψ he :=
  unramified_residue_quotient F n ψ hψ he

example (hn : 0 < n) (he : ramificationIndex (Integers F) = 1) :
    MultiplicityTargets.equation_3_8 F n ψ hψ π hn he := equation_3_8 F n ψ hψ π hn he

example (hn : 0 < n) (he : ramificationIndex (Integers F) = 1)
    (D : @LatticeMultiplicityModel F _ _ _ n ψ hψ _ _ (LocalLatticeSpace F n)
      inferInstance inferInstance (tauL F n ψ hψ)) :
    MultiplicityTargets.lattice_self_multiplicity F n ψ hψ hn he D := by
  have h := lattice_self_multiplicity F n ψ hψ hn he D
  dsimp only [MultiplicityTargets.lattice_self_multiplicity, HasTrivialSelfMultiplicity,
    levelTwoMultiplicity, inferInstance] at h ⊢
  with_reducible exact h

example (hn : 0 < n) : MultiplicityTargets.levelTwo_nonscalar_in_residue_kernel F n ψ hψ hn :=
  levelTwo_nonscalar_in_residue_kernel F n ψ hψ hn

example (hn : 0 < n) : MultiplicityTargets.lattice_no_projective_descent F n ψ hψ hn :=
  lattice_no_projective_descent F n ψ hψ hn

private theorem checkEvaluation {G S U V : Type*} [Group G] [Group S] [AddCommGroup U]
    [Module ℂ U] [AddCommGroup V] [Module ℂ V] (N : Subgroup G) (r : G →* S)
    (τ : Representation ℂ G U) (π : Representation ℂ G V) (D : ResidueMultiplicityModel N r τ π)
    (g : G) (w : U) (T : MultiplicityHom N τ π) :
    (D.evaluation (w ⊗ₜ[ℂ] T)).val = T w ∧
    (D.evaluation ((τ g w) ⊗ₜ[ℂ] (D.action (r g) T))).val = π g (T w) :=
  ⟨D.evaluation_tmul w T,
    (D.equivariant g (w ⊗ₜ[ℂ] T)).trans (congrArg (π g) (D.evaluation_tmul w T))⟩

-- Apply both evaluation laws to the actual model, with the original integral action.
example (hn : 0 < n) (he : ramificationIndex (Integers F) = 1) (g : metaplecticK F n ψ hψ)
    (w : LocalLatticeSpace F n) (T : levelTwoMultiplicity F n ψ hψ π) :=
  checkEvaluation (G := ↥(metaplecticK F n ψ hψ)) (S := K (Residue F) n)
    (U := LocalLatticeSpace F n) (V := V) (levelTwoInK F n ψ hψ)
    (metaplecticResidueReduction F n ψ hψ) (tauL F n ψ hψ) π
    (unramifiedMultiplicityModel F n ψ hψ π hn he) g w T
end

namespace Q2Targets
open Char2Theta.Dyadic.Q2
open scoped Char2Theta.Dyadic.BorelTopology
noncomputable section
local notation "O₂" => Integers ℚ_[2]
variable (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ)

/-- Coefficients and label ideal in the first paragraph of §4.1. -/
def parameters : Prop :=
  ramificationIndex O₂ = 1 ∧ residueDegree ℚ_[2] = 1 ∧
    residueIdealLayer ℚ_[2] (ramificationIndex O₂ / 2) = ⊤ ∧
    Nonempty (R O₂ ≃+* F₂) ∧ Nonempty (A O₂ ≃+* ZMod 4)

/-- The actual kernel as a subgroup of the ambient invertible lattice operators. -/
def pauliKernel (_hn : 0 < n) : Prop :=
  ((latticeWeilReduction ℚ_[2] n ψ hψ).ker.map (G n ψ hψ).subtype) =
    (pauliOperator n ψ hψ).range

/-- Both arrows of the short exact sequence have their specified operator and reduction meanings. -/
def exactSequence (_hn : 0 < n) : Prop :=
  ∃ (ι : Pauli n →* G n ψ hψ) (p : G n ψ hψ →* K F₂ n),
    (G n ψ hψ).subtype.comp ι = pauliOperator n ψ hψ ∧
    (symplecticMap n (algebraMap F₂ (R O₂))).comp p = latticeWeilReduction ℚ_[2] n ψ hψ ∧
    Function.Injective ι ∧ Function.MulExact ι p ∧ Function.Surjective p

/-- The center of the whole operator image inside the same general linear group. -/
def center (_hn : 0 < n) : Prop :=
  (Subgroup.center (G n ψ hψ)).map (G n ψ hψ).subtype =
    (rootsOfUnity 4 ℂ).map (latticeScalar ℚ_[2] n)

end
end Q2Targets

example : Q2Targets.parameters := Char2Theta.Dyadic.Q2.parameters

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (hn : 0 < n) :
    Q2Targets.pauliKernel n ψ hψ hn := Char2Theta.Dyadic.Q2.pauli_kernel n ψ hψ hn

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (hn : 0 < n) :
    Q2Targets.exactSequence n ψ hψ hn := Char2Theta.Dyadic.Q2.equation_4_1 n ψ hψ hn

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (hn : 0 < n) :
    Q2Targets.center n ψ hψ hn := Char2Theta.Dyadic.Q2.center_eq_mu4 n ψ hψ hn

namespace Q2NormalizerTargets
open Char2Theta.Dyadic.Q2
noncomputable section
open scoped Char2Theta.Dyadic.BorelTopology
variable (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ)
  (hψ : HasConductorFour (Integers ℚ_[2]).toSubring ψ)

/-- The standard lattice Pauli operators are the original unitary Pauli matrices. -/
def operatorMatrix_pauli (x : Pauli n) : Prop :=
  operatorMatrix n (pauliOperator n ψ hψ x).val = Pauli.matrix x

/-- Orders from the two actual exact sequences (4.1) and (1.1). -/
def card_weilImage (_hn : 0 < n) : Prop :=
  Nat.card (G n ψ hψ) = 4 * Nat.card (ProjectiveClifford n)

/-- A finite-order matrix intertwining the Pauli operators preserves their Hermitian form. -/
def unitary_of_pauli_covariance (M : Matrix (Bits n) (Bits n) ℂ) (k : ℕ) (_hk : k ≠ 0)
    (_hpow : M ^ k = 1) (_hcov : ∀ x : Pauli n, ∃ y : Pauli n, M * Pauli.matrix x = Pauli.matrix y * M) : Prop :=
  M ∈ Matrix.unitaryGroup (Bits n) ℂ

/-- Faithful inclusion of the actual Weil matrices in the unitary Pauli normalizer. -/
def exists_clifford_inclusion (_hn : 0 < n) : Prop :=
  ∃ j : G n ψ hψ →* Clifford n, Function.Injective j ∧
    ∀ g, (j g).val.val = weilMatrix n ψ hψ g

/-- Weil conjugation on the Pauli matrices identifies the quotient by its scalar center. -/
def conjugation_equiv (_hn : 0 < n) : Prop :=
  ∃ (j : G n ψ hψ →* Clifford n) (E : ProjectiveG n ψ hψ ≃* PauliAut n),
    (∀ g, (j g).val.val = weilMatrix n ψ hψ g) ∧
    (∀ g, E (QuotientGroup.mk g) = cliffordAction n (j g)) ∧
    ∀ g x, weilMatrix n ψ hψ g * Pauli.matrix x =
      Pauli.matrix ((E (QuotientGroup.mk g)).val x) * weilMatrix n ψ hψ g

/-- The entire Clifford normalizer consists of unitary scalars times actual Weil matrices. -/
def clifford_eq_scalar_mul (_hn : 0 < n) : Prop :=
  Set.range (fun U : Clifford n ↦ U.val.val) =
    {M | ∃ (c : unitary ℂ) (g : G n ψ hψ), M = (c : ℂ) • weilMatrix n ψ hψ g}

/-- The quotient isomorphism sends the class of each included Weil matrix to its original class. -/
def projective_clifford_equiv (_hn : 0 < n) : Prop :=
  ∃ E : ProjectiveClifford n ≃* ProjectiveG n ψ hψ,
    ∀ (g : G n ψ hψ) (U : Clifford n), U.val.val = weilMatrix n ψ hψ g →
      E (QuotientGroup.mk U) = QuotientGroup.mk g

end
end Q2NormalizerTargets

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (x : Pauli n) :
    Q2NormalizerTargets.operatorMatrix_pauli n ψ hψ x := Char2Theta.Dyadic.Q2.operatorMatrix_pauli n ψ hψ x

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (hn : 0 < n) :
    Q2NormalizerTargets.card_weilImage n ψ hψ hn := Char2Theta.Dyadic.Q2.card_weilImage n ψ hψ hn

example (n : ℕ) (M : Matrix (Bits n) (Bits n) ℂ) (k : ℕ) (hk : k ≠ 0)
    (hpow : M ^ k = 1) (hcov : ∀ x : Pauli n, ∃ y : Pauli n, M * Pauli.matrix x = Pauli.matrix y * M) :
    Q2NormalizerTargets.unitary_of_pauli_covariance n M k hk hpow hcov := Char2Theta.Dyadic.Q2.unitary_of_pauli_covariance n M k hk hpow hcov

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (hn : 0 < n) :
    Q2NormalizerTargets.exists_clifford_inclusion n ψ hψ hn := Char2Theta.Dyadic.Q2.exists_clifford_inclusion n ψ hψ hn

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (hn : 0 < n) :
    Q2NormalizerTargets.conjugation_equiv n ψ hψ hn := Char2Theta.Dyadic.Q2.conjugation_equiv n ψ hψ hn

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (hn : 0 < n) :
    Q2NormalizerTargets.clifford_eq_scalar_mul n ψ hψ hn := Char2Theta.Dyadic.Q2.clifford_eq_scalar_mul n ψ hψ hn

example (n : ℕ) (ψ : AddChar ℚ_[2] ℂˣ) (hψ : conductor ℚ_[2] ψ) (hn : 0 < n) :
    Q2NormalizerTargets.projective_clifford_equiv n ψ hψ hn := Char2Theta.Dyadic.Q2.projective_clifford_equiv n ψ hψ hn

namespace Q2WeylSource
open Char2Theta.Dyadic.Q2
open scoped Char2Theta.Dyadic.BorelTopology Matrix
local notation "F" => ℚ_[2]
variable (ψ : AddChar F ℂˣ) (hψ : conductor F ψ) (hi : (ψ 1 : ℂ) = Complex.I)
local notation "τ" => tauL F 1 ψ hψ
local notation "W" => qubitMatrix (τ (integralCanonicalWeyl F 1 ψ hψ))

example : qubitMatrix (τ (integralCanonicalLongRoot F 1 ψ hψ 0 1)) = !![1, 0; 0, Complex.I] :=
  qubit_long_root ψ hψ hi

example : W = phaseGate * hadamard * phaseGate * hadamard * phaseGate :=
  weyl_rank_one_product ψ hψ hi

example : W = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) •
      (((Real.sqrt 2 : ℂ)⁻¹) • !![(1 : ℂ), 1; 1, -1]) ∧
    W = ((1 + Complex.I) / 2) • !![(1 : ℂ), 1; 1, -1] ∧
    W ^ 2 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  equation_4_2 ψ hψ hi

local notation "x₊" => integralCanonicalLongRootHom F 1 ψ hψ (0 : Fin 1)
local notation "x₋" => integralCanonicalNegativeLongRootHom F 1 ψ hψ (0 : Fin 1)

example (a : (Integers F)ˣ) :
    let red := Ideal.Quotient.mk (rationalIdeal (Integers F) 4)
    let w := canonicalRootWeylWord x₊ x₋
    let h := canonicalRootTorusWord x₊ x₋
    let ζ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)
    (red (a : Integers F) = 1 ∨ red (a : Integers F) = -1) ∧
      (red (a : Integers F) = 1 →
        qubitMatrix (τ (w a)) = ζ • hadamard ∧ qubitMatrix (τ (h a)) = 1) ∧
      (red (a : Integers F) = -1 →
        qubitMatrix (τ (w a)) = ζ⁻¹ • hadamard ∧
        qubitMatrix (τ (h a)) = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  odd_unit_weyl_torus ψ hψ hi a

end Q2WeylSource

namespace Q2WireSource
open Char2Theta.Dyadic.Q2
open scoped Char2Theta.Dyadic.BorelTopology Classical
local notation "F" => ℚ_[2]
local notation "B" => R (Integers F)
variable (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : conductor F ψ) (hi : (ψ 1 : ℂ) = Complex.I)
local notation "τ" => Representation.asGroupHom (tauL F n ψ hψ)
local notation "W" => fun j ↦ τ (wireWeyl n ψ hψ j)
local notation "H" => wireHadamard n ψ hψ

example (j : Fin n) (f : LocalLatticeSpace F n) (x : Fin n → B) :
    latticeEquivFinite F n ((W j).val f) x =
      ((1 + Complex.I) / 2) * ((if x j = 0 then 1 else -1) * latticeEquivFinite F n f x +
        latticeEquivFinite F n f (x - Pi.single j 1)) ∧
    latticeEquivFinite F n ((H j).val f) x =
      (Real.sqrt 2 : ℂ)⁻¹ * ((if x j = 0 then 1 else -1) * latticeEquivFinite F n f x +
        latticeEquivFinite F n f (x - Pi.single j 1)) :=
  ⟨wire_weyl_apply n ψ hψ hi j f x, wire_hadamard_apply n ψ hψ hi j f x⟩

example (x y : Fin n → B) :
    let K := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
    (∀ j, residueMatrix n (τ (integralCanonicalLongRoot F n ψ hψ j 1)).val x y ∈ K) ∧
    (∀ j, residueMatrix n (W j).val x y ∈ K) ∧
    (∀ i j (h : i ≠ j),
      residueMatrix n (τ (integralCanonicalDifferenceRoot F n ψ hψ i j h 1)).val x y ∈ K) ∧
    (∀ i j (h : i ≠ j),
      residueMatrix n (τ (integralCanonicalShortRoot F n ψ hψ i j h 1)).val x y ∈ K) :=
  ⟨fun j ↦ canonical_generator_entries n ψ hψ hi _ (Or.inl ⟨j, rfl⟩) x y,
   fun j ↦ canonical_generator_entries n ψ hψ hi _ (Or.inr (Or.inl ⟨j, rfl⟩)) x y,
   fun i j h ↦ canonical_generator_entries n ψ hψ hi _ (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl⟩))) x y,
   fun i j h ↦ canonical_generator_entries n ψ hψ hi _ (Or.inr (Or.inr (Or.inr ⟨i, j, h, rfl⟩))) x y⟩

example (hn : 0 < n) :
    let C := Subgroup.closure (wireGenerators n ψ hψ W)
    let D := Subgroup.closure (wireGenerators n ψ hψ H)
    let ζ := Units.mk0 (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) (Complex.exp_ne_zero _)
    latticeScalar F n ζ ∈ D ∧ latticeScalar F n ζ ∉ G n ψ hψ ∧ C ≠ D ∧ G n ψ hψ ≠ D :=
  (hadamard_changes_group n ψ hψ hi hn).2

end Q2WireSource

namespace Q2KernelSource
open Char2Theta.Dyadic.Q2 Matrix
open scoped Char2Theta.Dyadic.BorelTopology
local notation "F" => ℚ_[2]
variable (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "τ₄" => Representation.asGroupHom (levelFourTau F n ψ hψ)
local notation "π₄" => MonoidHom.comp (symplecticMap n fourCoefficients.toRingHom) (levelFourReduction F n ψ hψ)
local notation "B" => Matrix (Fin n) (Fin n) F₂

example : Function.Injective ((π₄).comp (MonoidHom.ker (τ₄)).subtype) :=
  kernel_projection_injective n ψ hψ

example (hn : 0 < n) (g : K (ZMod 4) n) :
    (∃ x : (MonoidHom.ker (τ₄)), π₄ x.val = g) ↔ ∃ a b c : B,
      b.transpose = b ∧ c.transpose = c ∧ b.diag = 0 ∧ c.diag = 0 ∧ a.trace = 0 ∧
      g.val = 1 + (fromBlocks a b c a.transpose).map twoLift :=
  proposition_4_1_image n ψ hψ hn g

example (hn : 0 < n) :
    Nonempty ((MonoidHom.ker (τ₄)) ≃* Multiplicative (Fin (2 * n ^ 2 - n - 1) → ZMod 2)) :=
  proposition_4_1_rank n ψ hψ hn

example (hn : 0 < n) :
    Nat.card (levelFourExtension F n ψ hψ) = 2 ^ (n * (2 * n + 1) + 1) * Nat.card (K F₂ n) ∧
    Nat.card (latticeWeilImage F n ψ hψ) = 2 ^ (2 * n + 2) * Nat.card (K F₂ n) :=
  level_four_orders n ψ hψ hn

end Q2KernelSource

namespace ChapterFourImagesSource
open scoped Char2Theta.Dyadic.BorelTopology
section
variable (ψ : AddChar ℚ_[2] ℂˣ) (hψ : HasConductorFour (Integers ℚ_[2]).toSubring ψ)
private noncomputable def publishedRow (n : ℕ) : ℕ × ℕ × ℕ × ℕ := (Module.finrank ℂ (LocalLatticeSpace ℚ_[2] n),
  Nat.card (levelFourExtension ℚ_[2] n ψ hψ), Nat.card (latticeWeilImage ℚ_[2] n ψ hψ),
  Nat.card (levelFourTau ℚ_[2] n ψ hψ).asGroupHom.ker)

example : publishedRow ψ hψ 1 = (2, 96, 96, 1) ∧ publishedRow ψ hψ 2 = (4, 1474560, 46080, 32) :=
  Q2.small_rank_table ψ hψ

example (n : ℕ) (hn : 0 < n) : Function.Injective (levelFourTau ℚ_[2] n ψ hψ).asGroupHom ↔
    n = 1 := Q2.levelFourTau_injective_iff ψ hψ n hn

example (n : ℕ) (hn : 2 ≤ n) : Nat.card (latticeWeilImage ℚ_[2] n ψ hψ) <
    Nat.card (levelFourExtension ℚ_[2] n ψ hψ) := Q2.weilImage_card_lt_cover ψ hψ n hn
end

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  (he : ramificationIndex (Integers F) = 1) (hn : 0 < n)

example : ∃ i : Pauli (n * residueDegree F) →* latticeWeilImage F n ψ hψ,
    (∀ x : FullPauli F n ψ hψ, (i ((Unramified.coordinates F n ψ hψ he).1 x)).val =
      (fullPauliRepresentation F n ψ hψ).asGroupHom x) ∧
    Function.Injective i ∧ Function.MulExact i
      ((symplecticMap n (unramifiedREquivResidue F he).toRingHom).comp
        (latticeWeilReduction F n ψ hψ)) ∧ Function.Surjective (Unramified.reduction F n ψ hψ he) :=
  Unramified.pauli_exact F n ψ hψ he hn

example : ∃ j : latticeWeilImage F n ψ hψ →* Clifford (n * residueDegree F),
    Function.Injective j ∧ (j.range : Set (Clifford (n * residueDegree F))).Finite ∧ ∀ g,
    (j g).val.val = LinearMap.toMatrixAlgEquiv'
      (((Unramified.coordinates F n ψ hψ he).2.conjAlgEquiv ℂ) g.val.val) :=
  Unramified.clifford_inclusion F n ψ hψ he hn

end ChapterFourImagesSource

-- 68-page monograph, §§6.1, 7.2 (pp. 20, 23).
namespace UnramifiedSymplecticStrictSource
open Char2Theta.Dyadic.Unramified
open scoped Char2Theta.Dyadic.BorelTopology

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  (he : ramificationIndex (Integers F) = 1)
local notation "k" => Residue F
local notation "Q" => n * residueDegree F
local notation "C" => residueLabelCoordinates F n ψ hψ he

example (x : FullPauli F n ψ hψ) :
    let v := (fullPauliLabel F n ψ hψ x).toAdd
    let e := unramifiedREquivResidue F he
    ((coordinates F n ψ hψ he).1 x).label =
      C (fun i ↦ e (v.1 i), fun i ↦ e (v.2 i)) :=
  residueLabelCoordinates_pauli F n ψ hψ he x

example (v w : W k n) :
    binarySymplectic (C v) (C w) =
      binaryCharacter F ψ hψ ((unramifiedREquivResidue F he).symm (pairing v w)) :=
  residueLabelCoordinates_pairing F n ψ hψ he v w

example (hn : 0 < n) (hf : 1 < residueDegree F) :
    ∃ ι : K k n →* K F₂ Q,
      (∀ (g : K k n) (v : W k n),
        symplecticAction F₂ Q (ι g) (C v) = C (symplecticAction k n g v)) ∧
      Function.Injective ι ∧ ι.range < ⊤ := by
  obtain ⟨ι, hact, hinj, hproper⟩ := residue_symplectic_strict F n ψ hψ he hn hf
  exact ⟨ι, fun g v ↦ hact g v, hinj, hproper⟩

end UnramifiedSymplecticStrictSource

-- 68-page monograph, §§7.1–7.2 (pp. 22–23).
namespace UnramifiedCliffordLabelsSource
open Char2Theta.Dyadic.Unramified
open scoped Char2Theta.Dyadic.BorelTopology

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  (he : ramificationIndex (Integers F) = 1) (hn : 0 < n) (hf : 1 < residueDegree F)
local notation "k" => Residue F
local notation "Q" => n * residueDegree F
local notation "G₀" => latticeWeilImage F n ψ hψ
local notation "J" => cliffordEmbedding F n ψ hψ he hn
local notation "C" => residueLabelCoordinates F n ψ hψ he
local notation "πQ" => QuotientGroup.mk' (cliffordScalars Q)
local notation "L" => MonoidHom.comp (projectiveSymplectic Q) πQ

example : Function.Injective J ∧ ((J).range : Set (Clifford Q)).Finite ∧
    ∀ g : G₀, (J g).val.val = LinearMap.toMatrixAlgEquiv'
      (((coordinates F n ψ hψ he).2.conjAlgEquiv ℂ) g.val.val) :=
  cliffordEmbedding_spec F n ψ hψ he hn

example : ∃ ι : K k n →* K F₂ Q, ActsOnResidueLabels F n ψ hψ he ι ∧
    (∀ g : G₀, projectiveSymplectic Q (QuotientGroup.mk (J g)) =
      ι (reduction F n ψ hψ he g)) ∧ ((L).comp J).range = ι.range ∧
    ∀ s : K F₂ Q, s ∈ ι.range ↔ ∀ (a : k) (v : W k n),
      (C).symm (symplecticAction F₂ Q s (C (a • v))) =
        a • (C).symm (symplecticAction F₂ Q s (C v)) := by
  obtain ⟨ι, hact, _, _⟩ := residue_symplectic_strict F n ψ hψ he hn hf
  exact ⟨ι, hact, projectiveSymplectic_cliffordEmbedding F n ψ hψ he hn ι hact,
    cliffordEmbedding_label_range F n ψ hψ he hn ι hact,
    mem_residue_label_range_iff F n ψ hψ he ι hact⟩

example : ∃ (ι : K k n →* K F₂ Q) (s : K F₂ Q) (U : Clifford Q),
    ActsOnResidueLabels F n ψ hψ he ι ∧ s ∉ ι.range ∧
    projectiveSymplectic Q (QuotientGroup.mk U) = s ∧
    U ∉ (J).range ∧ πQ U ∉ ((πQ).comp J).range := by
  obtain ⟨ι, hact, _, hlt⟩ := residue_symplectic_strict F n ψ hψ he hn hf
  obtain ⟨s, _, hs⟩ := SetLike.exists_of_lt hlt
  obtain ⟨U, hU⟩ := exists_clifford_lift_outside_weil F n ψ hψ he hn ι hact s hs
  exact ⟨ι, s, U, hact, hs, hU⟩

example : (J).range < ⊤ ∧ ((πQ).comp J).range < ⊤ :=
  cliffordEmbedding_ranges_lt_top F n ψ hψ he hn hf

variable (ψ₀ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring ψ₀)
  (hi : (ψ₀ 1 : ℂ) = Complex.I)

example (g : G₀) : ∃ x : Q2.G Q ψ₀ h₀, Q2.weilMatrix Q ψ₀ h₀ x = weilMatrix F n ψ hψ he g :=
  weilMatrix_mem_q2_range F n ψ hψ he hn ψ₀ h₀ hi g

set_option maxHeartbeats 1600000 in
example : ∃ b : Q2.G Q ψ₀ h₀ →* Clifford Q, Function.Injective b ∧
    (∀ x, (b x).val.val = Q2.weilMatrix Q ψ₀ h₀ x) ∧ (J).range < b.range := by
  have hQ : 0 < Q := Nat.mul_pos hn (Nat.zero_lt_one.trans hf)
  obtain ⟨b, hb, hM⟩ := Q2.exists_clifford_inclusion Q ψ₀ h₀ hQ
  exact ⟨b, hb, hM, cliffordEmbedding_range_lt_q2 F n ψ hψ he hn hf ψ₀ h₀ hi b hM⟩

end UnramifiedCliffordLabelsSource

-- 68-page monograph, §7.2 and Eq. (8.1), p. 23.
namespace RamifiedQuadraticCoefficientsSource
open Char2Theta.Dyadic.RamifiedQuadratic
open scoped Char2Theta.Dyadic.BorelTopology

local notation "Fπ" => Char2Theta.Dyadic.RamifiedQuadratic.F
local notation "Oπ" => Integers Fπ
local notation "red₂" => Ideal.Quotient.mk (rationalIdeal Oπ 2)
local notation "red₄" => Ideal.Quotient.mk (rationalIdeal Oπ 4)

example : (∀ a b : ℚ_[2], (⟨a, b⟩ : Fπ) ∈ Oπ ↔ ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1) ∧
    ∃ B : Module.Basis (Fin 2) ℤ_[2] Oπ, (B 0 : Fπ) = 1 ∧ (B 1 : Fπ) = varpi :=
  ⟨fun a b ↦ integral_basis.1 ⟨a, b⟩, integral_basis.2⟩

example : ∃ π : Uniformizer Oπ, (π.val : Fπ) = varpi ∧ π.val ^ 2 = 2 := by
  obtain ⟨π, hπ⟩ := varpi_uniformizer.2
  refine ⟨π, hπ, Subtype.ext ?_⟩
  change (π.val : Fπ) ^ 2 = 2
  rw [hπ, varpi_uniformizer.1]

example : Module.finrank ℚ_[2] Fπ = 2 ∧ ramificationIndex Oπ = 2 ∧ residueDegree Fπ = 1 :=
  local_parameters

example (a b : ℚ_[2]) :
    Algebra.trace ℚ_[2] Fπ ((algebraMap ℚ_[2] Fπ a + algebraMap ℚ_[2] Fπ b * varpi) /
      (2 * varpi)) = b := by
  rw [scaled_trace]
  change 0 + (b * 1 + 0 * 0 + 0 * 0 * 1) = b
  simp

example (x : Fπ) :
    (∀ y : Oπ, ‖Algebra.trace ℚ_[2] Fπ (x * (y : Fπ) / (2 * varpi))‖ ≤ 1) ↔ x ∈ Oπ :=
  (trace_dual_integers x).symm

example (π : Uniformizer Oπ) (hπ : (π.val : Fπ) = varpi) :
    ∃ E : R Oπ ≃+* DualNumber F₂, E (red₂ π.val) = DualNumber.eps ∧
      ∀ (a b : ℤ_[2]) (z : Oπ), (z : Fπ) = (⟨a, b⟩ : Fπ) →
        E (red₂ z) = ⟨PadicInt.toZMod a, PadicInt.toZMod b⟩ := by
  obtain ⟨E, hE⟩ := mod_two_coordinates
  refine ⟨E, ?_, hE⟩
  rw [hE 0 1 π.val hπ, map_zero, map_one]
  rfl

example (π : Uniformizer Oπ) (hπ : (π.val : Fπ) = varpi) :
    Nat.card (A Oπ) = 16 ∧ red₄ π.val ^ 2 = 2 ∧
      ∃ E : A Oπ ≃+* QuadraticAlgebra (ZMod 4) 2 0,
        ∀ (a b : ℤ_[2]) (z : Oπ), (z : Fπ) = (⟨a, b⟩ : Fπ) →
          E (red₄ z) = ⟨padicToModFour a, padicToModFour b⟩ := by
  have hs : π.val ^ 2 = 2 := by
    apply Subtype.ext
    change (π.val : Fπ) ^ 2 = 2
    rw [hπ, varpi_uniformizer.1]
  exact ⟨mod_four_coordinates.1, by rw [← map_pow, hs, map_ofNat], mod_four_coordinates.2⟩

variable (ψ₀ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring ψ₀)
local notation "χπ" => psi ψ₀
local notation "hχπ" => psi_conductor ψ₀ h₀

example (hi : (ψ₀ 1 : ℂ) = Complex.I) :
    HasConductorFour (Integers Fπ).toSubring χπ ∧ (χπ varpi : ℂ) = Complex.I ∧
    ∀ x : Fπ, χπ x = ψ₀ (Algebra.trace ℚ_[2] Fπ (x / (2 * varpi))) :=
  ⟨hχπ, hi, fun x ↦ by rw [scaled_trace]; rfl⟩

example (π : Uniformizer Oπ) (hπ : (π.val : Fπ) = varpi) :
    let binary := binaryCharacter Fπ χπ hχπ
    binary (red₂ 1) = 0 ∧ binary (red₂ π.val) = 1 ∧
      ∀ (a b : ℤ_[2]) (z : Oπ), (z : Fπ) = (⟨a, b⟩ : Fπ) →
        binary (red₂ z) = PadicInt.toZMod b := by
  let h := binary_second_coordinate ψ₀ hχπ
  exact ⟨by simpa only [map_zero] using h 1 0 1 rfl,
    by simpa only [map_one] using h 0 1 π.val hπ, h⟩

example :
    (tauL Fπ 1 χπ hχπ).asGroupHom (integralCanonicalLongRoot Fπ 1 χπ hχπ 0 1) ∈
      latticeWeilImage Fπ 1 χπ hχπ ∧
    Nat.card (latticeWeilImage Fπ 1 χπ hχπ) =
      congruenceScalarOrder Fπ * 32 * Nat.card (K (Residue Fπ) 1) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hc := (corollary_3_4_relative_orders Fπ 1 χπ hχπ (by decide)).2.2
  norm_num only [local_parameters.2.1, residueCard_eq_two_pow, local_parameters.2.2] at hc
  exact hc

example (r : ℤ_[2]) (x : Fπ) : r • x = algebraMap ℤ_[2] Fπ r * x := Algebra.smul_def r x

example (r : ℤ_[2]) (x : Oπ) : ((r • x : Oπ) : Fπ) = r • (x : Fπ) := rfl

end RamifiedQuadraticCoefficientsSource

-- 68-page monograph, §7.2, p. 23. Rank one over ℚ₂(√2).
namespace RamifiedQuadraticOperatorsSource
open Char2Theta.Dyadic.RamifiedQuadratic
open scoped Char2Theta.Dyadic.BorelTopology Matrix Classical

local notation "Fπ" => Char2Theta.Dyadic.RamifiedQuadratic.F
local notation "Oπ" => Integers Fπ
local notation "Lπ" => LocalLatticeSpace Fπ 1
local notation "Uπ" => (Module.End ℂ Lπ)ˣ
variable (χ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring χ)
local notation "ψπ" => psi χ
local notation "hπ" => psi_conductor χ h₀
local notation "τπ" => Representation.asGroupHom (tauL Fπ 1 ψπ hπ)
local notation "Dπ" => fun (t : Oπ) ↦ τπ (integralCanonicalLongRoot Fπ 1 ψπ hπ 0 t)
local notation "Hπ" => LinearMap.GeneralLinearGroup.ofLinearEquiv (normalizedLatticeFourier Fπ 1 ψπ hπ)
local notation "Wπ" => canonicalRootWeylWord (integralCanonicalLongRootHom Fπ 1 ψπ hπ 0)
  (integralCanonicalNegativeLongRootHom Fπ 1 ψπ hπ 0) 1

example (i : Fin 4) : (varpiInt : Fπ) = varpi ∧
    orderedPoint i = reduceVector Fπ 1 (fun _ ↦ ![0, varpiInt, 1, 1 + varpiInt] i) :=
  ⟨rfl, orderedPoint_spec i⟩

example (T : Module.End ℂ Lπ) (i j : Fin 4) :
    orderedMatrix T i j =
      latticeEquivFinite Fπ 1 (T (latticeDelta Fπ 1 (orderedPoint j))) (orderedPoint i) := by
  have hδ : orderedSpace (latticeDelta Fπ 1 (orderedPoint j)) = Pi.single j 1 := by
    funext k
    change latticeEquivFinite Fπ 1 (latticeDelta Fπ 1 (orderedPoint j)) (orderedPoint k) = _
    simp [latticeDelta, Pi.single_apply]
  change orderedSpace (T (orderedSpace.symm (Pi.single j 1))) i = _
  rw [← hδ, orderedSpace.symm_apply_apply]
  rfl

example (hi : (χ 1 : ℂ) = Complex.I) :
    orderedMatrix (tauL Fπ 1 ψπ hπ (integralCanonicalLongRoot Fπ 1 ψπ hπ 0 1)) =
      Matrix.diagonal ![1, 1, 1, -1] := long_one_matrix χ h₀ hi

example (hi : (χ 1 : ℂ) = Complex.I) :
    orderedMatrix (tauL Fπ 1 ψπ hπ (integralCanonicalLongRoot Fπ 1 ψπ hπ 0 varpiInt)) =
      Matrix.diagonal ![1, -1, Complex.I, -Complex.I] := long_varpi_matrix χ h₀ hi

example : orderedMatrix (normalizedLatticeFourier Fπ 1 ψπ hπ).toLinearMap =
    (2 : ℂ)⁻¹ • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1] :=
  fourier_matrix χ h₀

example (hi : (χ 1 : ℂ) = Complex.I) :
    Hπ ^ 2 = 1 ∧ Dπ 1 * Hπ * Dπ 1 * Hπ * Dπ 1 = Hπ := gate_relations χ h₀ hi

example (t : Oπ) : τπ (integralCanonicalNegativeLongRoot Fπ 1 ψπ hπ 0 t) =
    Hπ⁻¹ * Dπ (-t) * Hπ := lower_gate χ h₀ t

example (hi : (χ 1 : ℂ) = Complex.I) : integralCanonicalWeyl Fπ 1 ψπ hπ = Wπ ∧
    τπ Wπ = Hπ ∧ Hπ ∈ latticeWeilImage Fπ 1 ψπ hπ :=
  let h := canonical_weyl_gate χ h₀ hi
  ⟨h.1, h.2, Wπ, h.2⟩

example (t : Oπ) : ∃ a b : Fin 4,
    Ideal.Quotient.mk (rationalIdeal Oπ 4) t =
      Ideal.Quotient.mk (rationalIdeal Oπ 4) ((a.val : Oπ) + (b.val : Oπ) * varpiInt) ∧
    Dπ t = Dπ 1 ^ a.val * Dπ varpiInt ^ b.val := long_gate_coordinates χ h₀ t

example (hi : (χ 1 : ℂ) = Complex.I) : latticeWeilImage Fπ 1 ψπ hπ =
    Subgroup.closure ({Dπ 1, Dπ varpiInt, Hπ} : Set Uπ) := latticeWeilImage_eq_closure χ h₀ hi

end RamifiedQuadraticOperatorsSource

-- 68-page monograph, §7.2, p. 23. Congruence generators and the rank-one table.
namespace QuadraticFieldImageTableSource
open Char2Theta.Dyadic.RamifiedQuadratic Char2Theta.Dyadic.QuadraticFieldImageTable
open scoped Char2Theta.Dyadic.BorelTopology Matrix

local notation "Fπ" => Char2Theta.Dyadic.RamifiedQuadratic.F
local notation "επ" => Ideal.Quotient.mk (rationalIdeal (Integers Fπ) 2) varpiInt
local notation "Jπ" => residueIdealLayer Fπ (ramificationIndex (Integers Fπ) / 2)
local notation "Uπ" => (Module.End ℂ (LocalLatticeSpace Fπ 1))ˣ
variable (χ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring χ)
local notation "ψπ" => psi χ
local notation "hπ" => psi_conductor χ h₀
local notation "Pπ" => latticeWeilLevelTwoOperators Fπ 1 ψπ hπ
local notation "Sπ" => latticeScalar Fπ 1 (-1)
local notation "Xπ" => latticePauliX Fπ 1 ψπ hπ (fun _ ↦ επ)
local notation "Zπ" => latticePauliZ Fπ 1 ψπ hπ (fun _ ↦ επ)
local notation "Gπ" => latticeWeilImage Fπ 1 ψπ hπ

example : Jπ = Ideal.span {επ} ∧ Nat.card Jπ = 2 ∧ επ ≠ 0 := epsilon_layer

example : Pπ = Subgroup.closure ({Sπ, Xπ, Zπ} : Set Uπ) := levelTwo_generators χ h₀

example : Commute Sπ Xπ ∧ Commute Sπ Zπ ∧ Commute Xπ Zπ ∧
    Sπ ^ 2 = 1 ∧ Xπ ^ 2 = 1 ∧ Zπ ^ 2 = 1 := generator_relations χ h₀

example : ∃ c : Pπ ≃* Multiplicative (Fin 3 → ZMod 2), ∀ b : Fin 3 → ZMod 2,
    (c.symm (.ofAdd b)).val = Sπ ^ (b 0).val * Xπ ^ (b 1).val * Zπ ^ (b 2).val :=
  levelTwo_coordinates χ h₀

example : generatorWord χ h₀ ![1, 0, 0] = Sπ ∧
    generatorWord χ h₀ ![0, 1, 0] = Xπ ∧ generatorWord χ h₀ ![0, 0, 1] = Zπ := by
  have hOne : (1 : ZMod 2).val = 1 := rfl
  simp [generatorWord, epsilon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hOne]

variable (E : Type*) [NormedField E] [NormedAlgebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E]
  (η : AddChar E ℂˣ) (hη : HasConductorFour (Integers E).toSubring η)
local notation "Gᵤ" => latticeWeilImage E 1 η hη
variable (he : ramificationIndex (Integers E) = 1) (hf : residueDegree E = 2)

example :
    let r := ramificationIndex (Integers E)
    let q := residueCard E
    let s := q * (q ^ 2 - 1)
    let m := congruenceScalarOrder E
    (Module.finrank ℂ (LocalLatticeSpace E 1), Nat.card (levelFourExtension E 1 η hη),
      Nat.card Gᵤ, Nat.card (Subgroup.center Gᵤ)) =
      (q ^ r, 2 * q ^ ((2 * r - 1) * 3) * s,
        m * q ^ (2 * ((r + 1) / 2) + (r - 1) * 3) * s, m) := rankOne_row_formula E η hη

example : (Module.finrank ℂ (LocalLatticeSpace ℚ_[2] 1), Nat.card (levelFourExtension ℚ_[2] 1 χ h₀),
    Nat.card (latticeWeilImage ℚ_[2] 1 χ h₀), Nat.card (Subgroup.center (latticeWeilImage ℚ_[2] 1 χ h₀))) =
    (2, 96, 96, 4) := q2_row χ h₀

example : (Module.finrank ℂ (LocalLatticeSpace E 1), Nat.card (levelFourExtension E 1 η hη),
    Nat.card Gᵤ, Nat.card (Subgroup.center Gᵤ)) = (4, 7680, 3840, 4) := unramified_row E η hη he hf

example : (Module.finrank ℂ (LocalLatticeSpace Fπ 1), Nat.card (levelFourExtension Fπ 1 ψπ hπ),
    Nat.card Gπ, Nat.card (Subgroup.center Gπ)) = (4, 6144, 384, 2) := ramified_row χ h₀

example : IsEmpty (levelFourExtension E 1 η hη ≃* levelFourExtension Fπ 1 ψπ hπ) ∧
    IsEmpty (Gᵤ ≃* Gπ) ∧ IsEmpty (Subgroup.center Gᵤ ≃* Subgroup.center Gπ) :=
  quadratic_nonisomorphisms E η hη χ h₀ he hf

end QuadraticFieldImageTableSource

-- 68-page monograph, §6.3, pp. 21–22. Central characters of the restriction in Theorem 6.5.
namespace RamifiedEigenspaceLabelsSource
open Char2Theta.Dyadic.RamifiedLabels
open scoped Classical
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "O" => Integers F
local notation "e₀" => ramificationIndex O
local notation "m₀" => e₀ / 2
local notation "h₀" => e₀ - m₀
local notation "J₀" => residueIdealLayer F m₀
local notation "B₀" => residueIdealLayer F h₀
local notation "S₀" => O ⧸ (IsLocalRing.maximalIdeal O) ^ m₀
local notation "q₂" => Ideal.Quotient.mk (rationalIdeal O 2)
local notation "qₘ" => Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ m₀)
local notation "λ₂" => binaryCharacter F ψ hψ
local notation "χₗ" => labelChar F n ψ hψ
local notation "Vₗ" => V F n ψ hψ
local notation "D₀" => displacement F n ψ hψ
local notation "ι₀" => layerCoordinates F n

example (a : R O) :
    ((∀ b ∈ B₀, λ₂ (a * b) = 0) ↔ a ∈ J₀) ∧
    ((∀ b ∈ J₀, λ₂ (a * b) = 0) ↔ a ∈ B₀) := mutual_annihilators F ψ hψ a

example (z t : W B₀ n) :
    D₀ (ι₀ (z + t)) = D₀ (ι₀ z) * D₀ (ι₀ t) ∧
    Function.Injective (fun w ↦ D₀ (ι₀ w)) ∧
    D₀ (ι₀ z) ∈ pauliJ F n ψ hψ ∧ ∀ g ∈ pauliJ F n ψ hψ, Commute (D₀ (ι₀ z)) g :=
  let res := layer_displacement F n ψ hψ
  ⟨res.1 z t, res.2.1, res.2.2 z⟩

private noncomputable def scaled (π : Uniformizer O) (x : O) : B₀ :=
  ⟨q₂ π.val ^ h₀ * q₂ x, by
    rw [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _⟩

example (π : Uniformizer O) (a w : W O n) :
    χₗ (qₘ ∘ a.1, qₘ ∘ a.2) (scaled F π ∘ w.1, scaled F π ∘ w.2) =
      sign (λ₂ (q₂ π.val ^ h₀ *
        (dotProduct (q₂ ∘ a.1) (q₂ ∘ w.1) + dotProduct (q₂ ∘ a.2) (q₂ ∘ w.2)))) := by
  rw [labelChar_of_lift]
  change sign (λ₂ (dotProduct _ ((q₂ π.val ^ h₀) • (q₂ ∘ w.1)) +
    dotProduct _ ((q₂ π.val ^ h₀) • (q₂ ∘ w.2)))) = _
  rw [dotProduct_smul, dotProduct_smul, mul_add]
  rfl

example (l : W S₀ n) (v : LocalLatticeSpace F n) :
    v ∈ Vₗ l ↔ ∀ z : W B₀ n,
      (latticePauliZ F n ψ hψ (fun i ↦ (z.1 i).val) *
       latticePauliX F n ψ hψ (fun i ↦ (z.2 i).val)).val v = χₗ l z • v := by
  simp only [V, weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    displacement, layerCoordinates]

example (c : Fin n → B₀) :
    D₀ (ι₀ (c, 0)) = latticePauliZ F n ψ hψ (fun i ↦ (c i).val) ∧
    D₀ (ι₀ (0, c)) = latticePauliX F n ψ hψ (fun i ↦ (c i).val) := by
  change _ * latticePauliX F n ψ hψ 0 = _ ∧ latticePauliZ F n ψ hψ 0 * _ = _
  rw [latticePauliX_zero, latticePauliZ_zero, mul_one, one_mul]
  exact ⟨rfl, rfl⟩

example : Nat.card (W S₀ n) = residueCard F ^ (2 * n * m₀) := label_count F n

example : Function.Bijective (χₗ : W S₀ n → AddChar (W B₀ n) ℂ) :=
  labelChar_bijective F n ψ hψ

example (l : W S₀ n) : Module.finrank ℂ (Vₗ l) = residueCard F ^ (n * (e₀ % 2)) := by
  rw [weight_finrank, show h₀ - m₀ = e₀ % 2 by omega]

example (l : W S₀ n) : Vₗ l ≠ ⊥ := weight_ne_bot F n ψ hψ l

example : DirectSum.IsInternal Vₗ := weights_internal F n ψ hψ

end RamifiedEigenspaceLabelsSource

-- §6.3, p. 22, equation (6.7).
namespace RamifiedInertiaTransportSource
open Char2Theta.Dyadic.RamifiedLabels
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
local notation "O" => Integers F
local notation "G" => metaplecticK F n ψ hψ
local notation "τ" => tauL F n ψ hψ
local notation "p" => metaplecticIntegralProjection F n ψ hψ
local notation "red" => Ideal.Quotient.mk (rationalIdeal O 2)
local notation "proj" => Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ m F)
local notation "E" => V F n ψ hψ

private noncomputable def zx (z : W O n) :=
  latticePauliZ F n ψ hψ (red ∘ z.1) * latticePauliX F n ψ hψ (red ∘ z.2)

example (g : G) (z : W O n) :
    let y := symplecticAction O n (p g) z
    (τ).asGroupHom g * zx F n ψ hψ z * ((τ).asGroupHom g)⁻¹ =
      latticeScalar F n (ψ ((dotProduct z.1 z.2 - dotProduct y.1 y.2 : O) : F)) *
        zx F n ψ hψ y :=
  displacement_conjugate F n ψ hψ g z

example (π : Uniformizer O) :
    (∀ x y : B F, x.val * y.val = 0) ∧ ∃ δ : O, 2 * δ = (π.val ^ h F) ^ 2 :=
  layer_square F π

example (k : K O n) (w : W O n) :
    let d := diagonals F n k
    red (Q₀ F n (symplecticAction O n k w) - Q₀ F n w) =
      red (dotProduct d.1 (fun i ↦ w.1 i ^ 2) + dotProduct d.2 (fun i ↦ w.2 i ^ 2)) :=
  mixed_vanish F n k w

example (π : Uniformizer O) (δ : O) (hd : 2 * δ = (π.val ^ h F) ^ 2)
    (k : K O n) (w : W O n) :
    let z := π.val ^ h F • w
    let t := linearPhase F n ψ hψ δ k
    (ψ ((Q₀ F n z - Q₀ F n (symplecticAction O n k z) : O) : F) : ℂ) =
      sign (binaryCharacter F ψ hψ
        (dotProduct t.1 (red ∘ w.1) + dotProduct t.2 (red ∘ w.2))) :=
  phase_sign F n ψ hψ π δ hd k w

example (π : Uniformizer O) (δ : O) (hd : 2 * δ = (π.val ^ h F) ^ 2)
    (g : G) (a b : W O n) :
    (E (proj ∘ a.1, proj ∘ a.2)).map (τ g) = E (proj ∘ b.1, proj ∘ b.2) ↔
      scaled F n π (Matrix.toLin (symplecticBasis O n) (symplecticBasis O n) (p g).val.transpose b - a) = linearPhase F n ψ hψ δ (p g) :=
  transport_iff F n ψ hψ π δ hd g a b

example (g : G) (l : W (S F) n) :
    (E l).map (τ g) = E (transportLabel F n ψ hψ g l) :=
  transport_spec F n ψ hψ g l

example (π : Uniformizer O) (δ : O) (hd : 2 * δ = (π.val ^ h F) ^ 2)
    (g : G) (a : W O n) :
    g ∈ inertiaSubgroup F n ψ hψ (proj ∘ a.1, proj ∘ a.2) ↔
      scaled F n π (Matrix.toLin (symplecticBasis O n) (symplecticBasis O n) (p g).val.transpose a - a) = linearPhase F n ψ hψ δ (p g) :=
  mem_inertia_iff F n ψ hψ π δ hd g a

example (l l' : W (S F) n) :
    ∃ g : G, transportLabel F n ψ hψ g l = l' :=
  transport_transitive F n ψ hψ l l'

example (l : W (S F) n) :
    (inertiaSubgroup F n ψ hψ l).index = residueCard F ^ (2 * n * (ramificationIndex O / 2)) :=
  inertia_index F n ψ hψ l

end RamifiedInertiaTransportSource

-- §6.3, Theorem 6.5 and the labelled constituents on pp. 21–22.
namespace RamifiedConstituentsSource
open scoped Classical
open Char2Theta.Dyadic.RamifiedLabels
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
local notation "N₂" => Subgroup.subgroupOf (metaplecticKlevel F n ψ hψ 2) (metaplecticK F n ψ hψ)
local notation "ρ₂" => MonoidHom.comp (tauL F n ψ hψ) (Subgroup.subtype N₂)
local notation "E" => V F n ψ hψ

example (hn : 0 < n) (l : W (S F) n) :
    ∃ U : Subrepresentation ρ₂, U.toSubmodule = E l :=
  weight_stable F n ψ hψ hn l

example (hn : 0 < n) (l : W (S F) n) (U : Subrepresentation ρ₂)
    (hU : U.toSubmodule = E l) : IsSimpleOrder (Subrepresentation U.toRepresentation) :=
  weight_irreducible F n ψ hψ hn l U hU

example (hn : 0 < n) {l k : W (S F) n} (hne : l ≠ k) (U T : Subrepresentation ρ₂)
    (hU : U.toSubmodule = E l) (hT : T.toSubmodule = E k) :
    IsEmpty (U.toRepresentation.Equiv T.toRepresentation) :=
  weights_inequivalent F n ψ hψ hn hne U T hU hT

example (hn : 0 < n) :
    ∃ U : W (S F) n → Subrepresentation ρ₂,
      (∀ l, (U l).toSubmodule = E l) ∧
      DirectSum.IsInternal (fun l ↦ (U l).toSubmodule) ∧
      (∀ l, IsSimpleOrder (Subrepresentation (U l).toRepresentation)) ∧
      Pairwise (fun l k ↦ IsEmpty ((U l).toRepresentation.Equiv (U k).toRepresentation)) :=
  weight_constituents F n ψ hψ hn

end RamifiedConstituentsSource

import Char2Theta.Section3.RamifiedEigenspaceLabels
import Char2Theta.Section3.Multiplicity

/-!
# §6.3 模二限制的具体不可约分量

将中心位移的共同特征空间视为原格表示的子表示。向已知的不可约块投影，
用维数判定不可约性，再用各块的中心特征区分同构类。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.RamifiedLabels
open scoped Classical

/-- A nonzero subrepresentation of one block's dimension maps isomorphically to a block. -/
theorem irreducible_of_block_dimension {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ G M} {c d : ℕ} (blocks : HasMultiplicityFreeBlocks ρ c d)
    (U : Subrepresentation ρ) (hd : Module.finrank ℂ U.toSubmodule = d) (pos : 0 < d) :
    U.toRepresentation.IsIrreducible := by
  classical
  obtain ⟨σ, B, act, irr, _⟩ := blocks
  have hpos : 0 < Module.finrank ℂ U.toSubmodule := hd.symm ▸ pos
  letI := Module.finite_of_finrank_pos hpos
  letI := Module.finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : U.toSubmodule)
  obtain ⟨i, hi⟩ : ∃ i, B v.val i ≠ 0 := by
    by_contra! h
    exact hv (Subtype.ext (B.injective ((funext h).trans (map_zero B).symm)))
  let p : U.toRepresentation.IntertwiningMap (σ i) :=
    { toLinearMap := ((LinearMap.proj i).comp B.toLinearMap).comp U.toSubmodule.subtype
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ act g x.val i }
  letI := irr i
  let e := Representation.IntertwiningMap.equivLinearMapAsModule U.toRepresentation (σ i)
  have hp : p ≠ 0 := fun hz ↦ hi (congrArg (fun f : U.toRepresentation.IntertwiningMap (σ i) ↦
    f v) hz)
  have onto' : Function.Surjective (e p) :=
    LinearMap.surjective_of_ne_zero (show e p ≠ 0 from (map_ne_zero_iff e e.injective).mpr hp)
  have onto : Function.Surjective p.toLinearMap := onto'
  have dim : Module.finrank ℂ U.toSubmodule = Module.finrank ℂ (Fin d → ℂ) := by
    simpa [Module.finrank_pi_fintype] using hd
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := p.toLinearMap) dim).mpr onto
  exact (Representation.irreducible_iff_isSimpleModule_asModule U.toRepresentation).mpr
    (((e p).isSimpleModule_iff_of_bijective ⟨inj, onto⟩).mpr
      ((Representation.irreducible_iff_isSimpleModule_asModule (σ i)).mp (irr i)))

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
local notation "N" => levelTwoInK F n ψ hψ
local notation "τ" => tauL F n ψ hψ

-- Naming the restriction and its projections keeps the exported signatures small.
/-- The lattice action restricted along the original level-two inclusion. -/
abbrev levelTwoAction : Representation ℂ (N) (LocalLatticeSpace F n) :=
  (τ).comp (N).subtype

/-- Subrepresentations of the actual restriction. -/
abbrev LevelTwoBlock := Subrepresentation (levelTwoAction F n ψ hψ)

/-- Simplicity of the action on a concrete level-two submodule. -/
abbrev IsIrreducibleBlock (U : LevelTwoBlock F n ψ hψ) : Prop :=
  IsSimpleOrder (Subrepresentation U.toRepresentation)

/-- Absence of a linear equivalence commuting with the level-two action. -/
abbrev InequivalentBlocks (U T : LevelTwoBlock F n ψ hψ) : Prop :=
  IsEmpty (U.toRepresentation.Equiv T.toRepresentation)

/-- Underlying subspace of the original lattice model. -/
abbrev blockSpace (U : LevelTwoBlock F n ψ hψ) := U.toSubmodule

local notation "E" => V F n ψ hψ

/-- Centrality in the actual level-two image preserves every joint eigenspace. -/
theorem weight_stable (hn : 0 < n) (l : W (S F) n) :
    ∃ U : LevelTwoBlock F n ψ hψ, blockSpace F n ψ hψ U = E l := by
  refine ⟨⟨E l, ?_⟩, rfl⟩
  intro g x hx
  have hg : (τ).asGroupHom g.val ∈ pauliJ F n ψ hψ :=
    (congrArg (fun P ↦ (τ).asGroupHom g.val ∈ P)
      (metaplecticLevelTwo_tauL_image F n ψ hψ hn)).mp ⟨g.val, g.property, rfl⟩
  change x ∈ E l at hx
  change τ g.val x ∈ E l
  simp only [V, weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hx ⊢
  intro z
  have hc := ((layer_displacement F n ψ hψ).2.2 z).2 _ hg
  exact (congrArg (fun T : (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦ T.val x) hc.eq).trans
    ((congrArg (fun v ↦ τ g.val v) (hx z)).trans (map_smul (τ g.val) _ _))

/-- Each joint eigenspace has the dimension of one irreducible summand in Theorem 6.5. -/
theorem weight_irreducible (hn : 0 < n) (l : W (S F) n)
    (U : LevelTwoBlock F n ψ hψ) (hU : blockSpace F n ψ hψ U = E l) :
    IsIrreducibleBlock F n ψ hψ U := by
  have dim := (congrArg
    (fun X : Submodule ℂ (LocalLatticeSpace F n) ↦ Module.finrank ℂ X) hU).trans
      (weight_finrank F n ψ hψ l)
  have he : h F - m F = ramificationIndex (Integers F) % 2 := by unfold h m; omega
  rw [he] at dim
  exact irreducible_of_block_dimension (G := ↥N) (M := ↥(LocalLatticeSpace F n))
    (ρ := levelTwoAction F n ψ hψ) (theorem_3_5 F n ψ hψ hn) U dim (pow_pos (residueCard_pos F) _)

/-- An equivalence intertwines the central displacements and therefore identifies the labels. -/
theorem weights_inequivalent (hn : 0 < n) {l k : W (S F) n} (hne : l ≠ k)
    (U T : LevelTwoBlock F n ψ hψ) (hU : blockSpace F n ψ hψ U = E l)
    (hT : blockSpace F n ψ hψ T = E k) :
    InequivalentBlocks F n ψ hψ U T := by
  have separate {H M : Type _} [Group H] [AddCommGroup M] [Module ℂ M]
      (ρ : Representation ℂ H M) (A C : Subrepresentation ρ) (ne : A.toSubmodule ≠ ⊥)
      (e : A.toRepresentation.Equiv C.toRepresentation) (g : H) (a b : ℂ)
      (ha : ∀ x ∈ A.toSubmodule, ρ g x = a • x)
      (hb : ∀ y ∈ C.toSubmodule, ρ g y = b • y) : a = b := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    let v : A.toSubmodule := ⟨x, hx⟩
    have hv : e v ≠ 0 := fun he ↦ hx0 (congrArg Subtype.val
      (e.injective (he.trans (map_zero e).symm)))
    have h₁ : A.toRepresentation g v = a • v := Subtype.ext (ha _ hx)
    have h₂ : C.toRepresentation g (e v) = b • e v := Subtype.ext (hb _ (e v).property)
    apply smul_left_injective ℂ hv
    exact (map_smul e a v).symm.trans ((congrArg e h₁.symm).trans
      ((e.toIntertwiningMap.isIntertwining _ _ g v).trans h₂))
  refine ⟨fun e ↦ hne ((labelChar_bijective F n ψ hψ).injective (AddChar.ext _ _ ?_))⟩
  intro z
  let d := displacement F n ψ hψ (layerCoordinates F n z)
  have hd : d ∈ (N).map (τ).asGroupHom :=
    (congrArg (fun P ↦ d ∈ P) (metaplecticLevelTwo_tauL_image F n ψ hψ hn)).mpr
      (((layer_displacement F n ψ hψ).2.2 z).1)
  obtain ⟨g, hg, hgd⟩ := hd
  have eig (i : W (S F) n) (x : LocalLatticeSpace F n) (hx : x ∈ E i) :
      τ g x = labelChar F n ψ hψ i z • x := by
    simp only [V, weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hx
    exact (congrArg (fun D : (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦ D.val x)
      hgd).trans (hx z)
  exact separate (H := ↥N) (M := ↥(LocalLatticeSpace F n))
    (levelTwoAction F n ψ hψ) U T (fun hb ↦ weight_ne_bot F n ψ hψ l (hU.symm.trans hb))
    e ⟨g, hg⟩ _ _ (fun x hx ↦ eig l x ((congrArg (fun P ↦ x ∈ P) hU).mp hx))
      (fun x hx ↦ eig k x ((congrArg (fun P ↦ x ∈ P) hT).mp hx))

/-- Theorem 6.5 in the original lattice space with the labels of §6.3. -/
theorem weight_constituents (hn : 0 < n) :
    ∃ U : W (S F) n → LevelTwoBlock F n ψ hψ,
      (∀ l, blockSpace F n ψ hψ (U l) = E l) ∧
      DirectSum.IsInternal (fun l ↦ blockSpace F n ψ hψ (U l)) ∧
      (∀ l, IsIrreducibleBlock F n ψ hψ (U l)) ∧
      Pairwise (fun l k ↦ InequivalentBlocks F n ψ hψ (U l) (U k)) := by
  choose U hU using weight_stable F n ψ hψ hn
  refine ⟨U, hU, ?_, fun l ↦ weight_irreducible F n ψ hψ hn l (U l) (hU l),
    fun l k hne ↦ weights_inequivalent F n ψ hψ hn hne (U l) (U k) (hU l) (hU k)⟩
  exact (congrArg DirectSum.IsInternal (funext hU)).mpr (weights_internal F n ψ hψ)

end Char2Theta.Dyadic.RamifiedLabels

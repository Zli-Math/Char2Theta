import Char2Theta
import Lean.Util.CollectAxioms

/-!
Independent semantic checks for the metaplectic-derived addition.
These do not assert surjectivity or a two-element kernel for the derived subgroup.
-/

namespace IndependentMetaplecticReview
open Char2Theta Char2Theta.Dyadic
noncomputable section

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The lower convention has the negative polar map, including the central coordinate. -/
theorem lower_action (Q : QuadraticForm F (Fin n → F)) (h : LocalHeisenberg F n) :
    heisenbergSymplecticAction F n
        (localIntertwinerProjection F n ψ hψ (localIntertwinerLower F n ψ hψ Q)) h =
      ⟨(h.label.1, h.label.2 - quadraticPolarMap F n Q h.label.1), h.central⟩ := by
  change heisenbergSymplecticAction F n
    ((symplecticWeyl F n)⁻¹ * symplecticQuadraticShear F n Q * symplecticWeyl F n) h = _
  simp only [map_mul, map_inv, MulAut.mul_apply, MulAut.inv_apply,
    heisenbergSymplecticAction_weyl, heisenbergSymplecticAction_quadraticShear]
  apply BilinearExtension.ext
  · simp [heisenbergWeyl, heisenbergQuadraticShear, sub_eq_add_neg]
  · rfl

/-- Long-root phases retain the same integral-root operator on the original test space. -/
theorem derived_long_root (i : Fin n) (t : Integers F)
    (f : SchwartzBruhat (Fin n → F)) :
    (derivedIntertwinerOperator F n ψ hψ (derivedIntertwinerUpper F n ψ hψ
        (Multiplicative.ofAdd ((t : F) • QuadraticMap.proj i i))) :
      LocalL2 F n →L[ℂ] LocalL2 F n) (schwartzToL2 (latticeFourierHaar F n) f) =
        schwartzToL2 (latticeFourierHaar F n) (longRootOperator F n ψ hψ i t f) := by
  exact quadraticPhaseL2_longRoot F n ψ hψ i t f

/-- The short-root factor two survives the embedding into the derived subgroup. -/
theorem derived_short_root (i j : Fin n) (t : Integers F)
    (f : SchwartzBruhat (Fin n → F)) :
    (derivedIntertwinerOperator F n ψ hψ (derivedIntertwinerUpper F n ψ hψ
        (Multiplicative.ofAdd ((2 * (t : F)) • QuadraticMap.proj i j))) :
      LocalL2 F n →L[ℂ] LocalL2 F n) (schwartzToL2 (latticeFourierHaar F n) f) =
        schwartzToL2 (latticeFourierHaar F n) (shortRootOperator F n ψ hψ i j t f) := by
  exact quadraticPhaseL2_shortRoot F n ψ hψ i j t f

/-- A specific ambient-kernel scalar has order four, ruling out a two-element ambient kernel. -/
def scalarI : unitary ℂ := ⟨Complex.I, by simp [Unitary.mem_iff]⟩

theorem ambient_has_nontwo_torsion :
    ∃ a : LocalIntertwiner F n ψ hψ,
      localIntertwinerProjection F n ψ hψ a = 1 ∧ a ^ 2 ≠ 1 := by
  refine ⟨localIntertwinerScalar F n ψ hψ scalarI, by simp, ?_⟩
  intro h
  have hi : scalarI ^ 2 = 1 := localIntertwinerScalar_injective F n ψ hψ (by
    simpa only [map_pow, map_one] using h)
  have hv := congrArg (fun c : unitary ℂ ↦ (c : ℂ)) hi
  norm_num [scalarI, pow_two] at hv

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin 0 → F)] [BorelSpace (Fin 0 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The admitted zero-dimensional case gives the identity root word. -/
theorem zero_rank_weyl : derivedIntertwinerWeyl F 0 ψ hψ = 1 := by
  have hq : standardLocalQuadraticForm F 0 = 0 := by
    ext x
    simp
  apply Subtype.ext
  change localIntertwinerUpper F 0 ψ hψ (standardLocalQuadraticForm F 0) *
      localIntertwinerLower F 0 ψ hψ (standardLocalQuadraticForm F 0) *
      localIntertwinerUpper F 0 ψ hψ (standardLocalQuadraticForm F 0) = 1
  simp [hq, localIntertwinerLower]

end
end IndependentMetaplecticReview

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    if (`IndependentMetaplecticReview).isPrefixOf name then
      count := count + 1
      for ax in ← Lean.collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom in independent check {name}: {ax}"
  logInfo m!"Independent checks: audited {count} declarations; standard axioms only."

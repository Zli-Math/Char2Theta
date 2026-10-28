import Char2Theta

open Char2Theta Char2Theta.Dyadic

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

-- Integral long- and short-root phases are the original operators on actual test functions.
example (i : Fin n) (t : Integers F) (f : SchwartzBruhat (Fin n → F)) :
    (derivedIntertwinerOperator F n ψ hψ (derivedIntertwinerUpper F n ψ hψ
        (Multiplicative.ofAdd ((t : F) • QuadraticMap.proj i i))) :
      LocalL2 F n →L[ℂ] LocalL2 F n) (schwartzToL2 (latticeFourierHaar F n) f) =
    schwartzToL2 (latticeFourierHaar F n) (longRootOperator F n ψ hψ i t f) := by
  exact quadraticPhaseL2_longRoot F n ψ hψ i t f

example (i j : Fin n) (t : Integers F) (f : SchwartzBruhat (Fin n → F)) :
    (derivedIntertwinerOperator F n ψ hψ (derivedIntertwinerUpper F n ψ hψ
        (Multiplicative.ofAdd ((2 * (t : F)) • QuadraticMap.proj i j))) :
      LocalL2 F n →L[ℂ] LocalL2 F n) (schwartzToL2 (latticeFourierHaar F n) f) =
    schwartzToL2 (latticeFourierHaar F n) (shortRootOperator F n ψ hψ i j t f) := by
  exact quadraticPhaseL2_shortRoot F n ψ hψ i j t f

-- Parameters are additive in the actual derived subgroup, including degenerate forms.
example (Q : QuadraticForm F (Fin n → F)) (t s : F) :
    derivedIntertwinerUpper F n ψ hψ (Multiplicative.ofAdd ((t + s) • Q)) =
      derivedIntertwinerUpper F n ψ hψ (Multiplicative.ofAdd (t • Q)) *
        derivedIntertwinerUpper F n ψ hψ (Multiplicative.ofAdd (s • Q)) := by
  simpa only [← ofAdd_add, ← add_smul] using
    (derivedIntertwinerUpper F n ψ hψ).map_mul
      (Multiplicative.ofAdd (t • Q)) (Multiplicative.ofAdd (s • Q))

-- A concrete order-four scalar in the ambient kernel prevents confusing it with a double cover.
private def imaginaryUnit : unitary ℂ := ⟨Complex.I, by constructor <;> simp⟩

example : ∃ a : LocalIntertwiner F n ψ hψ,
    localIntertwinerProjection F n ψ hψ a = 1 ∧ a ^ 2 ≠ 1 := by
  refine ⟨localIntertwinerScalar F n ψ hψ imaginaryUnit,
    localIntertwinerScalar_projection F n ψ hψ _, ?_⟩
  intro h
  have he : imaginaryUnit ^ 2 = 1 := localIntertwinerScalar_injective F n ψ hψ (by
    simpa only [map_pow, map_one] using h)
  have hc := congrArg (fun a : unitary ℂ ↦ (a : ℂ)) he
  norm_num [imaginaryUnit] at hc

-- The Fourier matrix has the original sign in every rank, including zero.
example (v : W F n) :
    symplecticAction F n (derivedIntertwinerProjection F n ψ hψ
      (derivedIntertwinerWeyl F n ψ hψ)) v = (v.2, -v.1) := by
  rw [derivedIntertwinerWeyl_projection, symplecticWeyl_action]

#print axioms Char2Theta.Dyadic.localIntertwinerGroup
#print axioms Char2Theta.Dyadic.localIntertwinerScalar_injective
#print axioms Char2Theta.Dyadic.localIntertwinerUpper_mem_derived
#print axioms Char2Theta.Dyadic.derivedIntertwinerWeyl_operator
end

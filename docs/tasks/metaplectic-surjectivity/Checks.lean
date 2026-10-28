import Char2Theta

open Char2Theta Char2Theta.Dyadic
noncomputable section

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

-- Every original symplectic matrix has an actual derived L² intertwiner for its full action.
example (g : K F n) : ∃ a : localIntertwinerDerived F n ψ hψ,
    derivedIntertwinerProjection F n ψ hψ a = g ∧
    ∀ (h : LocalHeisenberg F n) (u : LocalL2 F n),
      (derivedIntertwinerOperator F n ψ hψ a : LocalL2 F n →L[ℂ] LocalL2 F n)
          (localSchrodingerL2 F n ψ hψ h u) =
        localSchrodingerL2 F n ψ hψ (heisenbergSymplecticAction F n g h)
          ((derivedIntertwinerOperator F n ψ hψ a : LocalL2 F n →L[ℂ] LocalL2 F n) u) := by
  have hs : ∃ a : localIntertwinerDerived F n ψ hψ,
      derivedIntertwinerProjection F n ψ hψ a = g :=
    derivedIntertwinerProjection_surjective F n ψ hψ g
  obtain ⟨a, ha⟩ := hs
  refine ⟨a, ha, ?_⟩
  intro h u
  subst g
  exact localIntertwiner_covariance F n ψ hψ a.val h u

-- The commutator factor is 2 with the original no-half cocycle, not a rescaled pairing.
example (h k : LocalHeisenberg F n) :
    localSchrodingerL2Unitary F n ψ hψ (h * k * h⁻¹ * k⁻¹) = 1 ↔
      ψ (2 * pairing h.label k.label) = 1 := by
  rw [BilinearExtension.commutator]
  have he : pairing h.label k.label - pairing k.label h.label =
      2 * pairing h.label k.label := by rw [pairing_skew]; ring
  change localSchrodingerL2Unitary F n ψ hψ
    (BilinearExtension.ofCenter (pairing h.label k.label - pairing k.label h.label)) = 1 ↔ _
  rw [he]
  exact localSchrodingerL2Unitary_center_eq_one_iff F ψ hψ n _

-- Ambient kernel contains order-four scalars: it must not be mistaken for the derived kernel.
private def imaginaryUnit : unitary ℂ := ⟨Complex.I, by constructor <;> simp⟩
example : ∃ u : localSchrodingerCommutant F ψ hψ n, u ^ 2 ≠ 1 := by
  let a : (localIntertwinerProjection F n ψ hψ).ker :=
    ⟨localIntertwinerScalar F n ψ hψ imaginaryUnit, by simp⟩
  refine ⟨localIntertwinerKernelEquivCommutant F ψ hψ n a, ?_⟩
  intro h
  have ha : a ^ 2 = 1 := (localIntertwinerKernelEquivCommutant F ψ hψ n).injective (by
    simpa only [map_pow, map_one] using h)
  have he := congrArg Subtype.val ha
  change (localIntertwinerScalar F n ψ hψ imaginaryUnit) ^ 2 = 1 at he
  have hs : imaginaryUnit ^ 2 = 1 := localIntertwinerScalar_injective F n ψ hψ (by
    simpa only [map_pow, map_one] using he)
  have hc := congrArg (fun z : unitary ℂ ↦ (z : ℂ)) hs
  norm_num [imaginaryUnit] at hc

-- The first-isomorphism equivalence preserves the same symplectic action on every label.
example (a : localIntertwinerDerived F n ψ hψ) (v : W F n) :
    symplecticAction F n (derivedIntertwinerQuotientEquiv F ψ hψ n (QuotientGroup.mk a)) v =
      symplecticAction F n (derivedIntertwinerProjection F n ψ hψ a) v := by
  exact congrArg (fun g : K F n ↦ symplecticAction F n g v)
    (derivedIntertwinerQuotientEquiv_mk F ψ hψ n a)
end

-- The matrix generation theorem is independent of characteristic zero and local analysis.
example (n : ℕ) (H : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)))
    (hu : ∀ S : Matrix (Fin n) (Fin n) (ZMod 2), S.IsSymm → Matrix.fromBlocks 1 S 0 1 ∈ H)
    (hl : ∀ S : Matrix (Fin n) (Fin n) (ZMod 2), S.IsSymm → Matrix.fromBlocks 1 0 S 1 ∈ H)
    (g : K (ZMod 2) n) : g.val ∈ H := by
  exact symplectic_mem_of_upper_lower H hu hl g

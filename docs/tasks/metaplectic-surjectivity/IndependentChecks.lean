import Char2Theta

/-! Independent semantic checks for the actual derived intertwiner projection. -/
open Char2Theta Char2Theta.Dyadic Matrix
noncomputable section

-- The exported objects still reduce to the original full group and genuine commutator subgroup.
example (F : Type*) [CommRing F] (n : ℕ) :
    K F n = Matrix.symplecticGroup (Fin n) F := rfl

section Local
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

example : localIntertwinerDerived F n ψ hψ = commutator (LocalIntertwiner F n ψ hψ) := rfl

-- Full-group lifting has no additional generation, irreducibility, or kernel-size premise.
example (g : Matrix.symplecticGroup (Fin n) F) :
    ∃ a : commutator (LocalIntertwiner F n ψ hψ),
      localIntertwinerProjection F n ψ hψ a.val = g :=
  derivedIntertwinerProjection_surjective F n ψ hψ g

-- A fiber equality is detected by the operator quotient in the genuine commutant.
example (a b : LocalIntertwiner F n ψ hψ) :
    localIntertwinerProjection F n ψ hψ a = localIntertwinerProjection F n ψ hψ b ↔
    localIntertwinerOperator F n ψ hψ a * (localIntertwinerOperator F n ψ hψ b)⁻¹ ∈
      localSchrodingerCommutant F ψ hψ n := by
  have he := localIntertwinerProjection_eq_one_iff F ψ hψ n (a * b⁻¹)
  simpa only [map_mul, map_inv, mul_inv_eq_one] using he

-- The kernel equivalence returns the exact original concrete operator.
example (a : (localIntertwinerProjection F n ψ hψ).ker) :
    (localIntertwinerKernelEquivCommutant F ψ hψ n a).val =
      localIntertwinerOperator F n ψ hψ a.val := rfl

-- The derived-kernel embedding lands in the commutant and in the original derived image.
example (a : (derivedIntertwinerProjection F n ψ hψ).ker) :
    (derivedIntertwinerKernelOperator F ψ hψ n a).val ∈
      (derivedIntertwinerOperator F n ψ hψ).range := ⟨a.val, rfl⟩

-- The actual conductor excludes the trivial character, without strengthening its pointwise kernel.
example : ψ ≠ 1 := conductor_four_ne_one F ψ hψ
end Local

-- Rank zero is permitted by every final interface used here.
section ZeroRank
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin 0 → F)] [BorelSpace (Fin 0 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
example : Function.Surjective (derivedIntertwinerProjection F 0 ψ hψ) :=
  derivedIntertwinerProjection_surjective F 0 ψ hψ
example (h : LocalHeisenberg F 0) :
    localSchrodingerL2Unitary F 0 ψ hψ h = 1 ↔ ψ h.central = 1 := by
  rw [localSchrodingerL2Unitary_eq_one_iff F ψ hψ 0]
  simp only [Subsingleton.elim h.label 0, true_and]
example : Function.Injective (derivedIntertwinerOperator F 0 ψ hψ) :=
  derivedIntertwinerOperator_injective F ψ hψ 0
end ZeroRank

-- The target is already nontrivial in rank one over Q_2.
example : ∃ g : K ℚ_[2] 1, g ≠ 1 := by
  refine ⟨symplecticWeyl ℚ_[2] 1, ?_⟩
  intro h
  have he := congrArg (fun g : K ℚ_[2] 1 ↦ g.val (Sum.inl 0) (Sum.inr 0)) h
  simp [symplecticWeyl_matrix, Matrix.fromBlocks] at he

-- Off-diagonal phases have coefficient 2, while their shear matrix entry has coefficient 1.
section Normalization
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
example (t : F) (x : Fin 2 → F) :
    (!![0, t; t, 0] : Matrix (Fin 2) (Fin 2) F).toBilin'.toQuadraticMap x =
      2 * t * x 0 * x 1 := by
  simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_two]
  ring

example (t : F) :
    (symplecticQuadraticShear F 2
      (!![0, t; t, 0] : Matrix (Fin 2) (Fin 2) F).toBilin'.toQuadraticMap).val
        (Sum.inl 0) (Sum.inr 1) = t := by
  rw [symplecticQuadraticShear_matrix F 2 _ (by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl)]
  rfl

variable [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
example (t : F) :
    (localIntertwinerProjection F 1 ψ hψ
      (localIntertwinerLower F 1 ψ hψ
        (-(!![t] : Matrix (Fin 1) (Fin 1) F).toBilin'.toQuadraticMap))).val
        (Sum.inr 0) (Sum.inl 0) = t := by
  rw [localIntertwinerLower_projection_matrix F 1 ψ hψ _ (by
    ext i j
    fin_cases i
    fin_cases j
    rfl)]
  rfl
end Normalization

-- Algebraic generation applies independently in characteristic two, with both premises explicit.
example (H : Submonoid (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 2)))
    (hu : ∀ S : Matrix (Fin 1) (Fin 1) (ZMod 2), S.IsSymm → fromBlocks 1 S 0 1 ∈ H)
    (hl : ∀ S : Matrix (Fin 1) (Fin 1) (ZMod 2), S.IsSymm → fromBlocks 1 0 S 1 ∈ H) :
    (SymplecticGroup.symJ (Fin 1) (ZMod 2)).val ∈ H :=
  symplectic_mem_of_upper_lower H hu hl _

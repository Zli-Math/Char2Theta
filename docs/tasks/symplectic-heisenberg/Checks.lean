import Char2Theta

open Char2Theta Char2Theta.Dyadic

-- The action laws use the same multiplication order as the matrix group.
example (O : Type*) [CommRing O] (n : ℕ) (g k : K O n) (h : LocalHeisenberg O n) :
    heisenbergSymplecticAction O n (g * k) h =
      heisenbergSymplecticAction O n g (heisenbergSymplecticAction O n k h) := by
  exact congrArg (fun a : MulAut (LocalHeisenberg O n) ↦ a h)
    ((heisenbergSymplecticAction O n).map_mul g k)

-- Faithfulness also includes rank zero, characteristic two, and nonreduced rings.
example : Function.Injective (heisenbergSymplecticAction (ZMod 4) 0) :=
  heisenbergSymplecticAction_injective _ _
example : Function.Injective (heisenbergSymplecticAction (ZMod 2) 2) :=
  heisenbergSymplecticAction_injective _ _
example (g : K (ZMod 4) 2) (t : ZMod 4) :
    heisenbergSymplecticAction (ZMod 4) 2 g (BilinearExtension.ofCenter t) =
      BilinearExtension.ofCenter t := heisenbergSymplecticAction_center _ _ _ _

-- For the characteristic-zero local field, this is the entire group-theoretic center.
example (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] (n : ℕ)
    (h : LocalHeisenberg F n) :
    h ∈ Subgroup.center (LocalHeisenberg F n) ↔ h.label = 0 :=
  localHeisenberg_mem_center_iff _ _ _
example (n : ℕ) (g : K ℚ_[2] n) (h : LocalHeisenberg ℚ_[2] n)
    (hh : h ∈ Subgroup.center (LocalHeisenberg ℚ_[2] n)) :
    heisenbergSymplecticAction ℚ_[2] n g h = h :=
  heisenbergSymplecticAction_fix_center _ _ _ _ hh

-- In the notes' sign convention the Fourier rotation has matrix -J.
example (O : Type*) [CommRing O] (n : ℕ) :
    (symplecticWeyl O n).val = -Matrix.J (Fin n) O := by
  classical
  ext i j
  cases i <;> cases j <;>
    simp [symplecticWeyl, symplecticOfLinear, LinearMap.toMatrix_apply, symplecticBasis,
      Matrix.J, Matrix.fromBlocks, Matrix.one_apply, Pi.single_apply]

example : Continuous (fun p : K ℚ_[2] 0 × LocalHeisenberg ℚ_[2] 0 ↦
    heisenbergSymplecticAction ℚ_[2] 0 p.1 p.2) :=
  continuous_heisenbergSymplecticAction _ _

-- Zero is a degenerate quadratic form; its shear is the identity matrix.
example (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] (n : ℕ) :
    symplecticQuadraticShear F n 0 = 1 := by
  apply heisenbergSymplecticAction_injective F n
  ext h : 1
  simp [quadraticPolarMap]

#print axioms Char2Theta.Dyadic.heisenbergSymplecticAction
#print axioms Char2Theta.Dyadic.heisenbergSymplecticAction_injective
#print axioms Char2Theta.Dyadic.continuous_heisenbergSymplecticAction
#print axioms Char2Theta.Dyadic.localFourierL2_symplectic_covariance
#print axioms Char2Theta.Dyadic.quadraticPhaseL2_symplectic_covariance

#print axioms Char2Theta.Dyadic.localHeisenberg_mem_center_iff
#print axioms Char2Theta.Dyadic.heisenbergSymplecticAction_fix_center

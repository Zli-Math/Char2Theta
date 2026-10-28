import Char2Theta
import Mathlib.Algebra.CharP.Two

open Char2Theta Char2Theta.Dyadic
open scoped BigOperators

namespace IndependentSymplecticReview

-- These checks are independent of the author's scratch file.
example (R : Type*) [CommRing R] :
    Function.Injective (heisenbergSymplecticAction R 0) :=
  heisenbergSymplecticAction_injective R 0

example (g : K (ZMod 4) 2) (h k : LocalHeisenberg (ZMod 4) 2) :
    heisenbergSymplecticAction (ZMod 4) 2 g (h * k) =
      heisenbergSymplecticAction (ZMod 4) 2 g h *
        heisenbergSymplecticAction (ZMod 4) 2 g k := map_mul _ h k

example (g k : K (ZMod 2) 1) (h : LocalHeisenberg (ZMod 2) 1) :
    heisenbergSymplecticAction (ZMod 2) 1 (g * k) h =
      heisenbergSymplecticAction (ZMod 2) 1 g
        (heisenbergSymplecticAction (ZMod 2) 1 k h) := by
  rw [map_mul, MulAut.mul_apply]

example (F : Type*) [NormedField F] (n : ℕ) :
    Continuous (fun p : K F n × LocalHeisenberg F n ↦
      heisenbergSymplecticAction F n p.1 p.2) :=
  continuous_heisenbergSymplecticAction F n

-- The added center characterization requires no topological or finite-extension hypothesis.
example (F : Type*) [Field F] [Algebra ℚ_[2] F] (n : ℕ)
    (h : LocalHeisenberg F n) :
    h ∈ Subgroup.center (LocalHeisenberg F n) ↔ h.label = 0 :=
  localHeisenberg_mem_center_iff F n h

example (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] (n : ℕ)
    (g : K F n) (h : LocalHeisenberg F n)
    (hc : h ∈ Subgroup.center (LocalHeisenberg F n)) :
    heisenbergSymplecticAction F n g h = h :=
  heisenbergSymplecticAction_fix_center F n g h hc

example (h : LocalHeisenberg ℤ 0) : h ∈ Subgroup.center (LocalHeisenberg ℤ 0) := by
  rw [localHeisenberg_mem_center_iff]
  exact Subsingleton.elim _ _

-- The full center differs from the specified central copy in characteristic two.
theorem every_element_central_mod_two (h : LocalHeisenberg (ZMod 2) 1) :
    h ∈ Subgroup.center (LocalHeisenberg (ZMod 2) 1) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply BilinearExtension.ext
  · simp [add_comm]
  · change g.central + h.central + pairing g.label h.label =
      h.central + g.central + pairing h.label g.label
    simp [pairing, CharTwo.sub_eq_add, add_comm, add_left_comm]

def centralCounterexample2 : LocalHeisenberg (ZMod 2) 1 := ⟨(1, 0), 0⟩

theorem centralCounterexample2_not_fixed :
    heisenbergSymplecticAction (ZMod 2) 1 (symplecticWeyl (ZMod 2) 1)
      centralCounterexample2 ≠ centralCounterexample2 := by
  intro h
  have hx := congrArg (fun k : LocalHeisenberg (ZMod 2) 1 ↦ k.label.1 0) h
  simp [heisenbergSymplecticAction_apply, centralCounterexample2] at hx

-- There are extra central elements in modulus four as well.
def centralCounterexample4 : LocalHeisenberg (ZMod 4) 1 := ⟨((2 : Fin 1 → ZMod 4), 0), 0⟩

theorem centralCounterexample4_central :
    centralCounterexample4 ∈ Subgroup.center (LocalHeisenberg (ZMod 4) 1) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply BilinearExtension.ext
  · simp [add_comm]
  · change g.central + 0 + pairing g.label ((2 : Fin 1 → ZMod 4), 0) =
      0 + g.central + pairing ((2 : Fin 1 → ZMod 4), 0) g.label
    simp only [pairing, dotProduct, Fin.sum_univ_one, Pi.ofNat_apply,
      mul_zero, zero_sub, sub_zero, add_zero, zero_add]
    have ht : -(2 : ZMod 4) = 2 := by decide
    rw [← neg_mul, ht]

theorem centralCounterexample4_not_fixed :
    heisenbergSymplecticAction (ZMod 4) 1 (symplecticWeyl (ZMod 4) 1)
      centralCounterexample4 ≠ centralCounterexample4 := by
  intro h
  have hx := congrArg (fun k : LocalHeisenberg (ZMod 4) 1 ↦ k.label.1 0) h
  simp [heisenbergSymplecticAction_apply, centralCounterexample4] at hx
  exact (by decide : (0 : ZMod 4) ≠ 2) hx

-- Positive Fourier kernel gives the upper-right +I, lower-left -I Weyl matrix.
example : symplecticAction ℤ 1 (symplecticWeyl ℤ 1) ((1 : Fin 1 → ℤ), 0) = (0, -1) := by
  simp

noncomputable def shear : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![v 0 + v 1, v 1]
  invFun v := ![v 0 - v 1, v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' a v := by ext i; fin_cases i <;> simp [mul_add]

noncomputable def swap : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' a v := by ext i; fin_cases i <;> simp

example : symplecticLinearChange ℚ 2 (shear.trans swap) =
    symplecticLinearChange ℚ 2 shear * symplecticLinearChange ℚ 2 swap :=
  symplecticLinearChange_trans ℚ 2 shear swap

theorem reversed_product_is_different :
    symplecticLinearChange ℚ 2 shear * symplecticLinearChange ℚ 2 swap ≠
      symplecticLinearChange ℚ 2 swap * symplecticLinearChange ℚ 2 shear := by
  intro h
  have hy := congrArg (fun g : K ℚ 2 ↦ (symplecticAction ℚ 2 g (0, ![1, 0])).2 0) h
  simp only [map_mul, Module.End.mul_apply, symplecticLinearChange_action] at hy
  norm_num [shear, swap, LinearEquiv.symm_apply_apply] at hy

-- A zero quadratic form is admitted; no nondegeneracy hypothesis is present.
example (n : ℕ) (v : W ℚ_[2] n) :
    symplecticAction ℚ_[2] n
      (symplecticQuadraticShear ℚ_[2] n (0 : QuadraticForm ℚ_[2] (Fin n → ℚ_[2]))) v = v := by
  simp [quadraticPolarMap]

example (Q Q' : QuadraticForm ℚ_[2] (Fin 2 → ℚ_[2])) :
    symplecticQuadraticShear ℚ_[2] 2 (Q + Q') =
      symplecticQuadraticShear ℚ_[2] 2 Q * symplecticQuadraticShear ℚ_[2] 2 Q' :=
  symplecticQuadraticShear_add ℚ_[2] 2 Q Q'

-- A nonzero rank-one form in dimension two is also admitted, with the expected shear.
noncomputable def rankOneQ : QuadraticForm ℚ_[2] (Fin 2 → ℚ_[2]) :=
  QuadraticMap.proj 0 0

theorem rankOnePolar_dot (y z : Fin 2 → ℚ_[2]) :
    dotProduct (quadraticPolarMap ℚ_[2] 2 rankOneQ y) z = y 0 * z 0 := by
  rw [dot_quadraticPolarMap]
  apply (mul_left_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0))
  have hp := congrArg (fun B : LinearMap.BilinForm ℚ_[2] (Fin 2 → ℚ_[2]) ↦ B y z)
    (QuadraticMap.two_nsmul_associated ℚ_[2] rankOneQ)
  change 2 • rankOneQ.associated y z =
    rankOneQ (y + z) - rankOneQ y - rankOneQ z at hp
  simp only [rankOneQ, QuadraticMap.proj_apply, Pi.add_apply, two_smul] at hp
  dsimp [rankOneQ]
  linear_combination hp

theorem rankOnePolar_formula (y : Fin 2 → ℚ_[2]) :
    quadraticPolarMap ℚ_[2] 2 rankOneQ y = ![y 0, 0] := by
  apply dotProduct_eq
  intro z
  rw [rankOnePolar_dot]
  simp [dotProduct, Fin.sum_univ_two]

example (x y : Fin 2 → ℚ_[2]) :
    symplecticAction ℚ_[2] 2 (symplecticQuadraticShear ℚ_[2] 2 rankOneQ) (x, y) =
      (x + ![y 0, 0], y) := by
  simp [rankOnePolar_formula]

#check @localFourierL2_symplectic_covariance
#check @linearChangeL2_symplectic_covariance
#check @quadraticPhaseL2_symplectic_covariance
#print axioms rankOnePolar_formula
#print axioms every_element_central_mod_two
#print axioms centralCounterexample2_not_fixed
#print axioms centralCounterexample4_central
#print axioms centralCounterexample4_not_fixed
#print axioms reversed_product_is_different

end IndependentSymplecticReview

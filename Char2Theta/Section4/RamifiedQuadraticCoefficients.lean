import Char2Theta.Section3.GroupOrders
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Trace.Basic

/-!
# 分歧二次域的整数坐标、迹与导子

68 页专著第 23 页 §7.2 与式 (8.1) 在 ℚ₂(√2) 上使用基 (1, ϖ) 和缩放迹。
这里给出原格表示所用的具体域、模二与模四系数，以及特征的二元坐标。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.RamifiedQuadratic

def F : Type := QuadraticAlgebra ℚ_[2] 2 0

section
-- The frozen-header inspector elaborates definitions while establishing its parser context.
set_option linter.defProp false

@[implicit_reducible, instance]
def noRoot : Fact (∀ r : ℚ_[2], r ^ 2 ≠ 2 + 0 * r) := by
  constructor
  intro r hr
  have h : r ^ 2 = (2 : ℚ_[2]) := by simpa using hr
  have hv := congrArg Padic.valuation h
  rw [Padic.valuation_pow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl,
    Padic.valuation_p] at hv
  omega

@[implicit_reducible, instance]
def fieldF : Field F := inferInstanceAs (Field (QuadraticAlgebra ℚ_[2] 2 0))
@[implicit_reducible, instance]
def algebraF : Algebra ℚ_[2] F := inferInstanceAs (Algebra ℚ_[2] (QuadraticAlgebra ℚ_[2] 2 0))
@[implicit_reducible, instance]
def finiteF : FiniteDimensional ℚ_[2] F :=
  inferInstanceAs (FiniteDimensional ℚ_[2] (QuadraticAlgebra ℚ_[2] 2 0))

@[implicit_reducible, instance]
def normedF : NormedField F := (spectralNorm.nontriviallyNormedField ℚ_[2] F).toNormedField
@[implicit_reducible, instance]
def normedAlg : NormedAlgebra ℚ_[2] F := spectralNorm.normedAlgebra ℚ_[2] F

end

def varpi : F := ⟨0, 1⟩
def ell : F →ₗ[ℚ_[2]] ℚ_[2] := QuadraticAlgebra.imₗ 2 0
def psi (ψ₀ : AddChar ℚ_[2] ℂˣ) : AddChar F ℂˣ := ψ₀.compAddMonoidHom ell.toAddMonoidHom

local notation "O" => Integers F
local notation "q₂" => Ideal.Quotient.mk (rationalIdeal O 2)
local notation "q₄" => Ideal.Quotient.mk (rationalIdeal O 4)

private theorem varpi_sq : varpi ^ 2 = 2 := by
  rw [pow_two]
  exact QuadraticAlgebra.omega_mul_omega_eq_mk (R := ℚ_[2]) (a := 2) (b := 0)

/-- In the basis (1, ϖ), the closed unit ball consists of the pairs of dyadic integers. -/
theorem integral_basis :
    (∀ x : F, x ∈ O ↔ ‖x.re‖ ≤ 1 ∧ ‖x.im‖ ≤ 1) ∧
    ∃ B : Module.Basis (Fin 2) ℤ_[2] O, (B 0 : F) = 1 ∧ (B 1 : F) = varpi := by
  classical
  have hs := varpi_sq
  have hn : ‖varpi‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [← norm_pow, hs, ← map_ofNat (algebraMap ℚ_[2] F), norm_algebraMap, norm_one, mul_one]
    exact Padic.norm_p (p := 2)
  have hpos := norm_nonneg varpi
  have hlo : 1 / 2 < ‖varpi‖ := by norm_num at hn; nlinarith
  have hhi : ‖varpi‖ < 1 := by norm_num at hn; nlinarith
  have coords (x : F) : x ∈ O ↔ ‖x.re‖ ≤ 1 ∧ ‖x.im‖ ≤ 1 := by
    let a := algebraMap ℚ_[2] F x.re
    let b := algebraMap ℚ_[2] F x.im * varpi
    have ha : ‖a‖ = ‖x.re‖ := by simp [a]
    have hb : ‖b‖ = ‖x.im‖ * ‖varpi‖ := by simp [b, norm_mul]
    have hx : a + b = x := by
      change algebraMap ℚ_[2] (QuadraticAlgebra ℚ_[2] 2 0) x.re +
        algebraMap ℚ_[2] (QuadraticAlgebra ℚ_[2] 2 0) x.im * ⟨0, 1⟩ = x
      apply QuadraticAlgebra.ext <;> simp
    change x ∈ (Integers F : Set F) ↔ _
    rw [integers_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h
      have hA := IsUltrametricDist.norm_add_le_max x (-b)
      have hB := IsUltrametricDist.norm_add_le_max x (-a)
      rw [← hx, add_neg_cancel_right, norm_neg] at hA
      rw [← hx, add_comm a b, add_neg_cancel_right, norm_neg] at hB
      have hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 := by
        by_contra! bad
        have eq : ‖a‖ = ‖b‖ := by
          rw [hx] at hA
          rw [add_comm b a, hx] at hB
          rcases max_cases ‖x‖ ‖a‖ with u | u <;>
            rcases max_cases ‖x‖ ‖b‖ with v | v <;> grind
        rw [ha, hb] at eq
        have hi : x.im ≠ 0 := by
          intro hz
          simp [hz] at eq
          norm_num [ha, hb, hz, eq] at bad
        have he : ‖x.re / x.im‖ = ‖varpi‖ := by
          rw [norm_div, eq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hi)]
        have gap := Padic.norm_le_pow_iff_norm_lt_pow_add_one (x.re / x.im) (-1)
        rw [he] at gap
        norm_num at gap
        grind
      rw [ha, hb] at hab
      refine ⟨hab.1, ?_⟩
      have gap := Padic.norm_le_pow_iff_norm_lt_pow_add_one x.im 0
      norm_num at gap
      exact gap.mpr (by nlinarith [mul_nonneg (norm_nonneg x.im) (sub_nonneg.mpr hlo.le), hab.2])
    · rintro ⟨hr, hi⟩
      rw [← hx]
      exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le (ha ▸ hr)
        (hb ▸ mul_le_one₀ hi hpos hhi.le))
  refine ⟨coords, ?_⟩
  let e : O ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2]) :=
    { toFun := fun x ↦ ![⟨x.val.re, ((coords x.val).mp x.property).1⟩,
          ⟨x.val.im, ((coords x.val).mp x.property).2⟩]
      invFun := fun f ↦ ⟨⟨f 0, f 1⟩, (coords _).mpr ⟨(f 0).property, (f 1).property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by
        funext i
        fin_cases i <;> apply Subtype.ext
        · change (r : ℚ_[2]) * x.val.re + 2 * 0 * x.val.im = (r : ℚ_[2]) * x.val.re
          ring
        · change (r : ℚ_[2]) * x.val.im + 0 * x.val.re + 0 * 0 * x.val.im =
            (r : ℚ_[2]) * x.val.im
          ring }
  refine ⟨Module.Basis.ofEquivFun e, ?_, ?_⟩ <;>
    rw [Module.Basis.coe_ofEquivFun] <;> apply QuadraticAlgebra.ext <;> rfl

/-- The coordinate (0, 1) squares to 2 and generates the maximal ideal of the integers. -/
theorem varpi_uniformizer :
    varpi ^ 2 = 2 ∧ ∃ π : Uniformizer O, (π.val : F) = varpi := by
  have hs := varpi_sq
  let t : O := ⟨varpi, (integral_basis.1 varpi).mpr (by simp [varpi])⟩
  have ht : t ^ 2 = 2 := Subtype.ext hs
  have ht0 : t ≠ 0 := by
    intro h
    rw [h] at ht
    norm_num at ht
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht0 hπ
  have he : ramificationIndex O = m + m := by
    rw [ramificationIndex, ← ht, pow_two, IsDiscreteValuationRing.addVal_mul, hu,
      IsDiscreteValuationRing.addVal_def' u hπ, ← Nat.cast_add, ENat.toNat_coe]
  have hd : degree F = 2 := QuadraticAlgebra.finrank_eq_two 2 0
  have h := degree_eq_ramificationIndex_mul_residueDegree F
  rw [hd, he, Nat.add_mul] at h
  have hm : m * residueDegree F = 1 := by omega
  have hm1 : m = 1 := Nat.eq_one_of_dvd_one ⟨_, hm.symm⟩
  refine ⟨hs, ⟨⟨t, ?_⟩, rfl⟩⟩
  rw [hu, hm1, pow_one, irreducible_isUnit_mul u.isUnit]
  exact hπ

/-- The absolute degree, ramification index and residue degree in §7.2 are 2, 2 and 1. -/
theorem local_parameters :
    Module.finrank ℚ_[2] F = 2 ∧ ramificationIndex O = 2 ∧ residueDegree F = 1 := by
  have hd : degree F = 2 := QuadraticAlgebra.finrank_eq_two 2 0
  obtain ⟨hs, π, hπ⟩ := varpi_uniformizer
  have ht : π.val ^ 2 = 2 := by
    apply Subtype.ext
    change (π.val : F) ^ 2 = 2
    rw [hπ, hs]
  have he : ramificationIndex O = 2 := by
    rw [ramificationIndex, ← ht, π.property.addVal_pow, ENat.toNat_coe]
  have h := degree_eq_ramificationIndex_mul_residueDegree F
  rw [hd, he] at h
  exact ⟨hd, he, by omega⟩

/-- The trace after division by 2ϖ is the coefficient of ϖ in the field basis. -/
theorem scaled_trace (x : F) :
    Algebra.trace ℚ_[2] F (x / (2 * varpi)) = ell x := by
  have tr (y : F) : Algebra.trace ℚ_[2] F y = y.re + y.re := by
    change Algebra.trace ℚ_[2] (QuadraticAlgebra ℚ_[2] 2 0) y = _
    rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis 2 0), Matrix.trace_fin_two]
    simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
      QuadraticAlgebra.basis_repr_apply]
    simp only [QuadraticAlgebra.basis, Module.Basis.coe_ofEquivFun]
    change ((y : QuadraticAlgebra ℚ_[2] 2 0) * ⟨1, 0⟩).re +
      ((y : QuadraticAlgebra ℚ_[2] 2 0) * ⟨0, 1⟩).im = _
    change (y.re * 1 + 2 * y.im * 0) + (y.re * 1 + y.im * 0 + 0 * y.im * 1) = _
    ring
  have hv : varpi ≠ 0 := by
    intro h
    have hsq := varpi_uniformizer.1
    rw [h] at hsq
    norm_num at hsq
  let y := x / (2 * varpi)
  have hy : y * (2 * varpi) = x := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hv)
  rw [tr]
  change y.re + y.re = x.im
  have hi := congrArg QuadraticAlgebra.im hy
  have hmul : (2 : F) * varpi = (⟨0, 2⟩ : F) := by
    change (2 : QuadraticAlgebra ℚ_[2] 2 0) * ⟨0, 1⟩ = ⟨0, 2⟩
    apply QuadraticAlgebra.ext <;> norm_num <;> rfl
  rw [hmul] at hi
  change y.re * 2 + y.im * 0 + 0 * y.im * 2 = x.im at hi
  linear_combination hi

/-- Testing the scaled trace on every integer detects the integer lattice, as in (8.1). -/
theorem trace_dual_integers (x : F) :
    x ∈ O ↔ ∀ y : O, ‖Algebra.trace ℚ_[2] F (x * (y : F) / (2 * varpi))‖ ≤ 1 := by
  simp only [scaled_trace]
  constructor
  · intro hx y
    exact ((integral_basis.1 _).mp ((Integers F).mul_mem hx y.property)).2
  · intro h
    obtain ⟨π, hπ⟩ := varpi_uniformizer.2
    apply (integral_basis.1 x).mpr
    have h₁ := h π.val
    rw [hπ] at h₁
    have h₂ := h 1
    change ‖x.re * 1 + x.im * 0 + 0 * x.im * 1‖ ≤ 1 at h₁
    change ‖x.re * 0 + x.im * 1 + 0 * x.im * 0‖ ≤ 1 at h₂
    exact ⟨by simpa using h₁, by simpa using h₂⟩

private def integralCoordinates : O →+* QuadraticAlgebra ℤ_[2] 2 0 :=
  { toFun := fun x ↦ ⟨⟨x.val.re, ((integral_basis.1 _).mp x.property).1⟩,
        ⟨x.val.im, ((integral_basis.1 _).mp x.property).2⟩⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }

/-- Reduction in the integral basis sends ϖ to the infinitesimal of the dual numbers. -/
theorem mod_two_coordinates :
    ∃ E : R O ≃+* DualNumber F₂, ∀ (a b : ℤ_[2]) (z : O),
      (z : F) = (⟨a, b⟩ : F) → E (q₂ z) = ⟨PadicInt.toZMod a, PadicInt.toZMod b⟩ := by
  classical
  let c := integralCoordinates
  let d : QuadraticAlgebra ℤ_[2] 2 0 →+* DualNumber F₂ :=
    { toFun := fun x ↦ ⟨PadicInt.toZMod x.re, PadicInt.toZMod x.im⟩
      map_zero' := by apply TrivSqZeroExt.ext <;> exact map_zero _
      map_one' := by apply TrivSqZeroExt.ext; exact map_one _; exact map_zero _
      map_add' := fun x y ↦ by apply TrivSqZeroExt.ext <;> exact map_add _ _ _
      map_mul' := fun x y ↦ by
        apply TrivSqZeroExt.ext
        · change PadicInt.toZMod (x.re * y.re + 2 * x.im * y.im) = _
          simp only [map_add, map_mul, map_ofNat, show (2 : F₂) = 0 from by decide,
            zero_mul, add_zero]
          rfl
        · change PadicInt.toZMod (x.re * y.im + x.im * y.re + 0 * x.im * y.im) = _
          simp only [zero_mul, add_zero, map_add, map_mul]
          rfl }
  let g := d.comp c
  let f := Ideal.Quotient.lift (rationalIdeal O 2) g (by
    intro z hz
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul, map_natCast]
    change (2 : DualNumber F₂) * g w = 0
    rw [show (2 : DualNumber F₂) = 0 from by apply TrivSqZeroExt.ext <;> decide, zero_mul])
  have spec (a b : ℤ_[2]) (z : O) (hz : (z : F) = (⟨a, b⟩ : F)) :
      f (q₂ z) = ⟨PadicInt.toZMod a, PadicInt.toZMod b⟩ := by
    have ha : (c z).re = a := Subtype.ext (congrArg QuadraticAlgebra.re hz)
    have hb : (c z).im = b := Subtype.ext (congrArg QuadraticAlgebra.im hz)
    change (⟨PadicInt.toZMod (c z).re, PadicInt.toZMod (c z).im⟩ : DualNumber F₂) = _
    rw [ha, hb]
  have sur : Function.Surjective f := by
    rintro ⟨s, t⟩
    obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := 2)) s
    obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := 2)) t
    let z : O := ⟨⟨a, b⟩, (integral_basis.1 _).mpr ⟨a.property, b.property⟩⟩
    exact ⟨q₂ z, spec a b z rfl⟩
  have card : Nat.card (R O) = Nat.card (DualNumber F₂) := by
    change Nat.card (R O) = Nat.card (F₂ × F₂)
    rw [card_R_eq_two_pow_degree, show degree F = 2 from local_parameters.1, Nat.card_prod]
    norm_num [Nat.card_eq_fintype_card]
  exact ⟨RingEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨sur, card⟩), spec⟩

/-- Reduction modulo four retains the relation ϖ² = 2 and gives sixteen classes. -/
theorem mod_four_coordinates :
    Nat.card (A O) = 16 ∧ ∃ E : A O ≃+* QuadraticAlgebra (ZMod 4) 2 0,
      ∀ (a b : ℤ_[2]) (z : O), (z : F) = (⟨a, b⟩ : F) →
        E (q₄ z) = ⟨padicToModFour a, padicToModFour b⟩ := by
  classical
  let c := integralCoordinates
  let d : QuadraticAlgebra ℤ_[2] 2 0 →+* QuadraticAlgebra (ZMod 4) 2 0 :=
    { toFun := fun x ↦ ⟨padicToModFour x.re, padicToModFour x.im⟩
      map_zero' := by apply QuadraticAlgebra.ext <;> exact map_zero _
      map_one' := by apply QuadraticAlgebra.ext; exact map_one _; exact map_zero _
      map_add' := fun x y ↦ by apply QuadraticAlgebra.ext <;> exact map_add _ _ _
      map_mul' := fun x y ↦ by
        apply QuadraticAlgebra.ext
        · change padicToModFour (x.re * y.re + 2 * x.im * y.im) = _
          simp only [map_add, map_mul, map_ofNat]
          rfl
        · change padicToModFour (x.re * y.im + x.im * y.re + 0 * x.im * y.im) = _
          simp only [map_add, map_mul, map_zero]
          rfl }
  let g := d.comp c
  let f := Ideal.Quotient.lift (rationalIdeal O 4) g (by
    intro z hz
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul, map_natCast]
    change (4 : QuadraticAlgebra (ZMod 4) 2 0) * g w = 0
    rw [show (4 : QuadraticAlgebra (ZMod 4) 2 0) = 0 from by apply QuadraticAlgebra.ext <;> decide, zero_mul])
  have spec (a b : ℤ_[2]) (z : O) (hz : (z : F) = (⟨a, b⟩ : F)) :
      f (q₄ z) = ⟨padicToModFour a, padicToModFour b⟩ := by
    have ha : (c z).re = a := Subtype.ext (congrArg QuadraticAlgebra.re hz)
    have hb : (c z).im = b := Subtype.ext (congrArg QuadraticAlgebra.im hz)
    change (⟨padicToModFour (c z).re, padicToModFour (c z).im⟩ : QuadraticAlgebra (ZMod 4) 2 0) = _
    rw [ha, hb]
  have sur : Function.Surjective f := by
    rintro ⟨s, t⟩
    obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (padicToModFour) s
    obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective (padicToModFour) t
    let z : O := ⟨⟨a, b⟩, (integral_basis.1 _).mpr ⟨a.property, b.property⟩⟩
    exact ⟨q₄ z, spec a b z rfl⟩
  have hc : Nat.card (A O) = 16 := by
    rw [card_A, residueCard_eq_two_pow, local_parameters.2.1, local_parameters.2.2]
    decide
  have card : Nat.card (A O) = Nat.card (QuadraticAlgebra (ZMod 4) 2 0) := by
    rw [hc, Nat.card_congr (QuadraticAlgebra.equivProd (R := ZMod 4) 2 0), Nat.card_prod]
    norm_num [Nat.card_eq_fintype_card]
  exact ⟨hc, RingEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨sur, card⟩), spec⟩

/-- The multiplicative annihilator of the integers for the pulled-back character is 4𝒪. -/
theorem psi_conductor (χ : AddChar ℚ_[2] ℂˣ) :
    HasConductorFour (Integers ℚ_[2]).toSubring χ → HasConductorFour (Integers F).toSubring (psi χ) := by
  intro hχ
  ext x
  constructor
  · intro hx
    have test (a b : ℚ_[2]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
        χ (x.re * b + x.im * a) = 1 := by
      let y : O := ⟨⟨a, b⟩, (integral_basis.1 _).mpr ⟨ha, hb⟩⟩
      have hy := hx y
      change χ (x.re * b + x.im * a + 0 * x.im * b) = 1 at hy
      simpa only [zero_mul, add_zero] using hy
    obtain ⟨a, ha⟩ := (conductor_mem_iff _ χ hχ x.re).mp (fun t ↦ by
      simpa using test 0 (t : ℚ_[2]) (by simp) (integers_norm_le_one _ t))
    obtain ⟨b, hb⟩ := (conductor_mem_iff _ χ hχ x.im).mp (fun t ↦ by
      simpa using test (t : ℚ_[2]) 0 (integers_norm_le_one _ t) (by simp))
    let w : O := ⟨⟨a.val, b.val⟩, (integral_basis.1 _).mpr
      ⟨integers_norm_le_one _ a, integers_norm_le_one _ b⟩⟩
    refine ⟨w, ?_⟩
    apply QuadraticAlgebra.ext
    · change 4 * a.val + 2 * 0 * b.val = x.re
      simpa using ha.symm
    · change 4 * b.val + 0 * a.val + 0 * 0 * b.val = x.im
      simpa using hb.symm
  · rintro ⟨w, rfl⟩ y
    let z : O := w * y
    have hz : z.val.im ∈ Integers ℚ_[2] := by
      change z.val.im ∈ (Integers ℚ_[2] : Set ℚ_[2])
      rw [integers_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
      exact ((integral_basis.1 _).mp z.property).2
    change psi χ ((4 : F) * w.val * y.val) = 1
    rw [mul_assoc]
    change χ (4 * z.val.im + 0 * z.val.re + 0 * 0 * z.val.im) = 1
    simpa only [zero_mul, add_zero] using trivial_on_four _ χ hχ ⟨z.val.im, hz⟩

/-- On the mod-two quotient the binary exponent is the reduction of the second coefficient. -/
theorem binary_second_coordinate (χ : AddChar ℚ_[2] ℂˣ)
    (h : HasConductorFour (Integers F).toSubring (psi χ)) (a b : ℤ_[2]) (z : O) :
    (z : F) = (⟨a, b⟩ : F) → binaryCharacter F (psi χ) h (q₂ z) = PadicInt.toZMod b := by
  intro hz
  obtain ⟨E, hE⟩ := mod_two_coordinates
  let L := (binaryCharacter F (psi χ) h).toAddMonoidHom.comp E.symm.toAddMonoidHom
  have h₁ : L 1 = 0 := by
    change binaryCharacter F (psi χ) h (E.symm 1) = 0
    rw [map_one]
    change binaryCharacterValue F (psi χ) h (q₂ 1) = 0
    have hc : characterModTwo F (psi χ) h (q₂ 1) = 1 := by
      rw [characterModTwo_mk]
      change psi χ (2 * (1 : F)) = 1
      rw [mul_one]
      exact χ.map_zero_eq_one
    simp only [binaryCharacterValue, hc, if_pos]
  have bits : ∀ t : F₂, t = 0 ∨ t = 1 := by decide
  have coord (v : DualNumber F₂) : L v = v.snd * L DualNumber.eps := by
    obtain ⟨s, t⟩ := v
    rcases bits s with rfl | rfl <;> rcases bits t with rfl | rfl
    · change L 0 = 0 * _
      rw [map_zero, zero_mul]
    · change L DualNumber.eps = 1 * _
      rw [one_mul]
    · change L 1 = 0 * _
      rw [h₁, zero_mul]
    · have hs : (⟨1, 1⟩ : DualNumber F₂) = 1 + DualNumber.eps := by
        apply TrivSqZeroExt.ext <;> decide
      change L (⟨1, 1⟩ : DualNumber F₂) = 1 * _
      calc
        _ = L (1 + DualNumber.eps) := congrArg L hs
        _ = L 1 + L DualNumber.eps := L.map_add 1 DualNumber.eps
        _ = _ := by rw [h₁, zero_add, one_mul]
  have he : L DualNumber.eps = 1 := by
    rcases bits (L DualNumber.eps) with hzero | hone
    · exfalso
      apply one_ne_zero (α := R O)
      apply (binaryCharacter_annihilator F (psi χ) h 1).mp
      intro u
      rw [one_mul]
      have hu := coord (E u)
      rw [hzero, mul_zero] at hu
      change binaryCharacter F (psi χ) h (E.symm (E u)) = 0 at hu
      simpa only [E.symm_apply_apply] using hu
    · exact hone
  have hv := coord (E (q₂ z))
  change binaryCharacter F (psi χ) h (E.symm (E (q₂ z))) = _ at hv
  rw [E.symm_apply_apply, he, mul_one, hE a b z hz] at hv
  exact hv

end Char2Theta.Dyadic.RamifiedQuadratic

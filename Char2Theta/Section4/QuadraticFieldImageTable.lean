import Char2Theta.Section4.RamifiedQuadraticOperators
import Char2Theta.Section4.FiniteImages

/-!
# §7.2 二次域的同余像与秩一群阶表

在原格空间识别分歧二次域的三个同余生成元，并比较第 23 页表中的三行数据。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.QuadraticFieldImageTable
open scoped Char2Theta.Dyadic.BorelTopology
open RamifiedQuadratic

def epsilon : R (Integers F) := Ideal.Quotient.mk (rationalIdeal (Integers F) 2) varpiInt

local notation "J₀" => residueIdealLayer F (ramificationIndex (Integers F) / 2)
local notation "U" => (Module.End ℂ (LocalLatticeSpace F 1))ˣ

/-- 同余标签理想由均匀化元的非零模二剩余类生成，且恰有两个元素。 -/
theorem epsilon_layer :
    J₀ = Ideal.span {epsilon} ∧ Nat.card J₀ = 2 ∧ epsilon ≠ 0 := by
  obtain ⟨π, hπ⟩ := varpi_uniformizer.2
  have hp : π.val = varpiInt := Subtype.ext hπ
  have he := local_parameters.2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [he, Nat.reduceDiv, hp, pow_one, epsilon] using
      residueIdealLayer_uniformizer F π (ramificationIndex (Integers F) / 2)
  · rw [residueIdealLayer_card F _ (Nat.div_le_self _ _), he, residueCard_eq_two_pow,
      local_parameters.2.2]
    decide
  · have hv : mod_two_coordinates.choose epsilon = (⟨0, 1⟩ : DualNumber F₂) := by
      simpa only [epsilon, map_zero, map_one] using mod_two_coordinates.choose_spec 0 1 varpiInt rfl
    intro h
    rw [h, map_zero] at hv
    exact one_ne_zero (congrArg (fun z : DualNumber F₂ ↦ z.snd) hv).symm

section
variable (χ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring χ)
local notation "P" => latticeWeilLevelTwoOperators F 1 (psi χ) (psi_conductor χ h₀)
local notation "S" => latticeScalar F 1 (-1)
local notation "X" => latticePauliX F 1 (psi χ) (psi_conductor χ h₀) (fun _ ↦ epsilon)
local notation "Z" => latticePauliZ F 1 (psi χ) (psi_conductor χ h₀) (fun _ ↦ epsilon)

/-- 原格空间的模二同余像由负恒等、平移和调制生成。 -/
theorem levelTwo_generators :
    P = Subgroup.closure ({S, X, Z} : Set U) := by
  classical
  let C := Subgroup.closure ({S, X, Z} : Set U)
  have hs : S ∈ C := Subgroup.subset_closure (by simp)
  have hx : X ∈ C := Subgroup.subset_closure (by simp)
  have hz : Z ∈ C := Subgroup.subset_closure (by simp)
  have hε : epsilon ∈ J₀ := by
    rw [epsilon_layer.1]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hm : congruenceScalarOrder F = 2 := by
    simp [congruenceScalarOrder, local_parameters.2.1]
  have labels (c : Fin 1 → R (Integers F)) (hc : ∀ i, c i ∈ J₀) :
      c = 0 ∨ c = fun _ ↦ epsilon := by
    let v : J₀ := ⟨c 0, hc 0⟩
    let d : J₀ := ⟨epsilon, hε⟩
    have hu := (Nat.card_eq_two_iff' (0 : J₀)).mp epsilon_layer.2.1
    by_cases h : v = 0
    · left
      exact funext fun i ↦ (congrArg c (Subsingleton.elim i 0)).trans (congrArg Subtype.val h)
    · have hd : d ≠ 0 := fun eq ↦ epsilon_layer.2.2 (congrArg Subtype.val eq)
      right
      exact funext fun i ↦ (congrArg c (Subsingleton.elim i 0)).trans
        (congrArg Subtype.val (hu.unique h hd))
  rw [latticeWeilLevelTwoOperators_eq_pauliJ F 1 (psi χ) (psi_conductor χ h₀) (by decide)]
  apply le_antisymm
  · intro u hu
    obtain ⟨z, hpow, a, b, ha, hb, rfl⟩ := (mem_pauliJ_iff F 1 _ _ u).mp hu
    apply C.mul_mem (C.mul_mem ?_ ?_) ?_
    · rw [hm] at hpow
      have hh : (z : ℂ) ^ 2 = 1 := congrArg Units.val hpow
      rcases sq_eq_one_iff.mp hh with h | h
      · rw [show z = 1 from Units.ext h, map_one]
        exact C.one_mem
      · rw [show z = -1 from Units.ext h]
        exact hs
    · rcases labels b hb with rfl | rfl
      · rw [latticePauliX_zero]
        exact C.one_mem
      · exact hx
    · rcases labels a ha with rfl | rfl
      · rw [latticePauliZ_zero]
        exact C.one_mem
      · exact hz
  · apply (Subgroup.closure_le _).mpr
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact (latticeScalar_mem_pauliJ_iff F 1 _ _ _).mpr (by rw [hm]; simp)
    · exact latticePauliX_mem_pauliJ F 1 _ _ _ fun _ ↦ hε
    · exact latticePauliZ_mem_pauliJ F 1 _ _ _ fun _ ↦ hε

/-- 三个实际生成元两两交换，且平方均为恒等。 -/
theorem generator_relations :
    Commute S X ∧ Commute S Z ∧ Commute X Z ∧
      S ^ 2 = 1 ∧ X ^ 2 = 1 ∧ Z ^ 2 = 1 := by
  have hε : epsilon ∈ J₀ := by
    rw [epsilon_layer.1]
    exact Ideal.subset_span (Set.mem_singleton _)
  let Q := pauliJ F 1 (psi χ) (psi_conductor χ h₀)
  have hcomm : IsMulCommutative Q :=
    pauliJ_isMulCommutative_of_even F 1 _ _ (by rw [local_parameters.2.1]; decide)
  have hx : X ∈ Q := latticePauliX_mem_pauliJ F 1 _ _ _ fun _ ↦ hε
  have hz : Z ∈ Q := latticePauliZ_mem_pauliJ F 1 _ _ _ fun _ ↦ hε
  have hlabel : (fun _ : Fin 1 ↦ epsilon) + (fun _ ↦ epsilon) = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero epsilon
  refine ⟨latticeScalar_commute F 1 _ _, latticeScalar_commute F 1 _ _,
    congrArg Subtype.val (isMulCommutative_iff.mp hcomm ⟨X, hx⟩ ⟨Z, hz⟩), ?_, ?_, ?_⟩
  · rw [← map_pow]
    simp
  · rw [pow_two, ← latticePauliX_add, hlabel, latticePauliX_zero]
  · rw [pow_two, ← latticePauliZ_add, hlabel, latticePauliZ_zero]

def generatorWord (b : Fin 3 → ZMod 2) : U :=
  S ^ (b 0).val * X ^ (b 1).val * Z ^ (b 2).val

/-- 三位乘法坐标的逆映射给出按标量、平移、调制排列的唯一算子乘积。 -/
theorem levelTwo_coordinates :
    ∃ e : P ≃* Multiplicative (Fin 3 → ZMod 2),
      ∀ b : Fin 3 → ZMod 2, (e.symm (Multiplicative.ofAdd b)).val = generatorWord χ h₀ b := by
  classical
  obtain ⟨hsx, hsz, hxz, hs, hx, hz⟩ := generator_relations χ h₀
  have bit (g : U) (hg : g ^ 2 = 1) (a b : ZMod 2) :
      g ^ (a + b).val = g ^ a.val * g ^ b.val := by
    fin_cases a <;> fin_cases b
    · change g ^ 0 = g ^ 0 * g ^ 0
      simp
    · change g ^ 1 = g ^ 0 * g ^ 1
      simp
    · change g ^ 1 = g ^ 1 * g ^ 0
      simp
    · change g ^ 0 = g ^ 1 * g ^ 1
      simp [← pow_two, hg]
  let f : Multiplicative (Fin 3 → ZMod 2) →* U :=
    { toFun := fun b ↦ generatorWord χ h₀ b.toAdd
      map_one' := by simp [generatorWord]
      map_mul' := fun a b ↦ by
        change S ^ (a.toAdd 0 + b.toAdd 0).val * X ^ (a.toAdd 1 + b.toAdd 1).val *
          Z ^ (a.toAdd 2 + b.toAdd 2).val = _
        rw [bit S hs, bit X hx, bit Z hz,
          (hsx.pow_pow _ _).mul_mul_mul_comm,
          ((hsz.pow_pow _ _).mul_left (hxz.pow_pow _ _)).mul_mul_mul_comm]
        rfl }
  have hOne : (1 : ZMod 2).val = 1 := rfl
  have hr : f.range = P := by
    rw [levelTwo_generators χ h₀]
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      let C := Subgroup.closure ({S, X, Z} : Set U)
      exact C.mul_mem (C.mul_mem (C.pow_mem (Subgroup.subset_closure (by simp : S ∈ ({S,X,Z} : Set U))) _)
        (C.pow_mem (Subgroup.subset_closure (by simp : X ∈ ({S,X,Z} : Set U))) _))
        (C.pow_mem (Subgroup.subset_closure (by simp : Z ∈ ({S,X,Z} : Set U))) _)
    · apply (Subgroup.closure_le _).mpr
      intro u hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨.ofAdd ![1,0,0], by simp [f, generatorWord, hOne]⟩
      · exact ⟨.ofAdd ![0,1,0], by simp [f, generatorWord, hOne]⟩
      · exact ⟨.ofAdd ![0,0,1], by simp [f, generatorWord, hOne]⟩
  have hc : Nat.card (Multiplicative (Fin 3 → ZMod 2)) = Nat.card f.range := by
    change Nat.card (Fin 3 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, hr,
      latticeWeilLevelTwoOperators_eq_pauliJ F 1 _ _ (by decide), pauliJ_card,
      residueCard_eq_two_pow, local_parameters.2.2, congruenceScalarOrder, local_parameters.2.1]
    decide
  let e := MulEquiv.ofBijective f.rangeRestrict ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨f.rangeRestrict_surjective, hc⟩)
  exact ⟨(e.trans (MulEquiv.subgroupCongr hr)).symm, fun _ ↦ rfl⟩

end

variable (E : Type*) [NormedField E] [NormedAlgebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E]
  (ψ : AddChar E ℂˣ) (hψ : HasConductorFour (Integers E).toSubring ψ)

def imageRow : ℕ × ℕ × ℕ × ℕ :=
  (Module.finrank ℂ (LocalLatticeSpace E 1), Nat.card (levelFourExtension E 1 ψ hψ),
    Nat.card (latticeWeilImage E 1 ψ hψ), Nat.card (Subgroup.center (latticeWeilImage E 1 ψ hψ)))

/-- 秩一格空间的维数、模四覆盖阶、Weil 像阶及其中心阶。 -/
theorem rankOne_row_formula :
    let e := ramificationIndex (Integers E)
    let q := residueCard E
    let s := q * (q ^ 2 - 1)
    let m := congruenceScalarOrder E
    imageRow E ψ hψ =
      (q ^ e, 2 * q ^ ((2 * e - 1) * 3) * s,
       m * q ^ (2 * ((e + 1) / 2) + (e - 1) * 3) * s, m) := by
  classical
  let G := latticeWeilImage E 1 ψ hψ
  let μ := rootsOfUnity (congruenceScalarOrder E) ℂ
  have hi : Function.Injective (latticeScalar E 1) := by
    intro z w h
    apply congrArg Prod.fst
      ((latticePauli_normalForm_injective E 1 ψ hψ) (a₁ := (z, 0, 0)) (a₂ := (w, 0, 0)) ?_)
    change latticeScalar E 1 z * _ * _ = latticeScalar E 1 w * _ * _
    rw [h]
  have hc : Nat.card (Subgroup.center G) = congruenceScalarOrder E := calc
    _ = Nat.card ((Subgroup.center G).map G.subtype) :=
      Nat.card_congr ((Subgroup.center G).equivMapOfInjective G.subtype G.subtype_injective).toEquiv
    _ = Nat.card (μ.map (latticeScalar E 1)) :=
      congrArg (fun H : Subgroup (Module.End ℂ (LocalLatticeSpace E 1))ˣ ↦ Nat.card H)
        (latticeWeilImage_center E 1 ψ hψ (by decide))
    _ = Nat.card μ := (Nat.card_congr (μ.equivMapOfInjective _ hi).toEquiv).symm
    _ = _ := by
      dsimp only [μ, congruenceScalarOrder]
      split <;> exact Complex.card_rootsOfUnity _
  have hs : Nat.card (K (Residue E) 1) = residueCard E * (residueCard E ^ 2 - 1) := by
    simpa [residueCard] using symplectic_card_finite_field (Residue E) 1
  have h := corollary_3_4_relative_orders E 1 ψ hψ (by decide)
  dsimp only
  rw [imageRow, localLatticeSpace_finrank, Nat.mul_one, h.2.1, h.2.2, hs, hc]

variable (χ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring χ)

/-- 第 23 页表中 ℚ₂ 的秩一数据。 -/
theorem q2_row : imageRow ℚ_[2] χ h₀ = (2, 96, 96, 4) := by
  apply (rankOne_row_formula ℚ_[2] χ h₀).trans
  simp only [residueCard_eq_two_pow, congruenceScalarOrder, Q2.parameters.1, Q2.parameters.2.1]
  decide

/-- 第 23 页表中任意非分歧二次扩张的秩一数据。 -/
theorem unramified_row (_he : ramificationIndex (Integers E) = 1) (_hf : residueDegree E = 2) :
    imageRow E ψ hψ = (4, 7680, 3840, 4) := by
  apply (rankOne_row_formula E ψ hψ).trans
  simp only [residueCard_eq_two_pow, congruenceScalarOrder, _he, _hf]
  decide

/-- 第 23 页表中 ℚ₂(√2) 的秩一数据。 -/
theorem ramified_row :
    imageRow F (psi χ) (psi_conductor χ h₀) = (4, 6144, 384, 2) := by
  apply (rankOne_row_formula F (psi χ) (psi_conductor χ h₀)).trans
  simp only [residueCard_eq_two_pow, congruenceScalarOrder, local_parameters.2.1, local_parameters.2.2]
  decide

local notation "Gᵣ" => latticeWeilImage F 1 (psi χ) (psi_conductor χ h₀)
local notation "Gᵤ" => latticeWeilImage E 1 ψ hψ

/-- 两个二次域的模四覆盖、实际算子像及其中心分别具有不同的阶。 -/
theorem quadratic_nonisomorphisms
    (_he : ramificationIndex (Integers E) = 1) (_hf : residueDegree E = 2) :
    IsEmpty (levelFourExtension E 1 ψ hψ ≃* levelFourExtension F 1 (psi χ) (psi_conductor χ h₀)) ∧
      IsEmpty (Gᵤ ≃* Gᵣ) ∧ IsEmpty (Subgroup.center Gᵤ ≃* Subgroup.center Gᵣ) := by
  have hu := unramified_row E ψ hψ _he _hf
  have hr := ramified_row χ h₀
  have distinct (col : ℕ × ℕ × ℕ × ℕ → ℕ)
      (hne : col (4, 7680, 3840, 4) ≠ col (4, 6144, 384, 2)) :
      col (imageRow E ψ hψ) ≠ col (imageRow F (psi χ) (psi_conductor χ h₀)) := by
    rw [hu, hr]
    exact hne
  exact ⟨⟨fun e ↦ distinct (fun r ↦ r.2.1) (by decide) (Nat.card_congr e.toEquiv)⟩,
    ⟨fun e ↦ distinct (fun r ↦ r.2.2.1) (by decide) (Nat.card_congr e.toEquiv)⟩,
    ⟨fun e ↦ distinct (fun r ↦ r.2.2.2) (by decide) (Nat.card_congr e.toEquiv)⟩⟩

end Char2Theta.Dyadic.QuadraticFieldImageTable

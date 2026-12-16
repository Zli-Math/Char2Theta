import Char2Theta.Section3.Heisenberg

/-!
# 模二同余像与分歧奇偶（§3.2）

本文件证明定理 3.2 的实际像 `τ_L(K̃(2))=P_J`，并确定依赖分歧奇偶的标量交集。
先以整数 Heisenberg 群的缩放坐标子群描述 `J=ϖ^⌊e/2⌋R`，再证明其算子像等于
原文由标量、`Jⁿ` 平移与调制生成的群，给出有序 Pauli 标准形。

原 Heisenberg 协变保证积分 Weil 作用正规化该群。模二长根实现全部 `Jⁿ` 标签；
奇分歧时，长根共轭和平移中的非零平方产生四阶标量，偶分歧时仅有二次标量。
复用第二章的拉回环辛群生成论证，得到整个模二同余像的反向包含。最后把结果
接回原 `metaplecticKlevel` 与既有实际像接口。正秩沿用原文 `n≥1`；原导子条件不变。
定理 3.2 的阶数在后续模块 `CongruenceOrder` 中计算。
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Char2Theta.Dyadic
noncomputable section
open scoped Classical BigOperators commutatorElement

section ScaledHeisenberg
variable (O : Type*) [CommRing O] (n : ℕ) (p : O) (C : Ideal O)

/-- The multiplication formula for scaled integral labels. -/
theorem heisenberg_scaled_mul (u v : W O n) (a b : O) :
    (⟨p • u, a⟩ : LocalHeisenberg O n) * ⟨p • v, b⟩ =
      ⟨p • (u + v), a + b + p ^ 2 * pairing u v⟩ := by
  apply BilinearExtension.ext
  · exact (smul_add p u v).symm
  · change a + b + pairing (p • u) (p • v) = _
    simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring

/-- Inversion negates the scaled label and its central coordinate. -/
theorem heisenberg_scaled_inv (u : W O n) (a : O) :
    (⟨p • u, a⟩ : LocalHeisenberg O n)⁻¹ = ⟨p • (-u), -a⟩ := by
  apply BilinearExtension.ext
  · exact (smul_neg p u).symm
  · change -a + pairing (p • u) (p • u) = -a
    simp

/-- Scaled labels with a central ideal containing their products. -/
def heisenbergScaledSubgroup (hp : p ^ 2 ∈ C) : Subgroup (LocalHeisenberg O n) where
  carrier := {g | ∃ u : W O n, ∃ t ∈ C, g = ⟨p • u, t⟩}
  one_mem' := ⟨0, 0, C.zero_mem, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, a, ha, rfl⟩ ⟨v, b, hb, rfl⟩
    exact ⟨u + v, a + b + p ^ 2 * pairing u v,
      C.add_mem (C.add_mem ha hb) (C.mul_mem_right _ hp),
      heisenberg_scaled_mul O n p u v a b⟩
  inv_mem' := by
    rintro _ ⟨u, a, ha, rfl⟩
    exact ⟨-u, -a, C.neg_mem ha, heisenberg_scaled_inv O n p u a⟩

/-- Every integral symplectic matrix preserves the scaled Heisenberg subgroup. -/
theorem heisenbergScaled_map_symplectic (hp : p ^ 2 ∈ C) (g : K O n) :
    (heisenbergScaledSubgroup O n p C hp).map
      (heisenbergSymplecticAction O n g).toMonoidHom =
        heisenbergScaledSubgroup O n p C hp := by
  have stable (k : K O n) (x : LocalHeisenberg O n)
      (hx : x ∈ heisenbergScaledSubgroup O n p C hp) :
      heisenbergSymplecticAction O n k x ∈ heisenbergScaledSubgroup O n p C hp := by
    obtain ⟨u, a, ha, rfl⟩ := hx
    refine ⟨symplecticAction O n k u, a, ha, ?_⟩
    apply BilinearExtension.ext
    · exact map_smul (symplecticAction O n k) p u
    · rfl
  apply le_antisymm
  · rintro x ⟨h, hh, rfl⟩
    exact stable g h hh
  · intro h hh
    refine ⟨heisenbergSymplecticAction O n g⁻¹ h, stable g⁻¹ h hh, ?_⟩
    change heisenbergSymplecticAction O n g (heisenbergSymplecticAction O n g⁻¹ h) = h
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

end ScaledHeisenberg

section RamificationParity
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The scalar order in Theorem 3.2. -/
def congruenceScalarOrder : ℕ := if Even (ramificationIndex (Integers F)) then 2 else 4

/-- An integral generator lifting the ideal `J`. -/
def congruenceUniformizerPower : Integers F :=
  (Classical.choice (uniformizerNonempty F)).val ^ (ramificationIndex (Integers F) / 2)

/-- Central coordinates for the scaled Heisenberg description of `P_J`. -/
def congruenceCentralIdeal : Ideal (Integers F) :=
  if Even (ramificationIndex (Integers F)) then rationalIdeal (Integers F) 2 else ⊤

/-- Every `J`-label has a representative divisible by the chosen half-uniformizer power. -/
theorem residueIdealLayer_half_mem_iff (a : R (Integers F)) :
    a ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2) ↔
      ∃ u : Integers F, Ideal.Quotient.mk (rationalIdeal (Integers F) 2)
        (congruenceUniformizerPower F * u) = a := by
  let π : Uniformizer (Integers F) := Classical.choice (uniformizerNonempty F)
  rw [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨u, ?_⟩
    simpa only [congruenceUniformizerPower, π, map_mul, map_pow] using hb.symm
  · rintro ⟨u, hu⟩
    refine ⟨Ideal.Quotient.mk (rationalIdeal (Integers F) 2) u, ?_⟩
    simpa only [congruenceUniformizerPower, π, map_mul, map_pow] using hu.symm

/-- The product of two scaled labels belongs to the prescribed central ideal. -/
theorem congruenceUniformizerPower_sq_mem :
    congruenceUniformizerPower F ^ 2 ∈ congruenceCentralIdeal F := by
  unfold congruenceCentralIdeal
  split_ifs with he
  · let π : Uniformizer (Integers F) := Classical.choice (uniformizerNonempty F)
    have heq : ramificationIndex (Integers F) / 2 * 2 =
        ramificationIndex (Integers F) := Nat.div_mul_cancel he.two_dvd
    rw [rationalIdeal_two, π.property.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    change π.val ^ ramificationIndex (Integers F) ∣
      (π.val ^ (ramificationIndex (Integers F) / 2)) ^ 2
    rw [← pow_mul, heq]
  · trivial

/-- For odd ramification, the chosen generator of `J` has nonzero square. -/
theorem congruenceUniformizerPower_square_odd
    (he : ¬ Even (ramificationIndex (Integers F))) :
    (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) (congruenceUniformizerPower F)) ^ 2 ≠ 0 := by
  intro hz
  let π : Uniformizer (Integers F) := Classical.choice (uniformizerNonempty F)
  have hm := (residueSquare_eq_zero_iff F _).mp hz
  rw [residueIdealLayer_mk_mem F _ (by omega), π.property.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, π.property.addVal_pow] at hm
  change (↑((ramificationIndex (Integers F) + 1) / 2) : ℕ∞) ≤
    IsDiscreteValuationRing.addVal (Integers F)
      (π.val ^ (ramificationIndex (Integers F) / 2)) at hm
  rw [π.property.addVal_pow] at hm
  have hm' : (ramificationIndex (Integers F) + 1) / 2 ≤
      ramificationIndex (Integers F) / 2 := by exact_mod_cast hm
  have hmod : ramificationIndex (Integers F) % 2 ≠ 0 := by
    intro h
    exact he (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
  omega

include hψ in
/-- The central ideal gives exactly the required upper bound on phase order. -/
theorem congruenceCentralIdeal_phase_pow (t : Integers F)
    (ht : t ∈ congruenceCentralIdeal F) : ψ (t : F) ^ congruenceScalarOrder F = 1 := by
  unfold congruenceCentralIdeal at ht
  unfold congruenceScalarOrder
  split_ifs with he
  · rw [if_pos he] at ht
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ht
    have ht' : t = 2 * a := ha
    rw [ht', ← ψ.map_nsmul_eq_pow]
    have hv : ((2 * a : Integers F) : F) = 2 * (a : F) := by push_cast; rfl
    rw [hv]
    simpa only [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc,
      show (2 : F) * 2 = 4 by norm_num] using
      trivial_on_four (Integers F).toSubring ψ hψ a
  · exact integral_value_pow_four (Integers F).toSubring ψ hψ t

include hψ in
/-- Odd ramification yields a phase whose square is nontrivial, by the original conductor. -/
theorem exists_congruence_phase_square_ne_one
    (he : ¬ Even (ramificationIndex (Integers F))) :
    ∃ a : Integers F, ψ ((a * congruenceUniformizerPower F ^ 2 : Integers F) : F) ^ 2 ≠ 1 := by
  by_contra h
  push Not at h
  have hz := (characterModTwo_annihilator F ψ hψ
    ((Ideal.Quotient.mk (rationalIdeal (Integers F) 2)
      (congruenceUniformizerPower F)) ^ 2)).mp (fun b ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_pow, ← map_mul, characterModTwo_mk]
    have ha := h a
    rw [← ψ.map_nsmul_eq_pow, nsmul_eq_mul] at ha
    simpa only [Nat.cast_ofNat, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_comm] using ha)
  exact congruenceUniformizerPower_square_odd F he hz

end RamificationParity

section CentralPhases
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

include hψ in
/-- Every scalar allowed by the parity occurs on the integral central ideal. -/
theorem congruenceCentralIdeal_phase_surjective (z : ℂˣ)
    (hz : z ^ congruenceScalarOrder F = 1) :
    ∃ t ∈ congruenceCentralIdeal F, ψ (t : F) = z := by
  by_cases he : Even (ramificationIndex (Integers F))
  · have hz2 : z ^ 2 = 1 := by simpa [congruenceScalarOrder, he] using hz
    have hex : ∃ a : Integers F, ψ (2 * (a : F)) ≠ 1 := by
      by_contra h
      push Not at h
      apply one_ne_zero (α := R (Integers F))
      apply (characterModTwo_annihilator F ψ hψ 1).mp
      intro b
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      simpa only [one_mul, characterModTwo_mk] using h a
    obtain ⟨a, ha⟩ := hex
    have hca : (2 * a : Integers F) ∈ congruenceCentralIdeal F := by
      rw [congruenceCentralIdeal, if_pos he]
      exact Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
    have htwo : ((2 * a : Integers F) : F) = 2 * (a : F) := by push_cast; rfl
    have hprim : IsPrimitiveRoot (ψ (2 * (a : F))) 2 := by
      apply (IsPrimitiveRoot.iff (by decide : 0 < 2)).mpr
      refine ⟨?_, ?_⟩
      · simpa only [congruenceScalarOrder, if_pos he, htwo] using
          congruenceCentralIdeal_phase_pow F ψ hψ (2 * a) hca
      · intro j hj hj2
        have : j = 1 := by omega
        simpa [this] using ha
    obtain ⟨j, _, hj⟩ := hprim.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity 2 z).mpr hz2)
    refine ⟨j • (2 * a), (congruenceCentralIdeal F).nsmul_mem hca j, ?_⟩
    change ψ (j • ((2 * a : Integers F) : F)) = z
    rw [ψ.map_nsmul_eq_pow, htwo, hj]
  · have hz4 : z ^ 4 = 1 := by simpa [congruenceScalarOrder, he] using hz
    obtain ⟨b, hb⟩ := latticeCentralCharacter_surjective F ψ hψ
      ⟨z, (mem_rootsOfUnity 4 z).mpr hz4⟩
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective b.toAdd
    refine ⟨t, by simp [congruenceCentralIdeal, he], ?_⟩
    have ht' : b = Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t) :=
      ht.symm
    rw [ht'] at hb
    exact congrArg Subtype.val hb

end CentralPhases

section PauliIdealOperators
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Literal scalar operators on the original lattice space. -/
def latticeScalar : ℂˣ →* (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  Units.map (algebraMap ℂ (Module.End ℂ (LocalLatticeSpace F n))).toMonoidHom

/-- Translation on the original lattice space, represented by an integral Heisenberg element. -/
def latticePauliX (c : Fin n → R (Integers F)) :
    (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom
    ⟨(0, (reduceVector_surjective F n c).choose), 0⟩

/-- Modulation on the original lattice space, represented by an integral Heisenberg element. -/
def latticePauliZ (c : Fin n → R (Integers F)) :
    (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom
    ⟨((reduceVector_surjective F n c).choose, 0), 0⟩

/-- The image of the scaled integral Heisenberg subgroup, the group `P_J` of Theorem 3.2. -/
def pauliJ : Subgroup (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  (heisenbergScaledSubgroup (Integers F) n (congruenceUniformizerPower F)
    (congruenceCentralIdeal F) (congruenceUniformizerPower_sq_mem F)).map
      (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom

/-- Equality of lattice units can be checked in the existing finite function model. -/
theorem latticeUnit_ext (u v : (Module.End ℂ (LocalLatticeSpace F n))ˣ)
    (h : ∀ f, latticeEquivFinite F n (u.val f) = latticeEquivFinite F n (v.val f)) :
    u = v := by
  apply Units.ext
  exact LinearMap.ext (fun f ↦ (latticeEquivFinite F n).injective (h f))

omit [FiniteDimensional ℚ_[2] F] in
/-- The scalar embedding is the literal complex scalar action. -/
theorem latticeScalar_apply (z : ℂˣ) (f : LocalLatticeSpace F n) :
    (latticeScalar F n z).val f = (z : ℂ) • f := by
  rfl

/-- Integral representatives of a translation give exactly formula (3.2). -/
theorem latticePauliX_finite (c : Fin n → R (Integers F)) (f : LocalLatticeSpace F n) :
    latticeEquivFinite F n ((latticePauliX F n ψ hψ c).val f) =
      finitePauliX F n c (latticeEquivFinite F n f) := by
  have hc := (reduceVector_surjective F n c).choose_spec
  have h0 : reduceVector F n 0 = 0 := funext (fun _ ↦ map_zero _)
  change latticeEquivFinite F n (heisenbergLatticeRepresentation F n ψ hψ
    ⟨(0, (reduceVector_surjective F n c).choose), 0⟩ f) = _
  rw [latticeHeisenbergRepresentation_finite]
  simp only [zero_dotProduct, add_zero, Subalgebra.coe_zero, AddChar.map_zero_eq_one,
    Units.val_one, one_smul, hc, h0]
  ext y
  simp [finitePauliZ, finitePauliX]

/-- Integral representatives of a modulation give exactly formula (3.2). -/
theorem latticePauliZ_finite (c : Fin n → R (Integers F)) (f : LocalLatticeSpace F n) :
    latticeEquivFinite F n ((latticePauliZ F n ψ hψ c).val f) =
      finitePauliZ F ψ hψ n c (latticeEquivFinite F n f) := by
  have hc := (reduceVector_surjective F n c).choose_spec
  have h0 : reduceVector F n 0 = 0 := funext (fun _ ↦ map_zero _)
  change latticeEquivFinite F n (heisenbergLatticeRepresentation F n ψ hψ
    ⟨((reduceVector_surjective F n c).choose, 0), 0⟩ f) = _
  rw [latticeHeisenbergRepresentation_finite]
  simp only [dotProduct_zero, add_zero, Subalgebra.coe_zero, AddChar.map_zero_eq_one,
    Units.val_one, one_smul, hc, h0]
  ext y
  simp [finitePauliX]

/-- Translations add their labels. -/
theorem latticePauliX_add (a b : Fin n → R (Integers F)) :
    latticePauliX F n ψ hψ (a + b) =
      latticePauliX F n ψ hψ a * latticePauliX F n ψ hψ b := by
  apply latticeUnit_ext F n
  intro f
  change latticeEquivFinite F n ((latticePauliX F n ψ hψ (a + b)).val f) =
    latticeEquivFinite F n ((latticePauliX F n ψ hψ a).val
      ((latticePauliX F n ψ hψ b).val f))
  rw [latticePauliX_finite, latticePauliX_finite, latticePauliX_finite]
  ext y
  change (latticeEquivFinite F n f) (y - (a + b)) =
    (latticeEquivFinite F n f) ((y - a) - b)
  rw [sub_add_eq_sub_sub]

/-- Modulations add their labels. -/
theorem latticePauliZ_add (a b : Fin n → R (Integers F)) :
    latticePauliZ F n ψ hψ (a + b) =
      latticePauliZ F n ψ hψ a * latticePauliZ F n ψ hψ b := by
  apply latticeUnit_ext F n
  intro f
  change latticeEquivFinite F n ((latticePauliZ F n ψ hψ (a + b)).val f) =
    latticeEquivFinite F n ((latticePauliZ F n ψ hψ a).val
      ((latticePauliZ F n ψ hψ b).val f))
  rw [latticePauliZ_finite, latticePauliZ_finite, latticePauliZ_finite]
  ext y
  simp [finitePauliZ, add_dotProduct, map_add, sign_add, mul_assoc]

/-- The zero translation is the identity unit. -/
theorem latticePauliX_zero : latticePauliX F n ψ hψ 0 = 1 := by
  apply latticeUnit_ext F n
  intro f
  rw [latticePauliX_finite]
  ext y
  simp [finitePauliX]

/-- The zero modulation is the identity unit. -/
theorem latticePauliZ_zero : latticePauliZ F n ψ hψ 0 = 1 := by
  apply latticeUnit_ext F n
  intro f
  rw [latticePauliZ_finite]
  ext y
  simp [finitePauliZ]

/-- The ordered operator factorization of an integral Heisenberg element. -/
theorem heisenbergLattice_unit_factor (g : IntegralHeisenberg F n) :
    (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom g =
      latticeScalar F n (ψ ((g.central + dotProduct g.label.1 g.label.2 : Integers F) : F)) *
        latticePauliX F n ψ hψ (reduceVector F n g.label.2) *
          latticePauliZ F n ψ hψ (reduceVector F n g.label.1) := by
  apply latticeUnit_ext F n
  intro f
  change latticeEquivFinite F n (heisenbergLatticeRepresentation F n ψ hψ g f) =
    latticeEquivFinite F n ((latticeScalar F n
      (ψ ((g.central + dotProduct g.label.1 g.label.2 : Integers F) : F))).val
        ((latticePauliX F n ψ hψ (reduceVector F n g.label.2)).val
          ((latticePauliZ F n ψ hψ (reduceVector F n g.label.1)).val f)))
  rw [latticeScalar_apply, map_smul, latticePauliX_finite, latticePauliZ_finite,
    latticeHeisenbergRepresentation_finite]

/-- Every translation with label in `Jⁿ` belongs to the scaled Heisenberg image. -/
theorem latticePauliX_mem_pauliJ (c : Fin n → R (Integers F))
    (hc : ∀ i, c i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) :
    latticePauliX F n ψ hψ c ∈ pauliJ F n ψ hψ := by
  have h0 : reduceVector F n 0 = 0 := funext (fun _ ↦ map_zero _)
  choose u hu using fun i ↦ (residueIdealLayer_half_mem_iff F (c i)).mp (hc i)
  let p := congruenceUniformizerPower F
  have hr : reduceVector F n (p • u) = c := funext hu
  refine ⟨⟨(0, p • u), 0⟩, ⟨(0, u), 0, (congruenceCentralIdeal F).zero_mem, ?_⟩, ?_⟩
  · apply BilinearExtension.ext <;> simp [p]
  · rw [heisenbergLattice_unit_factor]
    simp [hr, h0, latticePauliZ_zero]

/-- Every modulation with label in `Jⁿ` belongs to the scaled Heisenberg image. -/
theorem latticePauliZ_mem_pauliJ (c : Fin n → R (Integers F))
    (hc : ∀ i, c i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) :
    latticePauliZ F n ψ hψ c ∈ pauliJ F n ψ hψ := by
  have h0 : reduceVector F n 0 = 0 := funext (fun _ ↦ map_zero _)
  choose u hu using fun i ↦ (residueIdealLayer_half_mem_iff F (c i)).mp (hc i)
  let p := congruenceUniformizerPower F
  have hr : reduceVector F n (p • u) = c := funext hu
  refine ⟨⟨(p • u, 0), 0⟩, ⟨(u, 0), 0, (congruenceCentralIdeal F).zero_mem, ?_⟩, ?_⟩
  · apply BilinearExtension.ext <;> simp [p]
  · rw [heisenbergLattice_unit_factor]
    simp [hr, h0, latticePauliX_zero]

/-- Membership has the stated ordered Pauli normal form and the parity-dependent scalar. -/
theorem mem_pauliJ_iff (u : (Module.End ℂ (LocalLatticeSpace F n))ˣ) :
    u ∈ pauliJ F n ψ hψ ↔ ∃ z : ℂˣ, z ^ congruenceScalarOrder F = 1 ∧
      ∃ a b : Fin n → R (Integers F),
        (∀ i, a i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) ∧
        (∀ i, b i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) ∧
        u = latticeScalar F n z * latticePauliX F n ψ hψ b * latticePauliZ F n ψ hψ a := by
  have h0 : reduceVector F n 0 = 0 := funext (fun _ ↦ map_zero _)
  constructor
  · rintro ⟨g, ⟨u, t, ht, rfl⟩, rfl⟩
    let p := congruenceUniformizerPower F
    have ht' : t + dotProduct (p • u.1) (p • u.2) ∈ congruenceCentralIdeal F := by
      rw [smul_dotProduct, dotProduct_smul]
      change t + p * (p * dotProduct u.1 u.2) ∈ congruenceCentralIdeal F
      rw [← mul_assoc, ← pow_two]
      exact (congruenceCentralIdeal F).add_mem ht
        ((congruenceCentralIdeal F).mul_mem_right _ (congruenceUniformizerPower_sq_mem F))
    refine ⟨ψ ((t + dotProduct (p • u.1) (p • u.2) : Integers F) : F),
      congruenceCentralIdeal_phase_pow F ψ hψ _ ht',
      reduceVector F n (p • u.1), reduceVector F n (p • u.2), ?_, ?_, ?_⟩
    · intro i
      exact (residueIdealLayer_half_mem_iff F _).mpr ⟨u.1 i, rfl⟩
    · intro i
      exact (residueIdealLayer_half_mem_iff F _).mpr ⟨u.2 i, rfl⟩
    · exact heisenbergLattice_unit_factor F n ψ hψ _
  · rintro ⟨z, hz, a, b, ha, hb, rfl⟩
    have hs : latticeScalar F n z ∈ pauliJ F n ψ hψ := by
      obtain ⟨t, ht, rfl⟩ := congruenceCentralIdeal_phase_surjective F ψ hψ z hz
      refine ⟨BilinearExtension.ofCenter t, ⟨0, t, ht, ?_⟩, ?_⟩
      · apply BilinearExtension.ext <;> simp [BilinearExtension.ofCenter]
      · rw [heisenbergLattice_unit_factor]
        simp [BilinearExtension.ofCenter, h0, latticePauliX_zero, latticePauliZ_zero]
    exact (pauliJ F n ψ hψ).mul_mem
      ((pauliJ F n ψ hψ).mul_mem hs (latticePauliX_mem_pauliJ F n ψ hψ b hb))
      (latticePauliZ_mem_pauliJ F n ψ hψ a ha)

/-- The scalar intersection of `P_J` is precisely `μ_{m_e}`. -/
theorem latticeScalar_mem_pauliJ_iff (z : ℂˣ) :
    latticeScalar F n z ∈ pauliJ F n ψ hψ ↔ z ^ congruenceScalarOrder F = 1 := by
  constructor
  · intro h
    obtain ⟨c, hc, a, b, ha, hb, he⟩ := (mem_pauliJ_iff F n ψ hψ _).mp h
    let f := (latticeEquivFinite F n).symm (fun _ ↦ (1 : ℂ))
    have hh := congrArg (fun u : (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦
      latticeEquivFinite F n (u.val f) b) he
    change latticeEquivFinite F n ((latticeScalar F n z).val f) b =
      latticeEquivFinite F n ((latticeScalar F n c).val
        ((latticePauliX F n ψ hψ b).val ((latticePauliZ F n ψ hψ a).val f))) b at hh
    simp only [latticeScalar_apply, map_smul, latticePauliX_finite,
      latticePauliZ_finite] at hh
    have heq : (z : ℂ) = (c : ℂ) := by
      simpa [f, finitePauliX, finitePauliZ] using hh
    exact (Units.ext heq).symm ▸ hc
  · intro hz
    apply (mem_pauliJ_iff F n ψ hψ _).mpr
    refine ⟨z, hz, 0, 0, fun _ ↦ Ideal.zero_mem _, fun _ ↦ Ideal.zero_mem _, ?_⟩
    rw [latticePauliX_zero, latticePauliZ_zero, mul_one, mul_one]

/-- The scaled image is exactly the group generated in the statement of Theorem 3.2. -/
theorem pauliJ_eq_closure : pauliJ F n ψ hψ = Subgroup.closure
    ({u | ∃ z : ℂˣ, z ^ congruenceScalarOrder F = 1 ∧ u = latticeScalar F n z} ∪
     {u | ∃ c : Fin n → R (Integers F),
       (∀ i, c i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) ∧
       u = latticePauliX F n ψ hψ c} ∪
     {u | ∃ c : Fin n → R (Integers F),
       (∀ i, c i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) ∧
       u = latticePauliZ F n ψ hψ c}) := by
  apply le_antisymm
  · intro u hu
    obtain ⟨z, hz, a, b, ha, hb, rfl⟩ := (mem_pauliJ_iff F n ψ hψ u).mp hu
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl (Or.inl ⟨z, hz, rfl⟩)))
      (Subgroup.subset_closure (Or.inl (Or.inr ⟨b, hb, rfl⟩))))
      (Subgroup.subset_closure (Or.inr ⟨a, ha, rfl⟩))
  · apply (Subgroup.closure_le _).mpr
    rintro u ((⟨z, hz, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩)
    · exact (latticeScalar_mem_pauliJ_iff F n ψ hψ z).mpr hz
    · exact latticePauliX_mem_pauliJ F n ψ hψ c hc
    · exact latticePauliZ_mem_pauliJ F n ψ hψ c hc

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- The actual level-two image, viewed in the ambient group of lattice operators. -/
def latticeWeilLevelTwoOperators : Subgroup (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  (metaplecticReductionTwo F n ψ hψ).ker.map (tauL F n ψ hψ).asGroupHom

/-- The mod-two kernel is the original lifted congruence subgroup. -/
theorem mem_metaplecticReductionTwo_ker (g : metaplecticK F n ψ hψ) :
    g ∈ (metaplecticReductionTwo F n ψ hψ).ker ↔
      g.val ∈ metaplecticKlevel F n ψ hψ 2 := by
  constructor
  · intro hg
    exact ⟨metaplecticIntegralProjection F n ψ hψ g, hg,
      metaplecticIntegralProjection_spec F n ψ hψ g⟩
  · rintro ⟨k, hk, he⟩
    have h := (integralSymplecticMap_continuous_injective F n).2
      ((metaplecticIntegralProjection_spec F n ψ hψ g).trans he.symm)
    change symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
      (metaplecticIntegralProjection F n ψ hψ g) = 1
    rw [h]
    exact hk

/-- The ambient subgroup agrees with the previously constructed image-level kernel. -/
theorem latticeWeilLevelTwoOperators_eq : latticeWeilLevelTwoOperators F n ψ hψ =
    (latticeWeilLevelTwoImage F n ψ hψ).map (latticeWeilImage F n ψ hψ).subtype := by
  rw [latticeWeilLevelTwoImage, Subgroup.map_map]
  rfl

/-- Original integral covariance holds before either Heisenberg quotient. -/
theorem tauL_heisenberg_conjugate (g : metaplecticK F n ψ hψ)
    (h : IntegralHeisenberg F n) :
    (tauL F n ψ hψ).asGroupHom g *
        (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom h *
          ((tauL F n ψ hψ).asGroupHom g)⁻¹ =
      (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom
        (heisenbergSymplecticAction (Integers F) n
          (metaplecticIntegralProjection F n ψ hψ g) h) := by
  exact tauL_fullPauli_conjugate F n ψ hψ g
    (QuotientGroup.mk' (heisenbergCentralKernel F n ψ hψ)
      (QuotientGroup.mk' (heisenbergDeepSubgroup (Integers F) n) h))

/-- All original integral Weil operators normalize `P_J`. -/
theorem latticeWeilImage_le_pauliJ_normalizer : latticeWeilImage F n ψ hψ ≤
    Subgroup.normalizer (pauliJ F n ψ hψ : Set (Module.End ℂ (LocalLatticeSpace F n))ˣ) := by
  have criterion {B U : Type _} [Group B] [Group U] (H : Subgroup B)
      (ρ : B →* U) (α : MulAut B) (ha : H.map α.toMonoidHom = H)
      (v : U) (hv : ∀ h, v * ρ h * v⁻¹ = ρ (α h)) :
      v ∈ Subgroup.normalizer (H.map ρ : Set U) := by
    rw [Subgroup.mem_normalizer_iff]
    intro u
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨α h, ?_, (hv h).symm⟩
      exact ha ▸ (show α h ∈ H.map α.toMonoidHom from ⟨h, hh, rfl⟩)
    · rintro ⟨h, hh, he⟩
      obtain ⟨h', hh', rfl⟩ := ha.symm ▸ hh
      exact ⟨h', hh', mul_left_cancel (mul_right_cancel ((hv h').trans he))⟩
  rintro x ⟨g, rfl⟩
  exact criterion
    (heisenbergScaledSubgroup (Integers F) n (congruenceUniformizerPower F)
      (congruenceCentralIdeal F) (congruenceUniformizerPower_sq_mem F))
    (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom
    (heisenbergSymplecticAction (Integers F) n
      (metaplecticIntegralProjection F n ψ hψ g))
    (heisenbergScaled_map_symplectic (Integers F) n (congruenceUniformizerPower F)
      (congruenceCentralIdeal F) (congruenceUniformizerPower_sq_mem F)
      (metaplecticIntegralProjection F n ψ hψ g)) _
    (tauL_heisenberg_conjugate F n ψ hψ g)

/-- An upper long root of parameter `2a` is the stated modulation unit. -/
theorem tauL_longRoot_two_unit (i : Fin n) (a : Integers F) :
    (tauL F n ψ hψ).asGroupHom (integralCanonicalLongRoot F n ψ hψ i (2 * a)) =
      latticePauliZ F n ψ hψ (Pi.single i (residueSquareAdjoint F ψ hψ
        (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a))) := by
  apply latticeUnit_ext F n
  intro f
  change latticeEquivFinite F n
    (tauL F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i (2 * a)) f) = _
  rw [tauL_canonicalLongRoot, latticeLongRoot_two_finite, latticePauliZ_finite]

/-- A lower long root of parameter `2a` is the stated translation unit. -/
theorem tauL_negativeLongRoot_two_unit (i : Fin n) (a : Integers F) :
    (tauL F n ψ hψ).asGroupHom (integralCanonicalNegativeLongRoot F n ψ hψ i (2 * a)) =
      latticePauliX F n ψ hψ (Pi.single i (residueSquareAdjoint F ψ hψ
        (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a))) := by
  apply latticeUnit_ext F n
  intro f
  exact (tauL_negativeLongRoot_two_finite_pos F n ψ hψ i a f).trans
    (latticePauliX_finite F n ψ hψ _ f).symm

/-- The actual integral upper-root projection has its specified elementary matrix. -/
theorem integralLongRoot_matrix (i : Fin n) (a : Integers F) :
    (metaplecticIntegralProjection F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i a)).val =
      Matrix.fromBlocks 1 (Matrix.single i i a) 0 1 := by
  let g := integralCanonicalLongRoot F n ψ hψ i a
  let k := metaplecticIntegralProjection F n ψ hψ g
  apply Matrix.map_injective (f := (Integers F).val.toRingHom) Subtype.val_injective
  have h := congrArg Subtype.val (metaplecticIntegralProjection_spec F n ψ hψ g)
  change k.val.map (Integers F).val.toRingHom =
    (metaplecticProjection F n ψ hψ
      (canonicalLongRoot F n ψ hψ i (Multiplicative.ofAdd (a : F)))).val at h
  rw [canonicalLongRoot_matrix] at h
  change k.val.map (Integers F).val.toRingHom =
    (Matrix.fromBlocks 1 (Matrix.single i i a) 0 1).map (Integers F).val.toRingHom
  rw [h]
  ext j k
  rcases j with j | j <;> rcases k with k | k <;>
    simp [Matrix.fromBlocks, Matrix.single, Matrix.one_apply]
  all_goals split_ifs <;> rfl

/-- The canonical upper long root with even parameter lies in the actual level-two subgroup. -/
theorem integralLongRoot_two_mem (i : Fin n) (a : Integers F) :
    integralCanonicalLongRoot F n ψ hψ i (2 * a) ∈
      (metaplecticReductionTwo F n ψ hψ).ker := by
  change symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
    (metaplecticIntegralProjection F n ψ hψ (integralCanonicalLongRoot F n ψ hψ i (2 * a))) = 1
  apply Subtype.ext
  change (metaplecticIntegralProjection F n ψ hψ
    (integralCanonicalLongRoot F n ψ hψ i (2 * a))).val.map
      (Ideal.Quotient.mk (rationalIdeal (Integers F) 2)) = 1
  rw [integralLongRoot_matrix]
  have hz : Ideal.Quotient.mk (rationalIdeal (Integers F) 2) (2 * a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
  simp [Matrix.fromBlocks_map, hz]

/-- The canonical lower long root with even parameter lies in the actual level-two subgroup. -/
theorem integralNegativeLongRoot_two_mem (i : Fin n) (a : Integers F) :
    integralCanonicalNegativeLongRoot F n ψ hψ i (2 * a) ∈
      (metaplecticReductionTwo F n ψ hψ).ker := by
  have h := integralLongRoot_two_mem F n ψ hψ i (-a)
  have hc := (inferInstance : (metaplecticReductionTwo F n ψ hψ).ker.Normal).conj_mem
    (integralCanonicalLongRoot F n ψ hψ i (2 * -a)) h (integralCanonicalWeyl F n ψ hψ)⁻¹
  change (integralCanonicalWeyl F n ψ hψ)⁻¹ *
    integralCanonicalLongRoot F n ψ hψ i (-(2 * a)) *
      ((integralCanonicalWeyl F n ψ hψ)⁻¹)⁻¹ ∈ _
  simpa only [mul_neg] using hc

/-- All `Jⁿ` translations occur in the actual level-two image. -/
theorem latticePauliX_mem_levelTwo (c : Fin n → R (Integers F))
    (hc : ∀ i, c i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) :
    latticePauliX F n ψ hψ c ∈ latticeWeilLevelTwoOperators F n ψ hψ := by
  have single (i : Fin n) : latticePauliX F n ψ hψ (Pi.single i (c i)) ∈
      latticeWeilLevelTwoOperators F n ψ hψ := by
    have ht : c i ∈ LinearMap.range (residueSquareAdjoint F ψ hψ) := by
      change c i ∈ (LinearMap.range (residueSquareAdjoint F ψ hψ) : Set (R (Integers F)))
      rw [residueSquareAdjoint_range]
      exact hc i
    obtain ⟨b, hb⟩ := ht
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨integralCanonicalNegativeLongRoot F n ψ hψ i (2 * a),
      integralNegativeLongRoot_two_mem F n ψ hψ i a, ?_⟩
    rw [tauL_negativeLongRoot_two_unit, hb]
  have sum_mem (s : Finset (Fin n)) :
      latticePauliX F n ψ hψ (∑ i ∈ s, Pi.single i (c i)) ∈
        latticeWeilLevelTwoOperators F n ψ hψ := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, latticePauliX_zero] using
        (latticeWeilLevelTwoOperators F n ψ hψ).one_mem
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, latticePauliX_add]
      exact (latticeWeilLevelTwoOperators F n ψ hψ).mul_mem (single i) ih
  simpa only [Finset.univ_sum_single] using sum_mem Finset.univ

/-- All `Jⁿ` modulations occur in the actual level-two image. -/
theorem latticePauliZ_mem_levelTwo (c : Fin n → R (Integers F))
    (hc : ∀ i, c i ∈ residueIdealLayer F (ramificationIndex (Integers F) / 2)) :
    latticePauliZ F n ψ hψ c ∈ latticeWeilLevelTwoOperators F n ψ hψ := by
  have single (i : Fin n) : latticePauliZ F n ψ hψ (Pi.single i (c i)) ∈
      latticeWeilLevelTwoOperators F n ψ hψ := by
    have ht : c i ∈ LinearMap.range (residueSquareAdjoint F ψ hψ) := by
      change c i ∈ (LinearMap.range (residueSquareAdjoint F ψ hψ) : Set (R (Integers F)))
      rw [residueSquareAdjoint_range]
      exact hc i
    obtain ⟨b, hb⟩ := ht
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨integralCanonicalLongRoot F n ψ hψ i (2 * a),
      integralLongRoot_two_mem F n ψ hψ i a, ?_⟩
    rw [tauL_longRoot_two_unit, hb]
  have sum_mem (s : Finset (Fin n)) :
      latticePauliZ F n ψ hψ (∑ i ∈ s, Pi.single i (c i)) ∈
        latticeWeilLevelTwoOperators F n ψ hψ := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, latticePauliZ_zero] using
        (latticeWeilLevelTwoOperators F n ψ hψ).one_mem
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, latticePauliZ_add]
      exact (latticeWeilLevelTwoOperators F n ψ hψ).mul_mem (single i) ih
  simpa only [Finset.univ_sum_single] using sum_mem Finset.univ

end PauliIdealOperators

section CongruenceImage
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- Upper-root conjugation of translation retains its central quadratic phase. -/
theorem tauL_longRoot_conjugate_X (i : Fin n) (a b : Integers F) :
    (tauL F n ψ hψ).asGroupHom (integralCanonicalLongRoot F n ψ hψ i a) *
        latticePauliX F n ψ hψ (reduceVector F n (Pi.single i b)) *
          ((tauL F n ψ hψ).asGroupHom (integralCanonicalLongRoot F n ψ hψ i a))⁻¹ =
      latticeScalar F n (ψ ((a * b ^ 2 : Integers F) : F)) *
        latticePauliX F n ψ hψ (reduceVector F n (Pi.single i b)) *
          latticePauliZ F n ψ hψ (reduceVector F n (Pi.single i (a * b))) := by
  let g := integralCanonicalLongRoot F n ψ hψ i a
  let k := metaplecticIntegralProjection F n ψ hψ g
  have hr0 : reduceVector F n 0 = 0 := funext (fun _ ↦ map_zero _)
  have hX : latticePauliX F n ψ hψ (reduceVector F n (Pi.single i b)) =
      (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom ⟨(0, Pi.single i b), 0⟩ := by
    rw [heisenbergLattice_unit_factor]
    simp [hr0, latticePauliZ_zero]
  have ha : symplecticAction (Integers F) n k (0, Pi.single i b) =
      (Pi.single i (a * b), Pi.single i b) := by
    have hm := LinearMap.toMatrix_mulVec_repr (symplecticBasis (Integers F) n)
      (symplecticBasis (Integers F) n) (symplecticAction (Integers F) n k) (0, Pi.single i b)
    rw [symplecticAction_matrix, integralLongRoot_matrix] at hm
    apply (symplecticBasis (Integers F) n).repr.injective
    apply DFunLike.coe_injective
    rw [← hm]
    funext j
    rcases j with j | j
    · simp [symplecticBasis, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks, Matrix.single, Matrix.one_apply]
      by_cases hj : j = i
      · subst j
        simp [Pi.single_apply]
      · simp [hj, Ne.symm hj]
    · simp [symplecticBasis, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks, Matrix.single, Matrix.one_apply]
  let τ := (tauL F n ψ hψ).asGroupHom
  let ρ := (heisenbergLatticeRepresentation F n ψ hψ).asGroupHom
  have hg : heisenbergSymplecticAction (Integers F) n k
      (⟨(0, Pi.single i b), 0⟩ : IntegralHeisenberg F n) =
      ⟨(Pi.single i (a * b), Pi.single i b), 0⟩ := BilinearExtension.ext ha rfl
  have hc : (0 : Integers F) + dotProduct (Pi.single i (a * b)) (Pi.single i b) =
      a * b ^ 2 := by simp [dotProduct, Pi.single_apply, pow_two, mul_assoc]
  calc
    _ = τ g * ρ ⟨(0, Pi.single i b), 0⟩ * (τ g)⁻¹ :=
      congrArg (fun v : (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦ τ g * v * (τ g)⁻¹) hX
    _ = ρ (heisenbergSymplecticAction (Integers F) n k ⟨(0, Pi.single i b), 0⟩) :=
      tauL_heisenberg_conjugate F n ψ hψ g _
    _ = ρ ⟨(Pi.single i (a * b), Pi.single i b), 0⟩ := congrArg ρ hg
    _ = _ := by
      simpa only [hc] using heisenbergLattice_unit_factor F n ψ hψ
        ⟨(Pi.single i (a * b), Pi.single i b), 0⟩

/-- The actual level-two image is preserved by conjugation with integral Weil operators. -/
theorem levelTwoOperators_conjugate_mem (g : metaplecticK F n ψ hψ)
    (u : (Module.End ℂ (LocalLatticeSpace F n))ˣ)
    (hu : u ∈ latticeWeilLevelTwoOperators F n ψ hψ) :
    (tauL F n ψ hψ).asGroupHom g * u * ((tauL F n ψ hψ).asGroupHom g)⁻¹ ∈
      latticeWeilLevelTwoOperators F n ψ hψ := by
  have criterion {G U : Type _} [Group G] [Group U] (f : G →* U)
      (N : Subgroup G) [N.Normal] (g : G) (u : U) (hu : u ∈ N.map f) :
      f g * u * (f g)⁻¹ ∈ N.map f := by
    obtain ⟨x, hx, rfl⟩ := hu
    refine ⟨g * x * g⁻¹, (inferInstance : N.Normal).conj_mem x hx g, ?_⟩
    simp only [map_mul, map_inv]
  exact criterion (tauL F n ψ hψ).asGroupHom (metaplecticReductionTwo F n ψ hψ).ker g u hu

/-- The distinguished covering-kernel element acts by the literal negative identity. -/
theorem tauL_epsilon_unit (hn : 0 < n) :
    (tauL F n ψ hψ).asGroupHom (metaplecticKEpsilon F n ψ hψ hn) =
      latticeScalar F n (-1) := by
  apply Units.ext
  apply LinearMap.ext
  intro f
  change tauL F n ψ hψ (metaplecticKEpsilon F n ψ hψ hn) f =
    (latticeScalar F n (-1)).val f
  rw [tauL_genuine F n ψ hψ hn, latticeScalar_apply]
  change -f = (-1 : ℂ) • f
  exact (neg_one_smul ℂ f).symm

/-- Both central signs occur in the original level-two image at positive rank. -/
theorem latticeScalar_two_mem_levelTwo (hn : 0 < n) (z : ℂˣ) (hz : z ^ 2 = 1) :
    latticeScalar F n z ∈ latticeWeilLevelTwoOperators F n ψ hψ := by
  have hv : (z : ℂ) ^ 2 = 1 := congrArg Units.val hz
  rcases sq_eq_one_iff.mp hv with hz' | hz'
  · have he : z = 1 := Units.ext hz'
    rw [he, map_one]
    exact Subgroup.one_mem _
  · have he : z = -1 := Units.ext hz'
    rw [he, ← tauL_epsilon_unit F n ψ hψ hn]
    refine ⟨metaplecticKEpsilon F n ψ hψ hn, ?_, rfl⟩
    change symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
      (metaplecticIntegralProjection F n ψ hψ (metaplecticKEpsilon F n ψ hψ hn)) = 1
    have hp : metaplecticIntegralProjection F n ψ hψ
        (metaplecticKEpsilon F n ψ hψ hn) = 1 :=
      (congrArg (metaplecticIntegralProjection F n ψ hψ)
        (integralSignLift_minus F n ψ hψ hn)).symm.trans
          (integralSignLift_projection F n ψ hψ hn levelFourMinusSign)
    exact (congrArg (symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))) hp).trans
      (map_one _)

/-- Odd ramification supplies all fourth roots through actual integral conjugation. -/
theorem latticeScalar_four_mem_levelTwo_of_odd (hn : 0 < n)
    (he : ¬ Even (ramificationIndex (Integers F))) (z : ℂˣ) (hz : z ^ 4 = 1) :
    latticeScalar F n z ∈ latticeWeilLevelTwoOperators F n ψ hψ := by
  let i : Fin n := ⟨0, hn⟩
  let p := congruenceUniformizerPower F
  obtain ⟨a, ha⟩ := exists_congruence_phase_square_ne_one F ψ hψ he
  let c := ψ ((a * p ^ 2 : Integers F) : F)
  have hlabel (t : Integers F) (j : Fin n) :
      reduceVector F n (Pi.single i (t * p)) j ∈
        residueIdealLayer F (ramificationIndex (Integers F) / 2) := by
    apply (residueIdealLayer_half_mem_iff F _).mpr
    refine ⟨(Pi.single i t : Fin n → Integers F) j, ?_⟩
    by_cases hj : j = i <;> simp [reduceVector, hj, p, mul_comm]
  have hb : ∀ j, reduceVector F n (Pi.single i p) j ∈
      residueIdealLayer F (ramificationIndex (Integers F) / 2) := by
    simpa only [one_mul] using hlabel 1
  have hX := latticePauliX_mem_levelTwo F n ψ hψ _ hb
  have hZ := latticePauliZ_mem_levelTwo F n ψ hψ _ (hlabel a)
  have hconj := levelTwoOperators_conjugate_mem F n ψ hψ
    (integralCanonicalLongRoot F n ψ hψ i a) _ hX
  rw [tauL_longRoot_conjugate_X] at hconj
  have hc : latticeScalar F n c ∈ latticeWeilLevelTwoOperators F n ψ hψ :=
    (Subgroup.mul_mem_cancel_right _ hX).mp ((Subgroup.mul_mem_cancel_right _ hZ).mp hconj)
  have hc4 : c ^ 4 = 1 := integral_value_pow_four (Integers F).toSubring ψ hψ (a * p ^ 2)
  have hc2 : c ^ 2 ≠ 1 := ha
  have hc1 : c ≠ 1 := fun h ↦ hc2 (by rw [h, one_pow])
  have hp : IsPrimitiveRoot c 4 := by
    apply (IsPrimitiveRoot.iff (by decide : 0 < 4)).mpr
    refine ⟨hc4, ?_⟩
    intro j hj hj4
    interval_cases j
    · simpa using hc1
    · exact hc2
    · intro h3
      apply hc1
      have h : c ^ 4 = c ^ 3 * c := by group
      rw [h, h3, one_mul] at hc4
      exact hc4
  obtain ⟨j, _, hj⟩ := hp.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity 4 z).mpr hz)
  rw [← hj, map_pow]
  exact Subgroup.pow_mem _ hc j

/-- Every generator of `P_J` occurs in the actual level-two image. -/
theorem pauliJ_le_levelTwo (hn : 0 < n) :
    pauliJ F n ψ hψ ≤ latticeWeilLevelTwoOperators F n ψ hψ := by
  intro u hu
  obtain ⟨z, hz, a, b, ha, hb, rfl⟩ := (mem_pauliJ_iff F n ψ hψ u).mp hu
  have hs : latticeScalar F n z ∈ latticeWeilLevelTwoOperators F n ψ hψ := by
    by_cases he : Even (ramificationIndex (Integers F))
    · exact latticeScalar_two_mem_levelTwo F n ψ hψ hn z
        (by simpa [congruenceScalarOrder, he] using hz)
    · exact latticeScalar_four_mem_levelTwo_of_odd F n ψ hψ hn he z
        (by simpa [congruenceScalarOrder, he] using hz)
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs
    (latticePauliX_mem_levelTwo F n ψ hψ b hb)) (latticePauliZ_mem_levelTwo F n ψ hψ a ha)

/-- Pullback-ring generation compares lifts after any root-compatible mod-two quotient. -/
theorem congruent_integral_lifts_modTwo {E : Type*} [Monoid E]
    (ρ : metaplecticK F n ψ hψ →* E)
    (hlong : ∀ (i : Fin n) (s t : Integers F),
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2) s =
        Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t →
      ρ (integralCanonicalLongRoot F n ψ hψ i s) =
        ρ (integralCanonicalLongRoot F n ψ hψ i t))
    (hshort : ∀ (i j : Fin n) (hij : i ≠ j) (s t : Integers F),
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2) s =
        Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t →
      ρ (integralCanonicalShortRoot F n ψ hψ i j hij s) =
        ρ (integralCanonicalShortRoot F n ψ hψ i j hij t))
    (g h : K (Integers F) n)
    (he : symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2)) g =
      symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2)) h) :
    ∃ x y : metaplecticK F n ψ hψ,
      metaplecticIntegralProjection F n ψ hψ x = g ∧
      metaplecticIntegralProjection F n ψ hψ y = h ∧ ρ x = ρ y := by
  classical
  let f := Ideal.Quotient.mk (rationalIdeal (Integers F) 2)
  let P := f.pullback f
  letI : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  letI : IsLocalRing P := RingHom.isLocalRing_pullback f f
  let v := (Integers F).val.toRingHom
  let p := (K F n).subtype.comp
    ((metaplecticProjection F n ψ hψ).comp (metaplecticK F n ψ hψ).subtype)
  let k₁ := f.pullbackFst f
  let k₂ := f.pullbackSnd f
  let H := equalActionMatrixMonoid p ρ (v.comp k₁) (v.comp k₂)
  have diag (k : P →+* Integers F) (i : Fin n) (t : P) :
      p (integralCanonicalLongRoot F n ψ hψ i (k t)) =
        (v.comp k).mapMatrix (Matrix.fromBlocks 1 (Matrix.single i i t) 0 1) := by
    change (metaplecticProjection F n ψ hψ (canonicalLongRoot F n ψ hψ i
      (Multiplicative.ofAdd (k t : F)))).val =
      (Matrix.fromBlocks 1 (Matrix.single i i t) 0 1).map (v.comp k)
    rw [canonicalLongRoot_matrix]
    simp only [Matrix.fromBlocks_map, Matrix.map_one _ (map_zero (v.comp k)) (map_one (v.comp k)),
      Matrix.map_zero _ (map_zero (v.comp k)), Matrix.map_single]
    rfl
  have short (k : P →+* Integers F) (i j : Fin n) (hij : i ≠ j) (t : P) :
      p (integralCanonicalShortRoot F n ψ hψ i j hij (k t)) =
        (v.comp k).mapMatrix
          (Matrix.fromBlocks 1 (Matrix.single i j t + Matrix.single j i t) 0 1) := by
    change (metaplecticProjection F n ψ hψ (canonicalShortRoot F n ψ hψ i j hij
      (Multiplicative.ofAdd (k t : F)))).val =
      (Matrix.fromBlocks 1 (Matrix.single i j t + Matrix.single j i t) 0 1).map (v.comp k)
    rw [canonicalShortRoot_matrix]
    simp only [Matrix.fromBlocks_map, Matrix.map_one _ (map_zero (v.comp k)) (map_one (v.comp k)),
      Matrix.map_zero _ (map_zero (v.comp k)), Matrix.map_add _ (map_add (v.comp k)),
      Matrix.map_single]
    rfl
  have weyl (k : P →+* Integers F) :
      p (integralCanonicalWeyl F n ψ hψ) = (v.comp k).mapMatrix (Matrix.fromBlocks 0 1 (-1) 0) := by
    change (derivedIntertwinerProjection F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ)).val =
      (Matrix.fromBlocks 0 1 (-1) 0).map (v.comp k)
    rw [derivedIntertwinerWeyl_projection, symplecticWeyl_matrix]
    simp only [Matrix.fromBlocks_map, Matrix.map_one _ (map_zero (v.comp k)) (map_one (v.comp k)),
      Matrix.map_zero _ (map_zero (v.comp k)), Matrix.map_neg _ (map_neg (v.comp k))]
  have pair := symplectic_pullback_pair f g h he
  let z := pair.choose
  have hz₁ := pair.choose_spec.1
  have hz₂ := pair.choose_spec.2
  have hz : z.val ∈ H := by
    apply local_ring_symplectic_root_matrices H _ _ _ z
    · intro i t
      exact ⟨integralCanonicalLongRoot F n ψ hψ i (k₁ t),
        integralCanonicalLongRoot F n ψ hψ i (k₂ t),
        diag k₁ i t, diag k₂ i t,
        hlong i (k₁ t) (k₂ t) t.property⟩
    · intro i j hij t
      exact ⟨integralCanonicalShortRoot F n ψ hψ i j hij (k₁ t),
        integralCanonicalShortRoot F n ψ hψ i j hij (k₂ t), short k₁ i j hij t, short k₂ i j hij t,
        hshort i j hij (k₁ t) (k₂ t)
          t.property⟩
    · exact ⟨integralCanonicalWeyl F n ψ hψ, integralCanonicalWeyl F n ψ hψ, weyl k₁, weyl k₂, rfl⟩
  change ∃ x y : metaplecticK F n ψ hψ, p x = (v.comp k₁).mapMatrix z.val ∧
    p y = (v.comp k₂).mapMatrix z.val ∧ ρ x = ρ y at hz
  let x := hz.choose
  let y := hz.choose_spec.choose
  have hx := hz.choose_spec.choose_spec.1
  have hy := hz.choose_spec.choose_spec.2.1
  have hxy := hz.choose_spec.choose_spec.2.2
  have lift_eq (k : P →+* Integers F) (x : metaplecticK F n ψ hψ)
      (a : K (Integers F) n) (hk : symplecticMap n k z = a)
      (hx : p x = (v.comp k).mapMatrix z.val) : metaplecticIntegralProjection F n ψ hψ x = a := by
    have hm : metaplecticProjection F n ψ hψ x.val = symplecticMap n v (symplecticMap n k z) :=
      Subtype.ext hx
    exact (integralSymplecticMap_continuous_injective F n).2
      ((metaplecticIntegralProjection_spec F n ψ hψ x).trans
        (hm.trans (congrArg (symplecticMap n v) hk)))
  exact ⟨x, y, lift_eq k₁ x g hz₁ hx, lift_eq k₂ y h hz₂ hy, hxy⟩

/-- The whole mod-two kernel acts through the scaled Heisenberg image. -/
theorem levelTwo_le_pauliJ (hn : 0 < n) :
    latticeWeilLevelTwoOperators F n ψ hψ ≤ pauliJ F n ψ hψ := by
  let τ := (tauL F n ψ hψ).asGroupHom
  let P := pauliJ F n ψ hψ
  let N := P.comap τ
  have normal_comap {G U : Type _} [Group G] [Group U] (f : G →* U) (H : Subgroup U)
      (hf : f.range ≤ Subgroup.normalizer (H : Set U)) : (H.comap f).Normal := by
    constructor
    intro x hx g
    change f (g * x * g⁻¹) ∈ H
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.mem_normalizer_iff.mp (hf ⟨g, rfl⟩) (f x)).mp hx
  letI : N.Normal := normal_comap τ P (latticeWeilImage_le_pauliJ_normalizer F n ψ hψ)
  letI : Group (metaplecticK F n ψ hψ ⧸ N) := QuotientGroup.Quotient.group N
  letI : Monoid (metaplecticK F n ψ hψ ⧸ N) := (QuotientGroup.Quotient.group N).toMonoid
  letI : One (metaplecticK F n ψ hψ ⧸ N) :=
    (QuotientGroup.Quotient.group N).toOne
  let ρ := QuotientGroup.mk' N
  have hsign : τ (metaplecticKEpsilon F n ψ hψ hn) ∈ P := by
    change (tauL F n ψ hψ).asGroupHom (metaplecticKEpsilon F n ψ hψ hn) ∈ _
    rw [tauL_epsilon_unit]
    apply (latticeScalar_mem_pauliJ_iff F n ψ hψ (-1)).mpr
    apply Units.ext
    change (-1 : ℂ) ^ congruenceScalarOrder F = 1
    unfold congruenceScalarOrder
    split_ifs <;> norm_num
  have hzero (g : metaplecticK F n ψ hψ)
      (hg : metaplecticIntegralProjection F n ψ hψ g = 1) : ρ g = 1 := by
    change (g : metaplecticK F n ψ hψ ⧸ N) = 1
    apply (QuotientGroup.eq_one_iff (N := N) g).mpr
    rcases metaplecticIntegralProjection_ker_cases F n ψ hψ hn g hg with rfl | rfl
    · exact N.one_mem
    · exact hsign
  have hlong (i : Fin n) (s t : Integers F)
      (hst : Ideal.Quotient.mk (rationalIdeal (Integers F) 2) s =
        Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t) :
      ρ (integralCanonicalLongRoot F n ψ hψ i s) =
        ρ (integralCanonicalLongRoot F n ψ hψ i t) := by
    apply rootParameter_congr 2
      (fun t ↦ ρ (integralCanonicalLongRoot F n ψ hψ i t)) _ s t hst
    intro v u
    have hmem : τ (integralCanonicalLongRoot F n ψ hψ i (2 * u)) ∈ P := by
      change (tauL F n ψ hψ).asGroupHom (integralCanonicalLongRoot F n ψ hψ i (2 * u)) ∈ _
      rw [tauL_longRoot_two_unit]
      apply latticePauliZ_mem_pauliJ F n ψ hψ
      have ht : residueSquareAdjoint F ψ hψ
          (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) u) ∈
          residueIdealLayer F (ramificationIndex (Integers F) / 2) := by
        change residueSquareAdjoint F ψ hψ
          (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) u) ∈
          (residueIdealLayer F (ramificationIndex (Integers F) / 2) : Set (R (Integers F)))
        exact (residueSquareAdjoint_range F ψ hψ) ▸
          (show residueSquareAdjoint F ψ hψ
            (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) u) ∈
            (LinearMap.range (residueSquareAdjoint F ψ hψ) : Set (R (Integers F))) from ⟨_, rfl⟩)
      intro j
      by_cases hj : j = i <;> simp [hj, ht]
    have hρ : ρ (integralCanonicalLongRoot F n ψ hψ i (2 * u)) = 1 :=
      (QuotientGroup.eq_one_iff (N := N) _).mpr hmem
    have he : integralCanonicalLongRoot F n ψ hψ i (v + 2 * u) =
        integralCanonicalLongRoot F n ψ hψ i v *
          integralCanonicalLongRoot F n ψ hψ i (2 * u) :=
      (integralCanonicalLongRootHom F n ψ hψ i).map_mul
        (Multiplicative.ofAdd v) (Multiplicative.ofAdd (2 * u))
    calc
      _ = ρ (integralCanonicalLongRoot F n ψ hψ i v *
          integralCanonicalLongRoot F n ψ hψ i (2 * u)) := congrArg ρ he
      _ = ρ (integralCanonicalLongRoot F n ψ hψ i v) *
          ρ (integralCanonicalLongRoot F n ψ hψ i (2 * u)) := ρ.map_mul _ _
      _ = ρ (integralCanonicalLongRoot F n ψ hψ i v) :=
        (congrArg (fun z : metaplecticK F n ψ hψ ⧸ N ↦
          ρ (integralCanonicalLongRoot F n ψ hψ i v) * z) hρ).trans (mul_one _)
  have hshort (i j : Fin n) (hij : i ≠ j) (s t : Integers F)
      (hst : Ideal.Quotient.mk (rationalIdeal (Integers F) 2) s =
        Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t) :
      ρ (integralCanonicalShortRoot F n ψ hψ i j hij s) =
        ρ (integralCanonicalShortRoot F n ψ hψ i j hij t) := by
    have criterion {G U : Type _} [Group G] [Group U] (f : G →* U) (H : Subgroup U)
        [(H.comap f).Normal] (x y : G) (he : f x = f y) :
        QuotientGroup.mk' (H.comap f) x = QuotientGroup.mk' (H.comap f) y := by
      apply (QuotientGroup.eq_iff_div_mem (N := H.comap f)).mpr
      change f (x / y) ∈ H
      rw [map_div, he, div_self']
      exact H.one_mem
    exact criterion τ P _ _ (Units.ext (tauL_shortRoot_congr F n ψ hψ i j hij s t hst))
  rintro u ⟨g, hg, rfl⟩
  have he : symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
      (metaplecticIntegralProjection F n ψ hψ g) =
      symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2)) 1 :=
    hg.trans (map_one _).symm
  let lifts := congruent_integral_lifts_modTwo F n ψ hψ
    (E := metaplecticK F n ψ hψ ⧸ N) ρ hlong hshort
    (metaplecticIntegralProjection F n ψ hψ g) 1 he
  let x := lifts.choose
  let y := lifts.choose_spec.choose
  have hx := lifts.choose_spec.choose_spec.1
  have hy := lifts.choose_spec.choose_spec.2.1
  have hxy := lifts.choose_spec.choose_spec.2.2
  have compare {G B E : Type _} [Group G] [Group B] [Group E] (p : G →* B) (r : G →* E)
      (hz : ∀ g, p g = 1 → r g = 1) (g x y : G)
      (hx : p x = p g) (hy : p y = 1) (hxy : r x = r y) : r g = 1 := by
    have hd : r (g * x⁻¹) = 1 := hz _ (by rw [map_mul, map_inv, hx, mul_inv_cancel])
    rw [map_mul, map_inv] at hd
    exact (mul_inv_eq_one.mp hd).trans (hxy.trans (hz y hy))
  have hρ : ρ g = 1 := compare (metaplecticIntegralProjection F n ψ hψ) ρ hzero g x y hx hy hxy
  exact (QuotientGroup.eq_one_iff (N := N) g).mp hρ

/-- Theorem 3.2: the actual level-two image is exactly `P_J`. -/
theorem latticeWeilLevelTwoOperators_eq_pauliJ (hn : 0 < n) :
    latticeWeilLevelTwoOperators F n ψ hψ = pauliJ F n ψ hψ := by
  exact le_antisymm (levelTwo_le_pauliJ F n ψ hψ hn) (pauliJ_le_levelTwo F n ψ hψ hn)

/-- The image equality for the originally defined lifted congruence subgroup. -/
theorem metaplecticLevelTwo_tauL_image (hn : 0 < n) :
    ((metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)).map
      (tauL F n ψ hψ).asGroupHom = pauliJ F n ψ hψ := by
  have he : (metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ) =
      (metaplecticReductionTwo F n ψ hψ).ker := by
    ext g
    exact (mem_metaplecticReductionTwo_ker F n ψ hψ g).symm
  rw [he]
  exact latticeWeilLevelTwoOperators_eq_pauliJ F n ψ hψ hn

/-- Exact scalar membership in the actual congruence image, with no choice of lift. -/
theorem latticeWeilLevelTwo_scalar_iff (hn : 0 < n) (z : ℂˣ) :
    latticeScalar F n z ∈ latticeWeilLevelTwoOperators F n ψ hψ ↔
      z ^ congruenceScalarOrder F = 1 := by
  rw [latticeWeilLevelTwoOperators_eq_pauliJ F n ψ hψ hn,
    latticeScalar_mem_pauliJ_iff]

/-- Even ramification gives precisely the two scalar signs. -/
theorem latticeWeilLevelTwo_scalar_even (hn : 0 < n)
    (he : Even (ramificationIndex (Integers F))) (z : ℂˣ) :
    latticeScalar F n z ∈ latticeWeilLevelTwoOperators F n ψ hψ ↔ z = 1 ∨ z = -1 := by
  rw [latticeWeilLevelTwo_scalar_iff F n ψ hψ hn, congruenceScalarOrder, if_pos he]
  constructor
  · intro hz
    have h : (z : ℂ) ^ 2 = 1 := congrArg Units.val hz
    exact (sq_eq_one_iff.mp h).imp (fun h ↦ Units.ext h) (fun h ↦ Units.ext h)
  · rintro (rfl | rfl) <;> simp

/-- Odd ramification gives precisely the fourth roots of unity. -/
theorem latticeWeilLevelTwo_scalar_odd (hn : 0 < n)
    (he : ¬ Even (ramificationIndex (Integers F))) (z : ℂˣ) :
    latticeScalar F n z ∈ latticeWeilLevelTwoOperators F n ψ hψ ↔ z ∈ rootsOfUnity 4 ℂ := by
  rw [latticeWeilLevelTwo_scalar_iff F n ψ hψ hn, congruenceScalarOrder, if_neg he,
    mem_rootsOfUnity]

end CongruenceImage

end
end Char2Theta.Dyadic

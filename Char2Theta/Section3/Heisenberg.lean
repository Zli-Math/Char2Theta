import Char2Theta.Section2.LevelFour
import Char2Theta.Section1.Clifford

/-!
# 格 Heisenberg 群、Pauli 坐标与平方伴随（§3.1–3.2）

本文件沿用原交替配对定义 `H_L=L×𝒪`，并以坐标包含嵌入局部 Heisenberg 群。
直接构造正规子群 `N_L=2L×4𝒪` 及实际商群，不将交替 cocycle 错当作可按坐标下降。
商群向模二标签群投影，其中心由 `A=𝒪/(4)` 给出。原导子条件产生满射到 `μ₄` 的
中心特征，在 `d>1` 时不忠实。最后证明 `N_L` 的固定向量恰为 `S_L`，并将原
Schrödinger 作用限制到格空间、下降到该商群。

进一步商去中心特征核得到式 (3.1) 的 `P_full`。用模二字符配对的非退化性识别其
整个中心为 `μ₄`，由标签正合列计算阶数 `4q^(2en)`；原格表示的核恰为该中心核，
故它在 `P_full` 上诱导忠实作用，并保持原 Schrödinger 公式。

选择 `𝔽₂` 对偶基后，将实际 `P_full` 同构到已有的标准 `dn`-qubit Pauli 群，
保留中心相位及格作用。构造式 (3.2) 的有限平移、调制并证明交换关系。
原 Weil 作用正规化该 Pauli 群，其标签作用恰为辛矩阵模二约化；实际算子像
因此满射到 `Sp₂ₙ(R)`，核为原模二同余子群的像。最后构造平方映射的伴随 `T`，
证明引理 3.1 的 `im T=ϖ^⌊e/2⌋R`，并给出模二长根的平移、调制公式。
`CongruenceImage` 将上述核识别为 `P_J` 并确定标量奇偶，`CongruenceOrder` 计算其阶。
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Char2Theta.Dyadic
noncomputable section
open scoped Classical BigOperators commutatorElement

section IntegralGroups
variable (O : Type*) [CommRing O] (n : ℕ)

/-- Multiplication of the elements defining `2L×4𝒪`. -/
theorem heisenberg_deep_mul (u v : W O n) (a b : O) :
    (⟨(2 : O) • u, 4 * a⟩ : LocalHeisenberg O n) * ⟨(2 : O) • v, 4 * b⟩ =
      ⟨(2 : O) • (u + v), 4 * (a + b + pairing u v)⟩ := by
  apply BilinearExtension.ext
  · exact (smul_add (2 : O) u v).symm
  · change 4 * a + 4 * b + pairing ((2 : O) • u) ((2 : O) • v) = _
    simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring

/-- Inversion preserves `2L×4𝒪`. -/
theorem heisenberg_deep_inv (u : W O n) (a : O) :
    (⟨(2 : O) • u, 4 * a⟩ : LocalHeisenberg O n)⁻¹ = ⟨(2 : O) • (-u), 4 * (-a)⟩ := by
  apply BilinearExtension.ext
  · exact (smul_neg (2 : O) u).symm
  · change -(4 * a) + pairing ((2 : O) • u) ((2 : O) • u) = 4 * (-a)
    simp

/-- Conjugation changes the deep central coordinate by a multiple of four. -/
theorem heisenberg_deep_conj (g : LocalHeisenberg O n) (u : W O n) (a : O) :
    g * ⟨(2 : O) • u, 4 * a⟩ * g⁻¹ =
      ⟨(2 : O) • u, 4 * (a + pairing g.label u)⟩ := by
  apply BilinearExtension.ext
  · change g.label + (2 : O) • u + -g.label = _
    abel
  · change g.central + 4 * a + pairing g.label ((2 : O) • u) +
        (-g.central + pairing g.label g.label) +
        pairing (g.label + (2 : O) • u) (-g.label) = _
    simp only [pairing, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
      dotProduct_add, dotProduct_neg, neg_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring

/-- The subgroup `N_L=2L×4𝒪`, with the original alternating group law. -/
def heisenbergDeepSubgroup : Subgroup (LocalHeisenberg O n) where
  carrier := {g | ∃ u : W O n, ∃ a : O, g = ⟨(2 : O) • u, 4 * a⟩}
  one_mem' := ⟨0, 0, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, a, rfl⟩ ⟨v, b, rfl⟩
    exact ⟨u + v, a + b + pairing u v, heisenberg_deep_mul O n u v a b⟩
  inv_mem' := by
    rintro _ ⟨u, a, rfl⟩
    exact ⟨-u, -a, heisenberg_deep_inv O n u a⟩

instance heisenbergDeepSubgroup_normal : (heisenbergDeepSubgroup O n).Normal where
  conj_mem := by
    rintro _ ⟨u, a, rfl⟩ g
    exact ⟨u, a + pairing g.label u, heisenberg_deep_conj O n g u a⟩

/-- The actual quotient `H_L/N_L`. -/
abbrev LatticeHeisenbergQuotient := LocalHeisenberg O n ⧸ heisenbergDeepSubgroup O n

/-- Reduction of the two label vectors modulo `2𝒪`. -/
def heisenbergLabelReduction : LocalHeisenberg O n →* Multiplicative (W (R O) n) where
  toFun g := Multiplicative.ofAdd
    (fun i ↦ Ideal.Quotient.mk (rationalIdeal O 2) (g.label.1 i),
     fun i ↦ Ideal.Quotient.mk (rationalIdeal O 2) (g.label.2 i))
  map_one' := by apply Prod.ext <;> funext i <;> exact map_zero _
  map_mul' g h := by apply Prod.ext <;> funext i <;> exact map_add _ _ _

/-- Deep elements have zero mod-two label. -/
theorem heisenbergDeep_le_label_ker :
    heisenbergDeepSubgroup O n ≤ (heisenbergLabelReduction O n).ker := by
  rintro _ ⟨u, a, rfl⟩
  change (heisenbergLabelReduction O n ⟨(2 : O) • u, 4 * a⟩).toAdd = 0
  apply Prod.ext <;> funext i <;> apply Ideal.Quotient.eq_zero_iff_mem.mpr
  · exact Ideal.mem_span_singleton.mpr ⟨u.1 i, rfl⟩
  · exact Ideal.mem_span_singleton.mpr ⟨u.2 i, rfl⟩

/-- The label map on the actual quotient. -/
def latticeHeisenbergLabel : LatticeHeisenbergQuotient O n →* Multiplicative (W (R O) n) :=
  QuotientGroup.lift _ (heisenbergLabelReduction O n) (heisenbergDeep_le_label_ker O n)

/-- A central element belongs to `N_L` precisely for a central coordinate in `4𝒪`. -/
theorem heisenberg_center_mem_deep (a : O) :
    (BilinearExtension.ofCenter a : LocalHeisenberg O n) ∈ heisenbergDeepSubgroup O n ↔
      a ∈ rationalIdeal O 4 := by
  constructor
  · rintro ⟨u, b, hb⟩
    exact Ideal.mem_span_singleton.mpr ⟨b, congrArg BilinearExtension.central hb⟩
  · intro ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨0, b, ?_⟩
    apply BilinearExtension.ext
    · simp [BilinearExtension.ofCenter]
    · exact hb

/-- The central inclusion from `A=𝒪/(4)` into the original Heisenberg quotient. -/
def latticeHeisenbergCenter : Multiplicative (A O) →* LatticeHeisenbergQuotient O n :=
  (QuotientAddGroup.lift (rationalIdeal O 4).toAddSubgroup
    (((QuotientGroup.mk' (heisenbergDeepSubgroup O n)).comp
      BilinearExtension.centerHom).toAdditive) (by
        intro a ha
        exact (QuotientGroup.eq_one_iff _).mpr
          ((heisenberg_center_mem_deep O n a).mpr ha))).toMultiplicative

/-- The center map agrees with the original central coordinate. -/
theorem latticeHeisenbergCenter_mk (a : O) :
    latticeHeisenbergCenter O n (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal O 4) a)) =
      QuotientGroup.mk' (heisenbergDeepSubgroup O n) (BilinearExtension.ofCenter a) := by
  rfl

/-- No central element of `A` is lost in the first quotient. -/
theorem latticeHeisenbergCenter_injective : Function.Injective (latticeHeisenbergCenter O n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective a.toAdd
  have he : a = Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal O 4) t) := ht.symm
  rw [he, latticeHeisenbergCenter_mk] at ha
  have hm := (heisenberg_center_mem_deep O n t).mp ((QuotientGroup.eq_one_iff _).mp ha)
  exact he.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm)

/-- Every mod-two label occurs in `H_L/N_L`. -/
theorem latticeHeisenbergLabel_surjective : Function.Surjective (latticeHeisenbergLabel O n) := by
  intro a
  choose u hu using fun i ↦ Ideal.Quotient.mk_surjective (a.toAdd.1 i)
  choose v hv using fun i ↦ Ideal.Quotient.mk_surjective (a.toAdd.2 i)
  refine ⟨QuotientGroup.mk' (heisenbergDeepSubgroup O n) ⟨(u, v), 0⟩, ?_⟩
  apply Prod.ext <;> funext i
  · exact hu i
  · exact hv i

/-- The kernel of the label projection is exactly the central copy of `A`. -/
theorem latticeHeisenberg_exact :
    (latticeHeisenbergLabel O n).ker = (latticeHeisenbergCenter O n).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergDeepSubgroup O n) x
    change heisenbergLabelReduction O n g = 1 at hx
    have hx1 (i : Fin n) : ∃ a : O, g.label.1 i = 2 * a :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg (fun v : Multiplicative (W (R O) n) ↦ v.toAdd.1 i) hx))
    have hx2 (i : Fin n) : ∃ a : O, g.label.2 i = 2 * a :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg (fun v : Multiplicative (W (R O) n) ↦ v.toAdd.2 i) hx))
    choose u hu using hx1
    choose v hv using hx2
    have hg : g = BilinearExtension.ofCenter g.central *
        (⟨(2 : O) • (u, v), 0⟩ : LocalHeisenberg O n) := by
      apply BilinearExtension.ext
      · apply Prod.ext <;> funext i
        · simpa using hu i
        · simpa using hv i
      · change g.central = g.central + 0 + pairing 0 ((2 : O) • (u, v))
        simp [pairing]
    refine ⟨Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal O 4) g.central), ?_⟩
    rw [latticeHeisenbergCenter_mk]
    conv_rhs => rw [hg, map_mul]
    have hn : QuotientGroup.mk' (heisenbergDeepSubgroup O n)
        (⟨(2 : O) • (u, v), 0⟩ : LocalHeisenberg O n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨(u, v), 0, by simp⟩
    rw [hn, mul_one]
  · rintro _ ⟨a, rfl⟩
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective a.toAdd
    have he : a = Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal O 4) t) := ht.symm
    rw [he, latticeHeisenbergCenter_mk]
    change heisenbergLabelReduction O n (BilinearExtension.ofCenter t) = 1
    apply Prod.ext <;> funext i <;> exact map_zero _

/-- The copy of `A` is central. -/
theorem latticeHeisenbergCenter_central (a : Multiplicative (A O))
    (g : LatticeHeisenbergQuotient O n) : Commute (latticeHeisenbergCenter O n a) g := by
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective a.toAdd
  have he : a = Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal O 4) t) := ht.symm
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergDeepSubgroup O n) g
  rw [he, latticeHeisenbergCenter_mk]
  exact (BilinearExtension.ofCenter_commute t h).map _

end IntegralGroups

section DyadicGroups
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] (n : ℕ)

/-- The integral-coordinate model of the original subgroup `H_L=L×𝒪`. -/
abbrev IntegralHeisenberg := LocalHeisenberg (Integers F) n

/-- Coordinate inclusion of `H_L` into the original local Heisenberg group. -/
def integralHeisenbergInclusion : IntegralHeisenberg F n →* LocalHeisenberg F n where
  toFun g := ⟨(fun i ↦ (g.label.1 i : F), fun i ↦ (g.label.2 i : F)), (g.central : F)⟩
  map_one' := by ext <;> simp
  map_mul' g h := by
    apply BilinearExtension.ext
    · apply Prod.ext <;> funext i <;> exact map_add (Integers F).val _ _
    · change ((g.central + h.central + pairing g.label h.label : Integers F) : F) =
        (g.central : F) + (h.central : F) +
          pairing ((fun i ↦ (g.label.1 i : F)), (fun i ↦ (g.label.2 i : F)))
            ((fun i ↦ (h.label.1 i : F)), (fun i ↦ (h.label.2 i : F)))
      simp [pairing, dotProduct]

/-- The integral-coordinate inclusion is faithful. -/
theorem integralHeisenbergInclusion_injective :
    Function.Injective (integralHeisenbergInclusion F n) := by
  intro g h he
  apply BilinearExtension.ext
  · apply Prod.ext <;> funext i <;> apply Subtype.val_injective
    · exact congrArg (fun k : LocalHeisenberg F n ↦ k.label.1 i) he
    · exact congrArg (fun k : LocalHeisenberg F n ↦ k.label.2 i) he
  · exact Subtype.val_injective (congrArg BilinearExtension.central he)

/-- Its image is exactly the elements with integral label and central coordinates. -/
theorem mem_integralHeisenbergInclusion_range (g : LocalHeisenberg F n) :
    g ∈ (integralHeisenbergInclusion F n).range ↔
      (∀ i, g.label.1 i ∈ Integers F) ∧ (∀ i, g.label.2 i ∈ Integers F) ∧
        g.central ∈ Integers F := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨fun i ↦ (h.label.1 i).property, fun i ↦ (h.label.2 i).property, h.central.property⟩
  · rintro ⟨hx, hy, ht⟩
    exact ⟨⟨(fun i ↦ ⟨g.label.1 i, hx i⟩, fun i ↦ ⟨g.label.2 i, hy i⟩),
      ⟨g.central, ht⟩⟩, rfl⟩

/-- Cancellation of the rational integer two identifies the relevant ideals. -/
theorem two_mul_mem_four_iff (a : Integers F) :
    2 * a ∈ rationalIdeal (Integers F) 4 ↔ a ∈ rationalIdeal (Integers F) 2 := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b, mul_left_cancel₀ (by norm_num : (2 : Integers F) ≠ 0) ?_⟩
    calc
      2 * a = 4 * b := hb
      _ = 2 * (2 * b) := by ring
  · intro ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact Ideal.mem_span_singleton.mpr ⟨b, by ring⟩

/-- The center of the first quotient is exactly `A`, including in ramified extensions. -/
theorem latticeHeisenberg_center_eq :
    Subgroup.center (LatticeHeisenbergQuotient (Integers F) n) =
      (latticeHeisenbergCenter (Integers F) n).range := by
  apply le_antisymm
  · intro x hx
    rw [← latticeHeisenberg_exact]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (heisenbergDeepSubgroup (Integers F) n) x
    let q := QuotientGroup.mk' (heisenbergDeepSubgroup (Integers F) n)
    have hp (v : W (Integers F) n) :
        2 * pairing g.label v ∈ rationalIdeal (Integers F) 4 := by
      let h : IntegralHeisenberg F n := ⟨v, 0⟩
      have hc : Commute (q g) (q h) :=
        (Subgroup.mem_center_iff.mp hx (q h)).symm
      have he : q (g * h * g⁻¹ * h⁻¹) = 1 :=
        (map_commutatorElement q g h).trans hc.commutator_eq
      rw [BilinearExtension.commutator] at he
      have hm := (heisenberg_center_mem_deep (Integers F) n _).mp
        ((QuotientGroup.eq_one_iff _).mp he)
      change pairing g.label v - pairing v g.label ∈ rationalIdeal (Integers F) 4 at hm
      simpa only [pairing_skew v g.label, sub_neg_eq_add, ← two_mul] using hm
    change heisenbergLabelReduction (Integers F) n g = 1
    apply Prod.ext <;> funext i <;> apply Ideal.Quotient.eq_zero_iff_mem.mpr <;>
      apply (two_mul_mem_four_iff F _).mp
    · simpa [pairing, dotProduct, Pi.single_apply] using hp (0, Pi.single i 1)
    · simpa [pairing, dotProduct, Pi.single_apply] using
        (rationalIdeal (Integers F) 4).neg_mem (hp (Pi.single i 1, 0))
  · rintro _ ⟨a, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun g ↦
      (latticeHeisenbergCenter_central (Integers F) n a g).eq.symm

variable [FiniteDimensional ℚ_[2] F]

/-- The first Heisenberg quotient is finite. -/
instance latticeHeisenbergQuotient_finite : Finite (LatticeHeisenbergQuotient (Integers F) n) := by
  letI : Fintype (Multiplicative (A (Integers F))) := Fintype.ofFinite _
  letI : Fintype (Multiplicative (W (R (Integers F)) n)) := Fintype.ofFinite _
  letI := Group.fintypeOfKerEqRange (latticeHeisenbergCenter (Integers F) n)
    (latticeHeisenbergLabel (Integers F) n) (latticeHeisenberg_exact (Integers F) n)
  infer_instance

variable (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The original central character, with its exact codomain `μ₄`. -/
def latticeCentralCharacter : Multiplicative (A (Integers F)) →* rootsOfUnity 4 ℂ where
  toFun a := ⟨conductorCharacter F ψ hψ a.toAdd, by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a.toAdd
    rw [mem_rootsOfUnity, ← hx, conductorCharacter_mk]
    exact integral_value_pow_four (Integers F).toSubring ψ hψ x⟩
  map_one' := Subtype.ext (AddChar.map_zero_eq_one _)
  map_mul' a b := Subtype.ext (AddChar.map_add_eq_mul _ _ _)

/-- The central character is onto all four complex roots of unity. -/
theorem latticeCentralCharacter_surjective :
    Function.Surjective (latticeCentralCharacter F ψ hψ) := by
  let χ := conductorCharacter F ψ hψ
  have hex : ∃ b : A (Integers F), χ (2 * b) ≠ 1 := by
    by_contra h
    push Not at h
    exact two_ne_zero_in_A F ((conductorCharacter_annihilator F ψ hψ 2).mp h)
  obtain ⟨b, hb⟩ := hex
  have hu2 : χ b ^ 2 ≠ 1 := by
    intro h
    apply hb
    simpa only [two_mul, AddChar.map_add_eq_mul, ← pow_two] using h
  have hu4 : χ b ^ 4 = 1 :=
    (mem_rootsOfUnity 4 (χ b)).mp (latticeCentralCharacter F ψ hψ
      (Multiplicative.ofAdd b)).property
  have hu1 : χ b ≠ 1 := fun h ↦ hu2 (by rw [h, one_pow])
  have hprim : IsPrimitiveRoot (χ b) 4 := by
    apply (IsPrimitiveRoot.iff (by decide : 0 < 4)).mpr
    refine ⟨hu4, ?_⟩
    intro j hj hj4
    interval_cases j
    · simpa using hu1
    · exact hu2
    · intro h3
      apply hu1
      have he : χ b ^ 4 = χ b ^ 3 * χ b := by group
      rw [he, h3, one_mul] at hu4
      exact hu4
  intro z
  obtain ⟨j, _, hj⟩ := hprim.eq_pow_of_mem_rootsOfUnity z.property
  refine ⟨Multiplicative.ofAdd (j • b), Subtype.ext ?_⟩
  change χ (j • b) = z.val
  rw [AddChar.map_nsmul_eq_pow, hj]

/-- For `d>1`, the central character of `A` is not faithful. -/
theorem latticeCentralCharacter_not_injective (hd : 1 < degree F) :
    ¬ Function.Injective (latticeCentralCharacter F ψ hψ) := by
  intro h
  apply A_character_not_injective F hd (conductorCharacter F ψ hψ)
  intro a b hab
  have he : latticeCentralCharacter F ψ hψ (Multiplicative.ofAdd a) =
      latticeCentralCharacter F ψ hψ (Multiplicative.ofAdd b) := Subtype.ext hab
  exact congrArg Multiplicative.toAdd (h he)

end DyadicGroups

section LatticeAction
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The original Schrödinger representation restricted along the integral inclusion. -/
def integralHeisenbergRepresentation :
    Representation ℂ (IntegralHeisenberg F n) (SchwartzBruhat (Fin n → F)) :=
  (localSchrodingerRepresentation F n ψ hψ).comp (integralHeisenbergInclusion F n)

/-- The full deep subgroup has exactly the original lattice space as its fixed vectors. -/
theorem heisenbergDeep_fixed_iff (f : SchwartzBruhat (Fin n → F)) :
    (∀ g : heisenbergDeepSubgroup (Integers F) n,
      integralHeisenbergRepresentation F n ψ hψ g.val f = f) ↔ f ∈ LocalLatticeSpace F n := by
  have htwo : ((2 : Integers F) : F) = 2 := by norm_cast
  have hfour : ((4 : Integers F) : F) = 4 := by norm_cast
  constructor
  · intro hf
    apply (mem_lattice_iff_heisenberg_fixed F n ψ hψ f).mpr
    intro u v
    let g : IntegralHeisenberg F n := ⟨(2 : Integers F) • (u, v), 0⟩
    have hg : g ∈ heisenbergDeepSubgroup (Integers F) n := ⟨(u, v), 0, by simp [g]⟩
    have he := hf ⟨g, hg⟩
    change localSchrodinger F n ψ hψ (integralHeisenbergInclusion F n g) f = f at he
    simpa [integralHeisenbergInclusion, latticeHeisenbergElement, g, smul_eq_mul, htwo] using he
  · intro hf g
    obtain ⟨u, a, ha⟩ := g.property
    change localSchrodinger F n ψ hψ (integralHeisenbergInclusion F n g.val) f = f
    rw [ha]
    have he : integralHeisenbergInclusion F n ⟨(2 : Integers F) • u, 4 * a⟩ =
        BilinearExtension.ofCenter (4 * (a : F)) * latticeHeisenbergElement F n u.1 u.2 := by
      apply BilinearExtension.ext
      · apply Prod.ext <;> funext i <;>
          simp [integralHeisenbergInclusion, latticeHeisenbergElement, smul_eq_mul, htwo]
      · change ((4 * a : Integers F) : F) = 4 * (a : F) + 0 +
          pairing 0 ((fun i ↦ 2 * (u.1 i : F)), (fun i ↦ 2 * (u.2 i : F)))
        simp [pairing, hfour]
    rw [he, localSchrodinger_mul,
      (mem_lattice_iff_heisenberg_fixed F n ψ hψ f).mp hf u.1 u.2,
      localSchrodinger_center, trivial_on_four (Integers F).toSubring ψ hψ a,
      Units.val_one, one_smul]

/-- Integral Heisenberg operators preserve the original local lattice model. -/
theorem integralHeisenberg_lattice_stable (g : IntegralHeisenberg F n)
    (f : SchwartzBruhat (Fin n → F)) (hf : f ∈ LocalLatticeSpace F n) :
    integralHeisenbergRepresentation F n ψ hψ g f ∈ LocalLatticeSpace F n := by
  apply (heisenbergDeep_fixed_iff F n ψ hψ _).mp
  intro h
  let ρ := integralHeisenbergRepresentation F n ψ hψ
  have hm : g⁻¹ * h.val * g ∈ heisenbergDeepSubgroup (Integers F) n := by
    simpa only [inv_inv] using
      (heisenbergDeepSubgroup_normal (Integers F) n).conj_mem h.val h.property g⁻¹
  have hfix := (heisenbergDeep_fixed_iff F n ψ hψ f).mpr hf ⟨g⁻¹ * h.val * g, hm⟩
  change ρ h.val (ρ g f) = ρ g f
  calc
    ρ h.val (ρ g f) = ρ (h.val * g) f := by rw [map_mul]; rfl
    _ = ρ (g * (g⁻¹ * h.val * g)) f := by congr 2; group
    _ = ρ g (ρ (g⁻¹ * h.val * g) f) := by rw [map_mul]; rfl
    _ = ρ g f := congrArg (ρ g) hfix

/-- The invariant lattice subspace for the original integral Schrödinger action. -/
def heisenbergLatticeSubrepresentation :
    Subrepresentation (integralHeisenbergRepresentation F n ψ hψ) :=
  ⟨LocalLatticeSpace F n, fun g f hf ↦ integralHeisenberg_lattice_stable F n ψ hψ g f hf⟩

/-- The original Heisenberg action on `S_L`. -/
def heisenbergLatticeRepresentation :
    Representation ℂ (IntegralHeisenberg F n) (LocalLatticeSpace F n) :=
  (heisenbergLatticeSubrepresentation F n ψ hψ).toRepresentation

/-- Every element of `N_L` acts trivially on `S_L`. -/
theorem heisenbergDeep_le_lattice_ker :
    heisenbergDeepSubgroup (Integers F) n ≤ (heisenbergLatticeRepresentation F n ψ hψ).ker := by
  intro g hg
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact (heisenbergDeep_fixed_iff F n ψ hψ f.val).mpr f.property ⟨g, hg⟩

/-- The actual lattice action descends to `H_L/N_L`. -/
def latticeHeisenbergRepresentation :
    Representation ℂ (LatticeHeisenbergQuotient (Integers F) n) (LocalLatticeSpace F n) :=
  QuotientGroup.lift _ (heisenbergLatticeRepresentation F n ψ hψ)
    (heisenbergDeep_le_lattice_ker F n ψ hψ)

/-- Pullback is the original Schrödinger operator on the original lattice functions. -/
theorem latticeHeisenbergRepresentation_mk (g : IntegralHeisenberg F n)
    (f : LocalLatticeSpace F n) :
    (latticeHeisenbergRepresentation F n ψ hψ
      (QuotientGroup.mk' (heisenbergDeepSubgroup (Integers F) n) g) f).val =
      localSchrodinger F n ψ hψ (integralHeisenbergInclusion F n g) f.val := by
  rfl

/-- The central copy of `A` acts by the original character `χ(t)=ψ(t)`. -/
theorem latticeHeisenbergRepresentation_center (a : Multiplicative (A (Integers F)))
    (f : LocalLatticeSpace F n) :
    latticeHeisenbergRepresentation F n ψ hψ (latticeHeisenbergCenter (Integers F) n a) f =
      ((latticeCentralCharacter F ψ hψ a).val : ℂ) • f := by
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective a.toAdd
  have he : a = Multiplicative.ofAdd
      (Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t) := ht.symm
  rw [he, latticeHeisenbergCenter_mk]
  apply Subtype.ext
  rw [latticeHeisenbergRepresentation_mk]
  exact localSchrodinger_center F n ψ hψ (t : F) f.val

end LatticeAction

section FullPauliGroup
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The kernel of the original central character, embedded in `H_L/N_L`. -/
def heisenbergCentralKernel : Subgroup (LatticeHeisenbergQuotient (Integers F) n) :=
  (latticeCentralCharacter F ψ hψ).ker.map (latticeHeisenbergCenter (Integers F) n)

instance heisenbergCentralKernel_normal : (heisenbergCentralKernel F n ψ hψ).Normal := by
  constructor
  rintro g ⟨a, ha, rfl⟩ h
  have hc := latticeHeisenbergCenter_central (Integers F) n a h
  rw [← hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  exact ⟨a, ha, rfl⟩

/-- The further quotient in (3.1), by the kernel of the actual central character. -/
abbrev FullPauli :=
  LatticeHeisenbergQuotient (Integers F) n ⧸ heisenbergCentralKernel F n ψ hψ

/-- The central `μ₄` of the further quotient, factored through the original character. -/
def fullPauliCenter : rootsOfUnity 4 ℂ →* FullPauli F n ψ hψ :=
  (latticeCentralCharacter F ψ hψ).liftOfSurjective
    (latticeCentralCharacter_surjective F ψ hψ)
    ⟨(QuotientGroup.mk' (heisenbergCentralKernel F n ψ hψ)).comp
      (latticeHeisenbergCenter (Integers F) n), by
      intro a ha
      exact (QuotientGroup.eq_one_iff _).mpr ⟨a, ha, rfl⟩⟩

/-- The central embedding agrees with the original `A`-valued center. -/
theorem fullPauliCenter_character (a : Multiplicative (A (Integers F))) :
    fullPauliCenter F n ψ hψ (latticeCentralCharacter F ψ hψ a) =
      QuotientGroup.mk' (heisenbergCentralKernel F n ψ hψ)
        (latticeHeisenbergCenter (Integers F) n a) := by
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

omit [FiniteDimensional ℚ_[2] F] in
/-- Membership in the embedded kernel is exactly triviality of the original character. -/
theorem latticeHeisenbergCenter_mem_centralKernel (a : Multiplicative (A (Integers F))) :
    latticeHeisenbergCenter (Integers F) n a ∈ heisenbergCentralKernel F n ψ hψ ↔
      latticeCentralCharacter F ψ hψ a = 1 := by
  constructor
  · rintro ⟨b, hb, he⟩
    have hba := latticeHeisenbergCenter_injective (Integers F) n he
    exact hba ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- All four central scalars remain distinct in the further quotient. -/
theorem fullPauliCenter_injective : Function.Injective (fullPauliCenter F n ψ hψ) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  obtain ⟨a, rfl⟩ := latticeCentralCharacter_surjective F ψ hψ z
  rw [fullPauliCenter_character] at hz
  exact (latticeHeisenbergCenter_mem_centralKernel F n ψ hψ a).mp
    ((QuotientGroup.eq_one_iff _).mp hz)

/-- Labels modulo `2𝒪` descend through the central kernel. -/
def fullPauliLabel : FullPauli F n ψ hψ →* Multiplicative (W (R (Integers F)) n) :=
  QuotientGroup.lift _ (latticeHeisenbergLabel (Integers F) n) (by
    rintro x ⟨a, ha, rfl⟩
    rw [latticeHeisenberg_exact]
    exact ⟨a, rfl⟩)

omit [FiniteDimensional ℚ_[2] F] in
/-- Every reduced label occurs in `P_full`. -/
theorem fullPauliLabel_surjective : Function.Surjective (fullPauliLabel F n ψ hψ) := by
  exact QuotientGroup.lift_surjective_of_surjective _ _
    (latticeHeisenbergLabel_surjective (Integers F) n) _

/-- The label kernel in (3.1) is precisely the embedded `μ₄`. -/
theorem fullPauli_exact :
    (fullPauliLabel F n ψ hψ).ker = (fullPauliCenter F n ψ hψ).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergCentralKernel F n ψ hψ) x
    change g ∈ (latticeHeisenbergLabel (Integers F) n).ker at hx
    rw [latticeHeisenberg_exact] at hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨latticeCentralCharacter F ψ hψ a, fullPauliCenter_character F n ψ hψ a⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := latticeCentralCharacter_surjective F ψ hψ z
    rw [fullPauliCenter_character]
    change latticeHeisenbergCenter (Integers F) n a ∈
      (latticeHeisenbergLabel (Integers F) n).ker
    rw [latticeHeisenberg_exact]
    exact ⟨a, rfl⟩

/-- The four scalar elements commute with the entire further quotient. -/
theorem fullPauliCenter_central (z : rootsOfUnity 4 ℂ) (g : FullPauli F n ψ hψ) :
    Commute (fullPauliCenter F n ψ hψ z) g := by
  obtain ⟨a, rfl⟩ := latticeCentralCharacter_surjective F ψ hψ z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergCentralKernel F n ψ hψ) g
  rw [fullPauliCenter_character]
  exact (latticeHeisenbergCenter_central (Integers F) n a x).map _

omit [FiniteDimensional ℚ_[2] F] in
/-- The character commutator pairing has trivial radical on the reduced labels. -/
theorem latticeHeisenberg_commutator_detects_label
    (g : LatticeHeisenbergQuotient (Integers F) n) :
    (∀ h, ⁅g, h⁆ ∈ heisenbergCentralKernel F n ψ hψ) ↔
      latticeHeisenbergLabel (Integers F) n g = 1 := by
  constructor
  · intro hg
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (heisenbergDeepSubgroup (Integers F) n) g
    let q := QuotientGroup.mk' (heisenbergDeepSubgroup (Integers F) n)
    have hp (v : W (Integers F) n) : ψ (2 * ((pairing g.label v : Integers F) : F)) = 1 := by
      let h : IntegralHeisenberg F n := ⟨v, 0⟩
      have he := hg (q h)
      rw [← map_commutatorElement, commutatorElement_def, BilinearExtension.commutator] at he
      change q (BilinearExtension.ofCenter
        (pairing g.label v - pairing v g.label)) ∈ _ at he
      rw [pairing_skew v g.label, sub_neg_eq_add, ← two_mul,
        ← latticeHeisenbergCenter_mk, latticeHeisenbergCenter_mem_centralKernel] at he
      have hu := congrArg Subtype.val he
      change ψ ((2 * pairing g.label v : Integers F) : F) = 1 at hu
      have htwo : ((2 : Integers F) : F) = 2 := by norm_cast
      simpa only [Subalgebra.coe_mul, htwo] using hu
    change heisenbergLabelReduction (Integers F) n g = 1
    apply Prod.ext <;> funext i
    · change Ideal.Quotient.mk (rationalIdeal (Integers F) 2) (g.label.1 i) = 0
      apply (characterModTwo_annihilator F ψ hψ _).mp
      intro b
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, characterModTwo_mk]
      simpa [pairing, dotProduct, Pi.single_apply] using hp (0, Pi.single i y)
    · change Ideal.Quotient.mk (rationalIdeal (Integers F) 2) (g.label.2 i) = 0
      apply (characterModTwo_annihilator F ψ hψ _).mp
      intro b
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, characterModTwo_mk]
      have he := hp (Pi.single i y, 0)
      have hn := congrArg Inv.inv he
      simpa [pairing, dotProduct, Pi.single_apply, mul_comm, ← mul_neg,
        ← AddChar.map_neg_eq_inv] using hn
  · intro hg h
    have hm : g ∈ (latticeHeisenbergLabel (Integers F) n).ker := hg
    rw [latticeHeisenberg_exact] at hm
    obtain ⟨a, rfl⟩ := hm
    rw [(latticeHeisenbergCenter_central (Integers F) n a h).commutator_eq]
    exact Subgroup.one_mem _

/-- Quotienting by the character kernel introduces no additional central labels. -/
theorem fullPauli_center_eq :
    Subgroup.center (FullPauli F n ψ hψ) = (fullPauliCenter F n ψ hψ).range := by
  apply le_antisymm
  · intro x hx
    rw [← fullPauli_exact]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergCentralKernel F n ψ hψ) x
    apply (latticeHeisenberg_commutator_detects_label F n ψ hψ g).mp
    intro h
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' (heisenbergCentralKernel F n ψ hψ)) ⁅g, h⁆ = 1
    rw [map_commutatorElement]
    have hc : Commute
        ((QuotientGroup.mk' (heisenbergCentralKernel F n ψ hψ)) g)
        ((QuotientGroup.mk' (heisenbergCentralKernel F n ψ hψ)) h) :=
      (Subgroup.mem_center_iff.mp hx _).symm
    exact hc.commutator_eq
  · rintro _ ⟨z, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun g ↦
      (fullPauliCenter_central F n ψ hψ z g).eq.symm

/-- The identification of the entire center in (3.1). -/
def fullPauliCenterEquiv : rootsOfUnity 4 ℂ ≃* Subgroup.center (FullPauli F n ψ hψ) :=
  (MonoidHom.ofInjective (fullPauliCenter_injective F n ψ hψ)).trans
    (MulEquiv.subgroupCongr (fullPauli_center_eq F n ψ hψ).symm)

/-- The order of the actual further quotient in (3.1), also for ramified fields. -/
theorem card_fullPauli : Nat.card (FullPauli F n ψ hψ) =
    4 * residueCard F ^ (2 * ramificationIndex (Integers F) * n) := by
  let p := fullPauliLabel F n ψ hψ
  have hk : Nat.card p.ker = 4 := by
    rw [fullPauli_exact, ← Nat.card_congr
      (MonoidHom.ofInjective (fullPauliCenter_injective F n ψ hψ)).toEquiv]
    exact Complex.card_rootsOfUnity 4
  have hr : Nat.card p.range = Nat.card (Multiplicative (W (R (Integers F)) n)) :=
    Nat.card_congr (MulEquiv.ofBijective p.range.subtype
      ⟨Subtype.val_injective, fun x ↦ by
        obtain ⟨y, rfl⟩ := fullPauliLabel_surjective F n ψ hψ x
        exact ⟨⟨p y, ⟨y, rfl⟩⟩, rfl⟩⟩).toEquiv
  rw [← p.ker.card_mul_index, Subgroup.index_ker, hk, hr]
  congr 1
  change Nat.card ((Fin n → R (Integers F)) × (Fin n → R (Integers F))) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, card_R, ← pow_add, ← pow_mul]
  congr 1
  ring

end FullPauliGroup

section FullPauliAction
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Scalar triviality on the original lattice space detects the original central kernel. -/
theorem latticeHeisenbergRepresentation_center_eq_one
    (a : Multiplicative (A (Integers F))) :
    latticeHeisenbergRepresentation F n ψ hψ (latticeHeisenbergCenter (Integers F) n a) = 1 ↔
      latticeCentralCharacter F ψ hψ a = 1 := by
  constructor
  · intro he
    let f := latticeDelta F n 0
    have hf := DFunLike.congr_fun he f
    rw [latticeHeisenbergRepresentation_center] at hf
    have hv := congrArg (fun u : LocalLatticeSpace F n ↦
      u.val.val (integralVector F n 0)) hf
    have hz : reduceVector F n 0 = 0 := by
      ext i
      exact map_zero (Ideal.Quotient.mk _)
    have hc : ((latticeCentralCharacter F ψ hψ a).val : ℂ) = 1 := by
      simpa [f, latticeDelta_integralVector, hz] using hv
    exact Subtype.ext (Units.ext hc)
  · intro ha
    apply LinearMap.ext
    intro f
    rw [latticeHeisenbergRepresentation_center, ha]
    simp

/-- The kernel of the actual lattice action is exactly the central character kernel. -/
theorem latticeHeisenbergRepresentation_ker :
    (latticeHeisenbergRepresentation F n ψ hψ).ker =
      heisenbergCentralKernel F n ψ hψ := by
  apply le_antisymm
  · intro g hg
    have hl : latticeHeisenbergLabel (Integers F) n g = 1 := by
      apply (latticeHeisenberg_commutator_detects_label F n ψ hψ g).mp
      intro h
      have hc : ⁅g, h⁆ ∈ (latticeHeisenbergLabel (Integers F) n).ker := by
        change latticeHeisenbergLabel (Integers F) n ⁅g, h⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm _ _
      rw [latticeHeisenberg_exact] at hc
      obtain ⟨a, ha⟩ := hc
      rw [← ha, latticeHeisenbergCenter_mem_centralKernel]
      apply (latticeHeisenbergRepresentation_center_eq_one F n ψ hψ a).mp
      rw [ha]
      change latticeHeisenbergRepresentation F n ψ hψ (g * h * g⁻¹ * h⁻¹) = 1
      have hgi : g⁻¹ ∈ (latticeHeisenbergRepresentation F n ψ hψ).ker :=
        Subgroup.inv_mem _ hg
      rw [map_mul, map_mul, map_mul, hg, hgi, one_mul, mul_one, ← map_mul,
        mul_inv_cancel, map_one]
    have hm : g ∈ (latticeHeisenbergLabel (Integers F) n).ker := hl
    rw [latticeHeisenberg_exact] at hm
    obtain ⟨a, rfl⟩ := hm
    exact (latticeHeisenbergCenter_mem_centralKernel F n ψ hψ a).mpr
      ((latticeHeisenbergRepresentation_center_eq_one F n ψ hψ a).mp hg)
  · rintro g ⟨a, ha, rfl⟩
    exact (latticeHeisenbergRepresentation_center_eq_one F n ψ hψ a).mpr ha

/-- The actual Schrödinger lattice action factors through `P_full`. -/
def fullPauliRepresentation : Representation ℂ (FullPauli F n ψ hψ) (LocalLatticeSpace F n) :=
  QuotientGroup.lift _ (latticeHeisenbergRepresentation F n ψ hψ)
    (latticeHeisenbergRepresentation_ker F n ψ hψ).symm.le

/-- The descended action is faithful, so (3.1) describes the actual operator group. -/
theorem fullPauliRepresentation_injective :
    Function.Injective (fullPauliRepresentation F n ψ hψ) := by
  exact (QuotientGroup.injective_lift_iff _ _ _).mpr
    (latticeHeisenbergRepresentation_ker F n ψ hψ).symm

/-- Pullback to `H_L` recovers the original Schrödinger operator on lattice functions. -/
theorem fullPauliRepresentation_mk (g : IntegralHeisenberg F n) (f : LocalLatticeSpace F n) :
    (fullPauliRepresentation F n ψ hψ
      (QuotientGroup.mk' (heisenbergCentralKernel F n ψ hψ)
        (QuotientGroup.mk' (heisenbergDeepSubgroup (Integers F) n) g)) f).val =
      localSchrodinger F n ψ hψ (integralHeisenbergInclusion F n g) f.val := by
  rfl

/-- The central `μ₄` acts by its literal complex scalars on `S_L`. -/
theorem fullPauliRepresentation_center (z : rootsOfUnity 4 ℂ) (f : LocalLatticeSpace F n) :
    fullPauliRepresentation F n ψ hψ (fullPauliCenter F n ψ hψ z) f = (z.val : ℂ) • f := by
  obtain ⟨a, rfl⟩ := latticeCentralCharacter_surjective F ψ hψ z
  rw [fullPauliCenter_character]
  exact latticeHeisenbergRepresentation_center F n ψ hψ a f

end FullPauliAction

section PauliCoordinates
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The binary exponent of the original character on `2𝒪`, before bundling linearity. -/
def binaryCharacterValue (a : R (Integers F)) : F₂ :=
  if characterModTwo F ψ hψ a = 1 then 0 else 1

/-- The sign convention in (3.2) is determined by the original conductor character. -/
theorem binaryCharacterValue_spec (a : R (Integers F)) :
    sign (binaryCharacterValue F ψ hψ a) = (characterModTwo F ψ hψ a : ℂ) := by
  by_cases ha : characterModTwo F ψ hψ a = 1
  · simp [binaryCharacterValue, ha]
  · have hs : (characterModTwo F ψ hψ a : ℂ) ^ 2 = 1 := by
      rw [pow_two, ← Units.val_mul, ← AddChar.map_add_eq_mul]
      simp [CharTwo.add_self_eq_zero]
    rcases sq_eq_one_iff.mp hs with h | h
    · exact False.elim (ha (Units.ext h))
    · simpa [binaryCharacterValue, ha] using h.symm

/-- The exponent is additive, including when `R` is not a field. -/
theorem binaryCharacterValue_add (a b : R (Integers F)) :
    binaryCharacterValue F ψ hψ (a + b) =
      binaryCharacterValue F ψ hψ a + binaryCharacterValue F ψ hψ b := by
  apply sign_injective
  rw [sign_add, binaryCharacterValue_spec, binaryCharacterValue_spec,
    binaryCharacterValue_spec, AddChar.map_add_eq_mul, Units.val_mul]

/-- The functional `λ : R → 𝔽₂` used in (3.2). -/
def binaryCharacter : R (Integers F) →ₗ[F₂] F₂ :=
  (show R (Integers F) →+ F₂ from
    { toFun := binaryCharacterValue F ψ hψ
      map_zero' := by simp [binaryCharacterValue]
      map_add' := binaryCharacterValue_add F ψ hψ }).toZModLinearMap 2

/-- The binary multiplicative pairing, on `Rⁿ`. -/
def binaryLatticePairing (n : ℕ) : LinearMap.BilinForm F₂ (Fin n → R (Integers F)) :=
  LinearMap.mk₂ F₂ (fun a b ↦ binaryCharacter F ψ hψ (dotProduct a b))
    (by intros; simp [add_dotProduct]) (by intros; simp [smul_dotProduct])
    (by intros; simp [dotProduct_add]) (by intros; simp [dotProduct_smul])

/-- The character pairing remains nondegenerate over every dyadic extension. -/
theorem binaryLatticePairing_nondegenerate (n : ℕ) :
    (binaryLatticePairing F ψ hψ n).Nondegenerate := by
  have hl : (binaryLatticePairing F ψ hψ n).SeparatingLeft := by
    intro a ha
    funext i
    apply (characterModTwo_annihilator F ψ hψ (a i)).mp
    intro b
    have hc : binaryCharacter F ψ hψ (a i * b) = 0 := by
      simpa [binaryLatticePairing, dotProduct, Pi.single_apply, apply_ite] using ha (Pi.single i b)
    apply Units.val_injective
    have hs := congrArg sign hc
    change sign (binaryCharacterValue F ψ hψ (a i * b)) = sign 0 at hs
    simpa only [binaryCharacterValue_spec, sign_zero, Units.val_one] using hs
  exact ⟨hl, fun a ha ↦ hl a (fun b ↦ by
    simpa [binaryLatticePairing, dotProduct_comm] using ha b)⟩

/-- The number of binary coordinates is `dn`, not the residue degree times `n`. -/
theorem binaryLattice_finrank (n : ℕ) :
    Module.finrank F₂ (Fin n → R (Integers F)) = degree F * n := by
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  have h := Module.card_eq_pow_finrank (K := F₂) (V := Fin n → R (Integers F))
  rw [Fintype.card_fun, ← Nat.card_eq_fintype_card (α := R (Integers F)),
    card_R_eq_two_pow_degree, Fintype.card_fin, ZMod.card, ← pow_mul] at h
  exact h.symm

/-- A chosen binary basis of `Rⁿ`, with the number of qubits fixed by its dimension. -/
def pauliCoordinateBasis (n : ℕ) :
    Module.Basis (Fin (degree F * n)) F₂ (Fin n → R (Integers F)) :=
  (Module.finBasis F₂ (Fin n → R (Integers F))).reindex
    (finCongr (binaryLattice_finrank F n))

/-- Translation coordinates in the chosen binary basis. -/
def pauliCoordinates (n : ℕ) : (Fin n → R (Integers F)) ≃ₗ[F₂] Bits (degree F * n) :=
  (pauliCoordinateBasis F n).equivFun

/-- Modulation coordinates use the dual basis for `λ(a·b)`. -/
def pauliDualCoordinates (n : ℕ) : (Fin n → R (Integers F)) ≃ₗ[F₂] Bits (degree F * n) :=
  ((binaryLatticePairing F ψ hψ n).dualBasis
    (binaryLatticePairing_nondegenerate F ψ hψ n) (pauliCoordinateBasis F n)).equivFun

/-- The two coordinate systems are dual for the original character pairing. -/
theorem pauliCoordinates_pairing (n : ℕ) (a b : Fin n → R (Integers F)) :
    dot (pauliDualCoordinates F ψ hψ n a) (pauliCoordinates F n b) =
      binaryCharacter F ψ hψ (dotProduct a b) := by
  let B := binaryLatticePairing F ψ hψ n
  let basis := pauliCoordinateBasis F n
  change (∑ i, (B.dualBasis (binaryLatticePairing_nondegenerate F ψ hψ n)
    basis).equivFun a i * basis.equivFun b i) = B a b
  simp only [Module.Basis.equivFun_apply, LinearMap.BilinForm.dualBasis_repr_apply]
  conv_rhs => rw [← basis.sum_repr b]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

/-- The original fourth-root character, expressed in the existing `Z/4` phase convention. -/
def integralPhaseLog : Integers F →+ ZMod 4 where
  toFun t := (phaseRootsEquiv.symm (latticeCentralCharacter F ψ hψ
    (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t)))).toAdd
  map_zero' := by simp
  map_add' s t := by simp

omit [FiniteDimensional ℚ_[2] F] in
/-- No scalar is discarded when passing to binary coordinates. -/
theorem integralPhaseLog_spec (t : Integers F) :
    phase (integralPhaseLog F ψ hψ t) = (ψ (t : F) : ℂ) := by
  exact congrArg (fun z : rootsOfUnity 4 ℂ ↦ (z.val : ℂ))
    (phaseRootsEquiv.apply_symm_apply (latticeCentralCharacter F ψ hψ
      (Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t))))

/-- Doubling a central coordinate gives the binary sign used in (3.2). -/
theorem integralPhaseLog_two (t : Integers F) :
    integralPhaseLog F ψ hψ (2 * t) =
      twoLift (binaryCharacter F ψ hψ (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) t)) := by
  apply phase_injective
  rw [integralPhaseLog_spec]
  change (ψ ((2 * t : Integers F) : F) : ℂ) =
    sign (binaryCharacterValue F ψ hψ (Ideal.Quotient.mk _ t))
  rw [binaryCharacterValue_spec, characterModTwo_mk]
  congr 2

/-- The ordered Pauli normal form of an integral Heisenberg element.
The correction is `t+u·v`, since the existing Pauli convention is `iˢ X_v Z_u`. -/
def integralPauliMap (n : ℕ) (g : IntegralHeisenberg F n) : Pauli (degree F * n) :=
  ⟨(pauliCoordinates F n (heisenbergLabelReduction (Integers F) n g).toAdd.2,
    pauliDualCoordinates F ψ hψ n (heisenbergLabelReduction (Integers F) n g).toAdd.1),
    integralPhaseLog F ψ hψ (g.central + dotProduct g.label.1 g.label.2)⟩

/-- The central correction converts the alternating local law to the ordered Pauli cocycle. -/
theorem integralPauliMap_mul (n : ℕ) (g h : IntegralHeisenberg F n) :
    integralPauliMap F ψ hψ n (g * h) =
      integralPauliMap F ψ hψ n g * integralPauliMap F ψ hψ n h := by
  apply BilinearExtension.ext
  · apply Prod.ext
    · change pauliCoordinates F n
        ((heisenbergLabelReduction (Integers F) n) (g * h)).toAdd.2 = _
      rw [map_mul]
      exact map_add (pauliCoordinates F n) _ _
    · change pauliDualCoordinates F ψ hψ n
        ((heisenbergLabelReduction (Integers F) n) (g * h)).toAdd.1 = _
      rw [map_mul]
      exact map_add (pauliDualCoordinates F ψ hψ n) _ _
  · change integralPhaseLog F ψ hψ ((g * h).central +
        dotProduct (g * h).label.1 (g * h).label.2) =
      integralPhaseLog F ψ hψ (g.central + dotProduct g.label.1 g.label.2) +
        integralPhaseLog F ψ hψ (h.central + dotProduct h.label.1 h.label.2) +
        twoLift (dot (pauliDualCoordinates F ψ hψ n
          ((heisenbergLabelReduction (Integers F) n g).toAdd.1))
          (pauliCoordinates F n ((heisenbergLabelReduction (Integers F) n h).toAdd.2)))
    rw [pauliCoordinates_pairing]
    have hd : dotProduct (heisenbergLabelReduction (Integers F) n g).toAdd.1
        (heisenbergLabelReduction (Integers F) n h).toAdd.2 =
        Ideal.Quotient.mk (rationalIdeal (Integers F) 2) (dotProduct g.label.1 h.label.2) := by
      simp [heisenbergLabelReduction, dotProduct, map_sum, map_mul]
    rw [hd, ← integralPhaseLog_two, ← map_add, ← map_add]
    congr 1
    change g.central + h.central + pairing g.label h.label +
      dotProduct (g.label.1 + h.label.1) (g.label.2 + h.label.2) = _
    simp only [pairing, add_dotProduct, dotProduct_add]
    ring

/-- The integral Heisenberg group maps to the existing standard `dn`-qubit Pauli group. -/
def integralPauliHom (n : ℕ) : IntegralHeisenberg F n →* Pauli (degree F * n) where
  toFun := integralPauliMap F ψ hψ n
  map_one' := by
    apply BilinearExtension.ext
    · change (_, _) = (0, 0)
      simp [heisenbergLabelReduction, ← Pi.zero_def]
    · change integralPhaseLog F ψ hψ (0 + dotProduct 0 0) = 0
      simp
  map_mul' := integralPauliMap_mul F ψ hψ n

/-- The original deep subgroup is killed by the coordinate map. -/
theorem integralPauliHom_deep (n : ℕ) :
    heisenbergDeepSubgroup (Integers F) n ≤ (integralPauliHom F ψ hψ n).ker := by
  rintro g ⟨u, a, rfl⟩
  change integralPauliMap F ψ hψ n ⟨(2 : Integers F) • u, 4 * a⟩ = 1
  apply BilinearExtension.ext
  · change (_, _) = (0, 0)
    have htwo : Ideal.Quotient.mk (rationalIdeal (Integers F) 2) (2 : Integers F) = 0 := by
      change (2 : R (Integers F)) = 0
      exact CharP.cast_eq_zero _ 2
    simp [heisenbergLabelReduction, smul_eq_mul, htwo, ← Pi.zero_def]
  · change integralPhaseLog F ψ hψ
      (4 * a + dotProduct ((2 : Integers F) • u.1) ((2 : Integers F) • u.2)) = 0
    apply phase_injective
    rw [integralPhaseLog_spec, phase_zero]
    have he : 4 * a + dotProduct ((2 : Integers F) • u.1) ((2 : Integers F) • u.2) =
        4 * (a + dotProduct u.1 u.2) := by
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [he]
    have hfour : ((4 : Integers F) : F) = 4 := by norm_cast
    simp only [Subalgebra.coe_mul, hfour,
      trivial_on_four (Integers F).toSubring ψ hψ, Units.val_one]

/-- Binary coordinates on the first, actual Heisenberg quotient. -/
def latticePauliHom (n : ℕ) :
    LatticeHeisenbergQuotient (Integers F) n →* Pauli (degree F * n) :=
  QuotientGroup.lift _ (integralPauliHom F ψ hψ n) (integralPauliHom_deep F ψ hψ n)

/-- The map on the center is precisely the old fourth-root phase identification. -/
theorem latticePauliHom_center (n : ℕ) (a : Multiplicative (A (Integers F))) :
    latticePauliHom F ψ hψ n (latticeHeisenbergCenter (Integers F) n a) =
      BilinearExtension.ofCenter
        (phaseRootsEquiv.symm (latticeCentralCharacter F ψ hψ a)).toAdd := by
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective a.toAdd
  have he : a = Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t) :=
    ht.symm
  rw [he, latticeHeisenbergCenter_mk]
  apply BilinearExtension.ext
  · change (_, _) = (0, 0)
    simp [heisenbergLabelReduction, BilinearExtension.ofCenter, ← Pi.zero_def]
  · change integralPhaseLog F ψ hψ (t + dotProduct 0 0) = _
    simp only [dotProduct_zero, add_zero]
    rfl

/-- The further central kernel is exactly what is required for the standard Pauli map. -/
theorem latticePauliHom_centralKernel (n : ℕ) :
    heisenbergCentralKernel F n ψ hψ ≤ (latticePauliHom F ψ hψ n).ker := by
  rintro g ⟨a, ha, rfl⟩
  change latticePauliHom F ψ hψ n (latticeHeisenbergCenter (Integers F) n a) = 1
  rw [latticePauliHom_center, ha, map_one]
  rfl

/-- The actual `P_full` maps to the existing standard Pauli group. -/
def fullPauliToPauli (n : ℕ) : FullPauli F n ψ hψ →* Pauli (degree F * n) :=
  QuotientGroup.lift _ (latticePauliHom F ψ hψ n)
    (latticePauliHom_centralKernel F ψ hψ n)

/-- Labels are translation coordinates followed by dual modulation coordinates. -/
theorem fullPauliToPauli_label (n : ℕ) (g : FullPauli F n ψ hψ) :
    (fullPauliToPauli F ψ hψ n g).label =
      (pauliCoordinates F n (fullPauliLabel F n ψ hψ g).toAdd.2,
        pauliDualCoordinates F ψ hψ n (fullPauliLabel F n ψ hψ g).toAdd.1) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergCentralKernel F n ψ hψ) g
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergDeepSubgroup (Integers F) n) x
  rfl

/-- The standard Pauli identification preserves the literal central fourth roots. -/
theorem fullPauliToPauli_center (n : ℕ) (z : rootsOfUnity 4 ℂ) :
    fullPauliToPauli F ψ hψ n (fullPauliCenter F n ψ hψ z) =
      BilinearExtension.ofCenter (phaseRootsEquiv.symm z).toAdd := by
  obtain ⟨a, rfl⟩ := latticeCentralCharacter_surjective F ψ hψ z
  rw [fullPauliCenter_character]
  exact latticePauliHom_center F ψ hψ n a

/-- The chosen dual coordinates identify the actual quotient bijectively. -/
theorem fullPauliToPauli_bijective (n : ℕ) :
    Function.Bijective (fullPauliToPauli F ψ hψ n) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro g hg
    have hl := congrArg BilinearExtension.label hg
    rw [fullPauliToPauli_label] at hl
    have hz : fullPauliLabel F n ψ hψ g = 1 := by
      apply Prod.ext
      · apply (pauliDualCoordinates F ψ hψ n).injective
        exact (congrArg Prod.snd hl).trans (map_zero _).symm
      · apply (pauliCoordinates F n).injective
        exact (congrArg Prod.fst hl).trans (map_zero _).symm
    have hm : g ∈ (fullPauliLabel F n ψ hψ).ker := hz
    rw [fullPauli_exact] at hm
    obtain ⟨z, rfl⟩ := hm
    rw [fullPauliToPauli_center] at hg
    have hc : (phaseRootsEquiv.symm z).toAdd = (0 : ZMod 4) :=
      congrArg (fun h : Pauli (degree F * n) ↦ h.central) hg
    have hzz : z = 1 := by
      apply phaseRootsEquiv.symm.injective
      rw [map_one]
      exact congrArg (Multiplicative.ofAdd (α := ZMod 4)) hc
    rw [hzz, map_one]
  · rw [card_fullPauli, Nat.card_eq_fintype_card, Pauli.card]
    have hqd : residueCard F ^ ramificationIndex (Integers F) = 2 ^ degree F :=
      (card_R F).symm.trans (card_R_eq_two_pow_degree F)
    rw [show 2 * ramificationIndex (Integers F) * n =
      ramificationIndex (Integers F) * (2 * n) by ring, pow_mul, hqd, ← pow_mul,
      show degree F * (2 * n) = 2 * (degree F * n) by ring, pow_add]
    norm_num
    exact mul_comm _ _

/-- The standard `dn`-qubit Pauli isomorphism following (3.1). -/
def fullPauliEquivPauli (n : ℕ) : FullPauli F n ψ hψ ≃* Pauli (degree F * n) :=
  MulEquiv.ofBijective _ (fullPauliToPauli_bijective F ψ hψ n)

/-- Translation on functions on `Rⁿ`, with the exact subtraction convention of (3.2). -/
def finitePauliX (n : ℕ) (c : Fin n → R (Integers F)) :
    Module.End ℂ (FiniteLatticeSpace (Integers F) n) where
  toFun f y := f (y - c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Modulation on functions on `Rⁿ`, with the original conductor exponent. -/
def finitePauliZ (n : ℕ) (c : Fin n → R (Integers F)) :
    Module.End ℂ (FiniteLatticeSpace (Integers F) n) where
  toFun f y := sign (binaryCharacter F ψ hψ (dotProduct c y)) * f y
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_comm, mul_assoc]

/-- The finite Heisenberg commutation relation immediately after (3.2). -/
theorem finitePauliZ_mul_X (n : ℕ) (a b : Fin n → R (Integers F)) :
    finitePauliZ F ψ hψ n a * finitePauliX F n b =
      sign (binaryCharacter F ψ hψ (dotProduct a b)) •
        (finitePauliX F n b * finitePauliZ F ψ hψ n a) := by
  apply LinearMap.ext
  intro f
  funext y
  change sign (binaryCharacter F ψ hψ (dotProduct a y)) * f (y - b) =
    sign (binaryCharacter F ψ hψ (dotProduct a b)) *
      (sign (binaryCharacter F ψ hψ (dotProduct a (y - b))) * f (y - b))
  rw [dotProduct_sub, map_sub, CharTwo.sub_eq_add
    (binaryCharacter F ψ hψ (dotProduct a y)) (binaryCharacter F ψ hψ (dotProduct a b)),
    sign_add]
  have hs := sign_mul_self (binaryCharacter F ψ hψ (dotProduct a b))
  calc
    _ = sign (binaryCharacter F ψ hψ (dotProduct a y)) *
        (sign (binaryCharacter F ψ hψ (dotProduct a b)) *
          sign (binaryCharacter F ψ hψ (dotProduct a b))) * f (y - b) := by rw [hs, mul_one]
    _ = _ := by ring

/-- Reindexing functions by the chosen binary coordinates. -/
def finitePauliFunctionEquiv (n : ℕ) :
    FiniteLatticeSpace (Integers F) n ≃ₗ[ℂ] Pauli.Hilbert (degree F * n) :=
  LinearEquiv.funCongrLeft ℂ ℂ (pauliCoordinates F n).symm.toEquiv

/-- Translation becomes the existing standard qubit `X` operator. -/
theorem finitePauliFunctionEquiv_X (n : ℕ) (c : Fin n → R (Integers F))
    (f : FiniteLatticeSpace (Integers F) n) :
    finitePauliFunctionEquiv F n (finitePauliX F n c f) =
      Pauli.X (pauliCoordinates F n c) (finitePauliFunctionEquiv F n f) := by
  funext y
  change f ((pauliCoordinates F n).symm y - c) =
    f ((pauliCoordinates F n).symm (y + pauliCoordinates F n c))
  rw [map_add, LinearEquiv.symm_apply_apply]
  congr 1
  ext i
  exact CharTwo.sub_eq_add _ _

/-- Modulation becomes the standard `Z` operator in the dual coordinates. -/
theorem finitePauliFunctionEquiv_Z (n : ℕ) (c : Fin n → R (Integers F))
    (f : FiniteLatticeSpace (Integers F) n) :
    finitePauliFunctionEquiv F n (finitePauliZ F ψ hψ n c f) =
      Pauli.Z (pauliDualCoordinates F ψ hψ n c) (finitePauliFunctionEquiv F n f) := by
  funext y
  change sign (binaryCharacter F ψ hψ (dotProduct c ((pauliCoordinates F n).symm y))) *
      f ((pauliCoordinates F n).symm y) =
    sign (dot (pauliDualCoordinates F ψ hψ n c) y) * f ((pauliCoordinates F n).symm y)
  rw [← pauliCoordinates_pairing, LinearEquiv.apply_symm_apply]

/-- The existing Pauli matrix representation has the ordered operator normal form. -/
theorem standardPauli_representation_apply (N : ℕ) (g : Pauli N) (f : Pauli.Hilbert N)
    (y : Bits N) : Pauli.representation N g f y =
      phase g.central * (Pauli.X g.label.1 (Pauli.Z g.label.2 f)) y := by
  change (∑ x, (if y = x + g.label.1 then phase g.central * sign (dot g.label.2 x)
    else 0) * f x) = _
  have haa : g.label.1 + g.label.1 = 0 := by ext i; exact CharTwo.add_self_eq_zero _
  have he (x : Bits N) : y = x + g.label.1 ↔ x = y + g.label.1 := by
    constructor <;> intro h <;> simpa [add_assoc, haa] using congrArg (· + g.label.1) h.symm
  simp [he, Pauli.X_apply, Pauli.Z_apply, mul_assoc]

end PauliCoordinates

section PauliLatticeAction
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Formula (3.2) is the finite form of the original integral Schrödinger operator. -/
theorem latticeHeisenbergRepresentation_finite (g : IntegralHeisenberg F n)
    (f : LocalLatticeSpace F n) :
    latticeEquivFinite F n (heisenbergLatticeRepresentation F n ψ hψ g f) =
      (ψ ((g.central + dotProduct g.label.1 g.label.2 : Integers F) : F) : ℂ) •
        finitePauliX F n (reduceVector F n g.label.2)
          (finitePauliZ F ψ hψ n (reduceVector F n g.label.1) (latticeEquivFinite F n f)) := by
  funext y
  obtain ⟨z, rfl⟩ := reduceVector_surjective F n y
  rw [latticeEquivFinite_apply]
  change (localSchrodinger F n ψ hψ (integralHeisenbergInclusion F n g) f.val).val
    (integralVector F n z) = _
  rw [localSchrodinger_apply]
  have hr : reduceVector F n z - reduceVector F n g.label.2 =
      reduceVector F n (z - g.label.2) := by
    ext i
    exact (map_sub (Ideal.Quotient.mk (rationalIdeal (Integers F) 2)) _ _).symm
  change (ψ ((g.central : F) + 2 * dotProduct (integralVector F n g.label.1)
      (integralVector F n z) - dotProduct (integralVector F n g.label.1)
        (integralVector F n g.label.2)) : ℂ) *
      f.val.val (integralVector F n z - integralVector F n g.label.2) =
    (ψ ((g.central + dotProduct g.label.1 g.label.2 : Integers F) : F) : ℂ) *
      (sign (binaryCharacter F ψ hψ (dotProduct (reduceVector F n g.label.1)
        (reduceVector F n z - reduceVector F n g.label.2))) *
          latticeEquivFinite F n f (reduceVector F n z - reduceVector F n g.label.2))
  rw [hr, latticeEquivFinite_apply]
  have hd : dotProduct (reduceVector F n g.label.1) (reduceVector F n (z - g.label.2)) =
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2)
        (dotProduct g.label.1 (z - g.label.2)) := by
    simp [reduceVector, dotProduct, map_sum, map_mul]
  rw [hd]
  change _ = (ψ ((g.central + dotProduct g.label.1 g.label.2 : Integers F) : F) : ℂ) *
    (sign (binaryCharacterValue F ψ hψ (Ideal.Quotient.mk _
      (dotProduct g.label.1 (z - g.label.2)))) * f.val.val (integralVector F n (z - g.label.2)))
  rw [binaryCharacterValue_spec, characterModTwo_mk, ← mul_assoc,
    ← Units.val_mul, ← AddChar.map_add_eq_mul]
  have hdot (a b : Fin n → Integers F) :
      ((dotProduct a b : Integers F) : F) =
        dotProduct (integralVector F n a) (integralVector F n b) := by
    change (Integers F).val (∑ i, a i * b i) = _
    rw [map_sum]
    simp only [map_mul]
    rfl
  congr 2
  congr 1
  rw [Subalgebra.coe_add, hdot, hdot]
  simp only [integralVector, dotProduct, Pi.sub_apply, Subalgebra.coe_sub,
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- Binary coordinates on the original local lattice model. -/
def latticePauliEquiv : LocalLatticeSpace F n ≃ₗ[ℂ] Pauli.Hilbert (degree F * n) :=
  (latticeEquivFinite F n).trans (finitePauliFunctionEquiv F n)

/-- The actual `P_full` action is the existing standard Pauli matrix representation. -/
theorem latticePauliEquiv_intertwines (g : FullPauli F n ψ hψ) (f : LocalLatticeSpace F n) :
    latticePauliEquiv F n (fullPauliRepresentation F n ψ hψ g f) =
      Pauli.representation (degree F * n) (fullPauliEquivPauli F ψ hψ n g)
        (latticePauliEquiv F n f) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergCentralKernel F n ψ hψ) g
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergDeepSubgroup (Integers F) n) x
  change finitePauliFunctionEquiv F n
      (latticeEquivFinite F n (heisenbergLatticeRepresentation F n ψ hψ g f)) =
    Pauli.representation (degree F * n) (integralPauliMap F ψ hψ n g)
      (latticePauliEquiv F n f)
  rw [latticeHeisenbergRepresentation_finite, map_smul,
    finitePauliFunctionEquiv_X, finitePauliFunctionEquiv_Z]
  funext y
  rw [standardPauli_representation_apply]
  change (ψ ((g.central + dotProduct g.label.1 g.label.2 : Integers F) : F) : ℂ) * _ =
    phase (integralPhaseLog F ψ hψ (g.central + dotProduct g.label.1 g.label.2)) * _
  rw [integralPhaseLog_spec]
  rfl

end PauliLatticeAction

section PauliSymplecticAction
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] (n : ℕ)

/-- Integral symplectic matrices preserve the actual deep Heisenberg subgroup. -/
theorem heisenbergDeep_map_symplectic (g : K (Integers F) n) :
    (heisenbergDeepSubgroup (Integers F) n).map
      (heisenbergSymplecticAction (Integers F) n g).toMonoidHom =
        heisenbergDeepSubgroup (Integers F) n := by
  have stable (k : K (Integers F) n) (x : IntegralHeisenberg F n)
      (hx : x ∈ heisenbergDeepSubgroup (Integers F) n) :
      heisenbergSymplecticAction (Integers F) n k x ∈ heisenbergDeepSubgroup (Integers F) n := by
    obtain ⟨u, a, rfl⟩ := hx
    refine ⟨symplecticAction (Integers F) n k u, a, ?_⟩
    apply BilinearExtension.ext
    · exact map_smul (symplecticAction (Integers F) n k) (2 : Integers F) u
    · rfl
  apply le_antisymm
  · rintro x ⟨h, hh, rfl⟩
    exact stable g h hh
  · intro h hh
    refine ⟨heisenbergSymplecticAction (Integers F) n g⁻¹ h, stable g⁻¹ h hh, ?_⟩
    change heisenbergSymplecticAction (Integers F) n g
      (heisenbergSymplecticAction (Integers F) n g⁻¹ h) = h
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- The original integral symplectic action on the first Heisenberg quotient. -/
def latticeHeisenbergSymplectic (g : K (Integers F) n) :
    MulAut (LatticeHeisenbergQuotient (Integers F) n) :=
  QuotientGroup.congr _ _ (heisenbergSymplecticAction (Integers F) n g)
    (heisenbergDeep_map_symplectic F n g)

/-- The original center is fixed pointwise, not just preserved as a subgroup. -/
theorem latticeHeisenbergSymplectic_center (g : K (Integers F) n)
    (a : Multiplicative (A (Integers F))) :
    latticeHeisenbergSymplectic F n g (latticeHeisenbergCenter (Integers F) n a) =
      latticeHeisenbergCenter (Integers F) n a := by
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective a.toAdd
  have he : a = Multiplicative.ofAdd (Ideal.Quotient.mk (rationalIdeal (Integers F) 4) t) :=
    ht.symm
  rw [he, latticeHeisenbergCenter_mk]
  change (QuotientGroup.mk' (heisenbergDeepSubgroup (Integers F) n))
      (heisenbergSymplecticAction (Integers F) n g (BilinearExtension.ofCenter t)) = _
  rw [heisenbergSymplecticAction_center]

variable [FiniteDimensional ℚ_[2] F]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

omit [FiniteDimensional ℚ_[2] F] in
/-- The scalar character kernel is preserved by the original symplectic action. -/
theorem heisenbergCentralKernel_map_symplectic (g : K (Integers F) n) :
    (heisenbergCentralKernel F n ψ hψ).map (latticeHeisenbergSymplectic F n g).toMonoidHom =
      heisenbergCentralKernel F n ψ hψ := by
  apply le_antisymm
  · rintro x ⟨h, ⟨a, ha, rfl⟩, rfl⟩
    change latticeHeisenbergSymplectic F n g (latticeHeisenbergCenter (Integers F) n a) ∈ _
    rw [latticeHeisenbergSymplectic_center]
    exact ⟨a, ha, rfl⟩
  · rintro x ⟨a, ha, rfl⟩
    exact ⟨latticeHeisenbergCenter (Integers F) n a, ⟨a, ha, rfl⟩,
      latticeHeisenbergSymplectic_center F n g a⟩

/-- The action on the actual further quotient, induced through both original quotients. -/
def fullPauliSymplectic (g : K (Integers F) n) : MulAut (FullPauli F n ψ hψ) :=
  QuotientGroup.congr _ _ (latticeHeisenbergSymplectic F n g)
    (heisenbergCentralKernel_map_symplectic F n ψ hψ g)

omit [FiniteDimensional ℚ_[2] F] in
/-- Reduction of a symplectic action is the action of the reduced matrix. -/
theorem symplecticAction_modTwo (g : K (Integers F) n) (v : W (Integers F) n) :
    symplecticAction (R (Integers F)) n
        (symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2)) g)
        ((heisenbergLabelReduction (Integers F) n (⟨v, 0⟩ : IntegralHeisenberg F n)).toAdd) =
      (heisenbergLabelReduction (Integers F) n
        (⟨symplecticAction (Integers F) n g v, 0⟩ : IntegralHeisenberg F n)).toAdd := by
  let q := Ideal.Quotient.mk (rationalIdeal (Integers F) 2)
  have hR := LinearMap.toMatrix_mulVec_repr
    (symplecticBasis (R (Integers F)) n) (symplecticBasis (R (Integers F)) n)
    (symplecticAction (R (Integers F)) n (symplecticMap n q g))
    ((fun i ↦ q (v.1 i)), (fun i ↦ q (v.2 i)))
  have hO := LinearMap.toMatrix_mulVec_repr (symplecticBasis (Integers F) n)
    (symplecticBasis (Integers F) n) (symplecticAction (Integers F) n g) v
  rw [symplecticAction_matrix] at hR hO
  apply Prod.ext <;> funext i
  · have hRi := congrFun hR (Sum.inl i)
    have hOi := congrFun hO (Sum.inl i)
    simp only [symplecticBasis, Module.Basis.prod_repr_inl, Pi.basisFun_repr] at hRi hOi
    change (symplecticAction (R (Integers F)) n (symplecticMap n q g)
      ((fun j ↦ q (v.1 j)), (fun j ↦ q (v.2 j)))).1 i =
        q ((symplecticAction (Integers F) n g v).1 i)
    rw [← hRi]
    rw [← hOi]
    simp [symplecticMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, map_sum, q]
  · have hRi := congrFun hR (Sum.inr i)
    have hOi := congrFun hO (Sum.inr i)
    simp only [symplecticBasis, Module.Basis.prod_repr_inr, Pi.basisFun_repr] at hRi hOi
    change (symplecticAction (R (Integers F)) n (symplecticMap n q g)
      ((fun j ↦ q (v.1 j)), (fun j ↦ q (v.2 j)))).2 i =
        q ((symplecticAction (Integers F) n g v).2 i)
    rw [← hRi]
    rw [← hOi]
    simp [symplecticMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, map_sum, q]

omit [FiniteDimensional ℚ_[2] F] in
/-- The induced action on Pauli labels is exactly reduction modulo `2𝒪`. -/
theorem fullPauliSymplectic_label (g : K (Integers F) n) (h : FullPauli F n ψ hψ) :
    (fullPauliLabel F n ψ hψ (fullPauliSymplectic F n ψ hψ g h)).toAdd =
      symplecticAction (R (Integers F)) n
        (symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2)) g)
        (fullPauliLabel F n ψ hψ h).toAdd := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergCentralKernel F n ψ hψ) h
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (heisenbergDeepSubgroup (Integers F) n) x
  exact (symplecticAction_modTwo F n g h.label).symm

end PauliSymplecticAction

section WeilPauliCovariance
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- Weil covariance descends to the actual Pauli quotient on the original lattice space. -/
theorem tauL_fullPauli_covariance (g : metaplecticK F n ψ hψ)
    (h : FullPauli F n ψ hψ) :
    tauL F n ψ hψ g * fullPauliRepresentation F n ψ hψ h =
      fullPauliRepresentation F n ψ hψ
        (fullPauliSymplectic F n ψ hψ (metaplecticIntegralProjection F n ψ hψ g) h) *
          tauL F n ψ hψ g := by
  refine Quotient.inductionOn h (fun x ↦ ?_)
  refine Quotient.inductionOn x (fun h ↦ ?_)
  refine DFunLike.ext _ _ (fun f ↦ ?_)
  apply Subtype.ext
  let k := metaplecticIntegralProjection F n ψ hψ g
  have hi : integralHeisenbergInclusion F n (heisenbergSymplecticAction (Integers F) n k h) =
      heisenbergSymplecticAction F n (localIntertwinerProjection F n ψ hψ g.val.val)
        (integralHeisenbergInclusion F n h) := by
    have hs := metaplecticIntegralProjection_spec F n ψ hψ g
    change symplecticMap n (Integers F).val.toRingHom k =
      localIntertwinerProjection F n ψ hψ g.val.val at hs
    rw [← hs]
    apply BilinearExtension.ext
    · exact (symplecticAction_integral F n k h.label).symm
    · rfl
  change localIntertwinerSchwartz F n ψ hψ g.val.val
      (localSchrodinger F n ψ hψ (integralHeisenbergInclusion F n h) f.val) =
    localSchrodinger F n ψ hψ
      (integralHeisenbergInclusion F n (heisenbergSymplecticAction (Integers F) n k h))
      (localIntertwinerSchwartz F n ψ hψ g.val.val f.val)
  rw [hi]
  exact localIntertwinerSchwartz_covariance F n ψ hψ g.val.val
    (integralHeisenbergInclusion F n h) f.val

/-- The actual Pauli operator subgroup, in the invertible endomorphisms of `S_L`. -/
def fullPauliOperatorGroup : Subgroup (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  (fullPauliRepresentation F n ψ hψ).asGroupHom.range

/-- The actual Weil image, with its given operators. -/
def latticeWeilImage : Subgroup (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  (tauL F n ψ hψ).asGroupHom.range

/-- Conjugation by a Weil operator is the induced integral symplectic automorphism. -/
theorem tauL_fullPauli_conjugate (g : metaplecticK F n ψ hψ)
    (h : FullPauli F n ψ hψ) :
    (tauL F n ψ hψ).asGroupHom g * (fullPauliRepresentation F n ψ hψ).asGroupHom h *
        ((tauL F n ψ hψ).asGroupHom g)⁻¹ =
      (fullPauliRepresentation F n ψ hψ).asGroupHom
        (fullPauliSymplectic F n ψ hψ (metaplecticIntegralProjection F n ψ hψ g) h) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Units.ext
  exact tauL_fullPauli_covariance F n ψ hψ g h

/-- The final assertion of §3.1: the actual Weil image normalizes `P_full`. -/
theorem latticeWeilImage_le_pauliNormalizer : latticeWeilImage F n ψ hψ ≤
    Subgroup.normalizer (fullPauliOperatorGroup F n ψ hψ :
      Set (Module.End ℂ (LocalLatticeSpace F n))ˣ) := by
  rintro x ⟨g, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro u
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨fullPauliSymplectic F n ψ hψ (metaplecticIntegralProjection F n ψ hψ g) h,
      (tauL_fullPauli_conjugate F n ψ hψ g h).symm⟩
  · rintro ⟨h, hh⟩
    obtain ⟨h', rfl⟩ :=
      (fullPauliSymplectic F n ψ hψ (metaplecticIntegralProjection F n ψ hψ g)).surjective h
    exact ⟨h', mul_left_cancel (mul_right_cancel
      ((tauL_fullPauli_conjugate F n ψ hψ g h').trans hh))⟩

/-- Triviality of the lattice operator forces triviality of its reduced symplectic matrix. -/
theorem tauL_kernel_modTwo (g : metaplecticK F n ψ hψ) (hg : tauL F n ψ hψ g = 1) :
    symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
      (metaplecticIntegralProjection F n ψ hψ g) = 1 := by
  let k := symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
    (metaplecticIntegralProjection F n ψ hψ g)
  have he : symplecticAction (R (Integers F)) n k = 1 := by
    refine DFunLike.ext _ _ (fun v ↦ ?_)
    obtain ⟨h, hh⟩ := fullPauliLabel_surjective F n ψ hψ (Multiplicative.ofAdd v)
    have hc := tauL_fullPauli_covariance F n ψ hψ g h
    simp only [hg, one_mul, mul_one] at hc
    have ha := fullPauliRepresentation_injective F n ψ hψ hc.symm
    have hl := congrArg (fun x ↦ (fullPauliLabel F n ψ hψ x).toAdd) ha
    have hr := fullPauliSymplectic_label F n ψ hψ
      (metaplecticIntegralProjection F n ψ hψ g) h
    have hv : (fullPauliLabel F n ψ hψ h).toAdd = v :=
      congrArg Multiplicative.toAdd hh
    calc
      symplecticAction (R (Integers F)) n k v =
          symplecticAction (R (Integers F)) n k (fullPauliLabel F n ψ hψ h).toAdd :=
        congrArg (symplecticAction (R (Integers F)) n k) hv.symm
      _ = (fullPauliLabel F n ψ hψ h).toAdd := hr.symm.trans hl
      _ = v := hv
  change k = 1
  apply Subtype.ext
  change k.val = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (R (Integers F)))
  have hm := congrArg (LinearMap.toMatrix (symplecticBasis (R (Integers F)) n)
    (symplecticBasis (R (Integers F)) n)) he
  simpa only [symplecticAction_matrix, LinearMap.toMatrix_one] using hm

/-- Reduction modulo two before passing to the actual Weil image. -/
def metaplecticReductionTwo : metaplecticK F n ψ hψ →* K (R (Integers F)) n :=
  (symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))).comp
    (metaplecticIntegralProjection F n ψ hψ)

/-- The reduced symplectic projection descends to the actual operator image. -/
def latticeWeilReduction : latticeWeilImage F n ψ hψ →* K (R (Integers F)) n :=
  ((tauL F n ψ hψ).asGroupHom.rangeRestrict).liftOfSurjective
    (MonoidHom.rangeRestrict_surjective _) ⟨metaplecticReductionTwo F n ψ hψ, by
      intro g hg
      apply tauL_kernel_modTwo F n ψ hψ g
      exact congrArg (fun u : (tauL F n ψ hψ).asGroupHom.range ↦ (u.val.val)) hg⟩

/-- The image-level projection is compatible with the original integral metaplectic projection. -/
theorem latticeWeilReduction_spec (g : metaplecticK F n ψ hψ) :
    latticeWeilReduction F n ψ hψ ((tauL F n ψ hψ).asGroupHom.rangeRestrict g) =
      metaplecticReductionTwo F n ψ hψ g := by
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- All reduced symplectic matrices occur in the actual Weil image. -/
theorem latticeWeilReduction_surjective : Function.Surjective (latticeWeilReduction F n ψ hψ) := by
  intro k
  obtain ⟨g, hg⟩ := local_symplecticMap_surjective n
    (Ideal.Quotient.mk (rationalIdeal (Integers F) 2)) Ideal.Quotient.mk_surjective k
  obtain ⟨x, hx⟩ := metaplecticIntegralProjection_surjective F n ψ hψ g
  refine ⟨(tauL F n ψ hψ).asGroupHom.rangeRestrict x, ?_⟩
  rw [latticeWeilReduction_spec]
  change symplecticMap n (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))
    (metaplecticIntegralProjection F n ψ hψ x) = k
  rw [hx, hg]

/-- The actual image of the level-two subgroup, before its description by `J`-labels. -/
def latticeWeilLevelTwoImage : Subgroup (latticeWeilImage F n ψ hψ) :=
  (metaplecticReductionTwo F n ψ hψ).ker.map (tauL F n ψ hψ).asGroupHom.rangeRestrict

/-- Exactness with the actual level-two image; identifying it with `P_J` is a further theorem. -/
theorem latticeWeilReduction_exact :
    (latticeWeilReduction F n ψ hψ).ker = latticeWeilLevelTwoImage F n ψ hψ := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g, rfl⟩ := (tauL F n ψ hψ).asGroupHom.rangeRestrict_surjective x
    change latticeWeilReduction F n ψ hψ
      ((tauL F n ψ hψ).asGroupHom.rangeRestrict g) = 1 at hx
    rw [latticeWeilReduction_spec] at hx
    exact ⟨g, hx, rfl⟩
  · rintro x ⟨g, hg, rfl⟩
    exact (latticeWeilReduction_spec F n ψ hψ g).trans hg

end WeilPauliCovariance

section SquaringAdjoint
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Nondegeneracy of the original scalar pairing in its binary exponent notation. -/
theorem binaryCharacter_annihilator (a : R (Integers F)) :
    (∀ b, binaryCharacter F ψ hψ (a * b) = 0) ↔ a = 0 := by
  constructor
  · intro h
    apply (characterModTwo_annihilator F ψ hψ a).mp
    intro b
    apply Units.val_injective
    have hs := congrArg sign (h b)
    change sign (binaryCharacterValue F ψ hψ (a * b)) = sign 0 at hs
    simpa only [binaryCharacterValue_spec, sign_zero, Units.val_one] using hs
  · rintro rfl b
    simp

/-- The scalar form `λ(ab)` from Lemma 3.1. -/
def binaryResiduePairing : LinearMap.BilinForm F₂ (R (Integers F)) :=
  LinearMap.mk₂ F₂ (fun a b ↦ binaryCharacter F ψ hψ (a * b))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

/-- The multiplicative pairing on the possibly nonreduced ring `R` is perfect over `𝔽₂`. -/
theorem binaryResiduePairing_nondegenerate : (binaryResiduePairing F ψ hψ).Nondegenerate := by
  exact ⟨fun a h ↦ (binaryCharacter_annihilator F ψ hψ a).mp h,
    fun a h ↦ (binaryCharacter_annihilator F ψ hψ a).mp (fun b ↦ by
      simpa only [binaryResiduePairing, LinearMap.mk₂_apply, mul_comm] using h b)⟩

/-- Squaring on `R` is binary linear, also in the ramified case. -/
def residueSquare : R (Integers F) →ₗ[F₂] R (Integers F) :=
  (frobenius (R (Integers F)) 2).toAddMonoidHom.toZModLinearMap 2

/-- The `λ(ab)`-adjoint of squaring, constructed using mathlib's dual map. -/
def residueSquareAdjoint : R (Integers F) →ₗ[F₂] R (Integers F) :=
  ((binaryResiduePairing F ψ hψ).toDual
    (binaryResiduePairing_nondegenerate F ψ hψ)).symm.toLinearMap ∘ₗ
    (residueSquare F).dualMap ∘ₗ
      ((binaryResiduePairing F ψ hψ).toDual
        (binaryResiduePairing_nondegenerate F ψ hψ)).toLinearMap

/-- The defining identity of `T` in Lemma 3.1, for the original character. -/
theorem residueSquareAdjoint_spec (a x : R (Integers F)) :
    binaryCharacter F ψ hψ (residueSquareAdjoint F ψ hψ a * x) =
      binaryCharacter F ψ hψ (a * x ^ 2) := by
  let B := binaryResiduePairing F ψ hψ
  let e := B.toDual (binaryResiduePairing_nondegenerate F ψ hψ)
  change B (e.symm ((residueSquare F).dualMap (e a))) x = _
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

/-- The adjoint image is exactly the annihilator of the squaring kernel. -/
theorem residueSquareAdjoint_mem_range (a : R (Integers F)) :
    a ∈ LinearMap.range (residueSquareAdjoint F ψ hψ) ↔
      ∀ x : R (Integers F), x ^ 2 = 0 → binaryCharacter F ψ hψ (a * x) = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ x hx
    rw [residueSquareAdjoint_spec, hx, mul_zero, map_zero]
  · intro h
    let B := binaryResiduePairing F ψ hψ
    let e := B.toDual (binaryResiduePairing_nondegenerate F ψ hψ)
    have hm : e a ∈ (LinearMap.ker (residueSquare F)).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      exact h x hx
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hm
    obtain ⟨f, hf⟩ := hm
    refine ⟨e.symm f, ?_⟩
    change e.symm ((residueSquare F).dualMap (e (e.symm f))) = a
    rw [e.apply_symm_apply, hf, e.symm_apply_apply]

/-- The canonical ideal `ϖˢR`, independent of a chosen uniformizer. -/
def residueIdealLayer (s : ℕ) : Ideal (R (Integers F)) :=
  (IsLocalRing.maximalIdeal (Integers F) ^ s).map
    (Ideal.Quotient.mk (rationalIdeal (Integers F) 2))

/-- A chosen uniformizer gives the usual principal-ideal presentation of each layer. -/
theorem residueIdealLayer_uniformizer (π : Uniformizer (Integers F)) (s : ℕ) :
    residueIdealLayer F s = Ideal.span
      {Ideal.Quotient.mk (rationalIdeal (Integers F) 2) π.val ^ s} := by
  simp [residueIdealLayer, π.property.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.map_span, Set.image_singleton, map_pow]

/-- Membership of an integral representative in a layer of `𝒪/(2)`. -/
theorem residueIdealLayer_mk_mem (s : ℕ) (hs : s ≤ ramificationIndex (Integers F))
    (x : Integers F) :
    Ideal.Quotient.mk (rationalIdeal (Integers F) 2) x ∈ residueIdealLayer F s ↔
      x ∈ IsLocalRing.maximalIdeal (Integers F) ^ s := by
  apply Ideal.mem_quotient_iff_mem
  rw [rationalIdeal_two]
  exact Ideal.pow_le_pow_right hs

/-- The annihilator of a uniformizer power in the actual quotient ring. -/
theorem mul_uniformizer_pow_eq_zero_iff (π : Uniformizer (Integers F))
    (s : ℕ) (hs : s ≤ ramificationIndex (Integers F)) (a : R (Integers F)) :
    a * (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) π.val) ^ s = 0 ↔
      a ∈ residueIdealLayer F (ramificationIndex (Integers F) - s) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    residueIdealLayer_mk_mem F _ (Nat.sub_le _ _) x, rationalIdeal_two,
    π.property.maximalIdeal_eq]
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have he : π.val ^ ramificationIndex (Integers F) =
      π.val ^ (ramificationIndex (Integers F) - s) * π.val ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [he, mul_dvd_mul_iff_right (pow_ne_zero s π.property.ne_zero)]

/-- Ideal orthogonality for the perfect binary character pairing. -/
theorem residueIdealLayer_annihilator (s : ℕ) (hs : s ≤ ramificationIndex (Integers F))
    (a : R (Integers F)) :
    (∀ b ∈ residueIdealLayer F s, binaryCharacter F ψ hψ (a * b) = 0) ↔
      a ∈ residueIdealLayer F (ramificationIndex (Integers F) - s) := by
  let π : Uniformizer (Integers F) := Classical.choice (uniformizerNonempty F)
  rw [← mul_uniformizer_pow_eq_zero_iff F π s hs a]
  constructor
  · intro h
    apply (binaryCharacter_annihilator F ψ hψ _).mp
    intro c
    rw [mul_assoc]
    apply h
    rw [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton]
    exact ⟨c, rfl⟩
  · intro ha b hb
    rw [residueIdealLayer_uniformizer F π, Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [← mul_assoc, ha, zero_mul, map_zero]

/-- The square-zero ideal is `ϖ^⌈e/2⌉R`, including both parities of `e`. -/
theorem residueSquare_eq_zero_iff (a : R (Integers F)) :
    a ^ 2 = 0 ↔ a ∈ residueIdealLayer F ((ramificationIndex (Integers F) + 1) / 2) := by
  let π : Uniformizer (Integers F) := Classical.choice (uniformizerNonempty F)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    residueIdealLayer_mk_mem F _ (by omega) x, rationalIdeal_two, π.property.maximalIdeal_eq]
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, π.property.addVal_pow,
    IsDiscreteValuationRing.addVal_pow]
  induction IsDiscreteValuationRing.addVal (Integers F) x using ENat.recTopCoe with
  | top => simp
  | coe k =>
    norm_cast
    simp only [nsmul_eq_mul]
    norm_cast
    omega

/-- Lemma 3.1: the adjoint of squaring has image `J=ϖ^⌊e/2⌋R`. -/
theorem residueSquareAdjoint_range :
    (LinearMap.range (residueSquareAdjoint F ψ hψ) : Set (R (Integers F))) =
      residueIdealLayer F (ramificationIndex (Integers F) / 2) := by
  ext a
  rw [SetLike.mem_coe, residueSquareAdjoint_mem_range]
  have h := residueIdealLayer_annihilator F ψ hψ
    ((ramificationIndex (Integers F) + 1) / 2) (by omega) a
  rw [show ramificationIndex (Integers F) - (ramificationIndex (Integers F) + 1) / 2 =
    ramificationIndex (Integers F) / 2 by omega] at h
  simpa only [SetLike.mem_coe, ← residueSquare_eq_zero_iff] using h

end SquaringAdjoint

section LevelTwoRootOperators
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- A level-two upper long root is exactly modulation by its `T`-label. -/
theorem latticeLongRoot_two_finite (i : Fin n) (a : Integers F) (f : LocalLatticeSpace F n) :
    latticeEquivFinite F n (latticeLongRoot F n ψ hψ i (2 * a) f) =
      finitePauliZ F ψ hψ n
        (Pi.single i (residueSquareAdjoint F ψ hψ
          (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a))) (latticeEquivFinite F n f) := by
  funext y
  obtain ⟨z, rfl⟩ := reduceVector_surjective F n y
  rw [latticeEquivFinite_apply, latticeLongRoot_apply]
  change (ψ (((2 * a : Integers F) : F) * (integralVector F n z) i ^ 2) : ℂ) *
      f.val.val (integralVector F n z) =
    sign (binaryCharacter F ψ hψ (dotProduct
      (Pi.single i (residueSquareAdjoint F ψ hψ (Ideal.Quotient.mk _ a)))
      (reduceVector F n z))) * latticeEquivFinite F n f (reduceVector F n z)
  rw [latticeEquivFinite_apply]
  simp only [dotProduct, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [residueSquareAdjoint_spec]
  change _ = sign (binaryCharacterValue F ψ hψ
    (Ideal.Quotient.mk _ a * (Ideal.Quotient.mk _ (z i)) ^ 2)) * _
  rw [← map_pow, ← map_mul, binaryCharacterValue_spec, characterModTwo_mk]
  congr 2
  have htwo : ((2 : Integers F) : F) = 2 := by norm_cast
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, htwo, integralVector]
  rw [mul_assoc]

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- The corresponding canonical lower long root is exactly translation by its `T`-label. -/
theorem tauL_negativeLongRoot_two_finite (i : Fin n) (a : Integers F)
    (f : LocalLatticeSpace F n) :
    latticeEquivFinite F n
      (tauL F n ψ hψ (integralCanonicalNegativeLongRoot F n ψ hψ i (-(2 * a))) f) =
      finitePauliX F n
        (Pi.single i (residueSquareAdjoint F ψ hψ
          (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a))) (latticeEquivFinite F n f) := by
  let t := residueSquareAdjoint F ψ hψ (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a)
  let c : Integers F := (Ideal.Quotient.mk_surjective t).choose
  have hc : Ideal.Quotient.mk (rationalIdeal (Integers F) 2) c =
      residueSquareAdjoint F ψ hψ (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a) :=
    (Ideal.Quotient.mk_surjective t).choose_spec
  have hp (y : Integers F) : ψ (((2 * a : Integers F) : F) * (y : F) ^ 2) =
      ψ (2 * (c : F) * (y : F)) := by
    apply Units.val_injective
    have he := congrArg sign (residueSquareAdjoint_spec F ψ hψ
      (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a)
      (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) y))
    rw [← hc] at he
    change sign (binaryCharacterValue F ψ hψ (Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ y)) =
      sign (binaryCharacterValue F ψ hψ (Ideal.Quotient.mk _ a * (Ideal.Quotient.mk _ y) ^ 2)) at he
    rw [← map_pow, ← map_mul, ← map_mul, binaryCharacterValue_spec,
      binaryCharacterValue_spec, characterModTwo_mk, characterModTwo_mk] at he
    have htwo : ((2 : Integers F) : F) = 2 := by norm_cast
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow, htwo, mul_assoc] using he.symm
  apply funext
  refine (reduceVector_surjective F n).forall.mpr (fun z ↦ ?_)
  rw [latticeEquivFinite_apply, negativeLongRoot_lattice_translation F n ψ hψ i (2 * a) c hp]
  change f.val.val (integralVector F n z + -(Pi.single i (c : F))) =
    latticeEquivFinite F n f (reduceVector F n z - Pi.single i
      (residueSquareAdjoint F ψ hψ (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a)))
  have hr : reduceVector F n (z - Pi.single i c) = reduceVector F n z - Pi.single i
      (residueSquareAdjoint F ψ hψ (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a)) := by
    ext j
    by_cases hj : j = i <;> simp [reduceVector, hj, hc]
  rw [← hr, latticeEquivFinite_apply]
  congr 1
  ext j
  by_cases hj : j = i <;> simp [integralVector, sub_eq_add_neg, hj]

/-- The lower-root formula with the literal parameter `2a` used in Lemma 3.1. -/
theorem tauL_negativeLongRoot_two_finite_pos (i : Fin n) (a : Integers F)
    (f : LocalLatticeSpace F n) :
    latticeEquivFinite F n
      (tauL F n ψ hψ (integralCanonicalNegativeLongRoot F n ψ hψ i (2 * a)) f) =
      finitePauliX F n
        (Pi.single i (residueSquareAdjoint F ψ hψ
          (Ideal.Quotient.mk (rationalIdeal (Integers F) 2) a))) (latticeEquivFinite F n f) := by
  simpa only [mul_neg, neg_neg, map_neg, CharTwo.neg_eq] using
    tauL_negativeLongRoot_two_finite F n ψ hψ i (-a) f

end LevelTwoRootOperators

end
end Char2Theta.Dyadic

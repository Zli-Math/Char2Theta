import Char2Theta.Section4.Q2Weyl

/-!
# 各坐标上的规范门及线性群的相位

在 ℚ₂ 整数格模二的 delta 基中计算规范相位门、坐标 Weyl 根词及两个受控门。
由矩阵条目确定系数域，并在同一个可逆算子群中比较规范提升与实 Hadamard 的生成群。
-/
set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.Q2
open scoped Char2Theta.Dyadic.BorelTopology Classical
local notation "F" => ℚ_[2]
local notation "O" => Integers F
local notation "B" => R O
variable (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "L" => LocalLatticeSpace F n
local notation "U" => (Module.End ℂ L)ˣ
local notation "E" => latticeEquivFinite F n
local notation "τ" => Representation.asGroupHom (tauL F n ψ hψ)

/-- Matrix of an actual lattice endomorphism in the residue delta basis. -/
def residueMatrix : Module.End ℂ L ≃ₐ[ℂ] Matrix (Fin n → B) (Fin n → B) ℂ :=
  ((latticeEquivFinite F n).conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

/-- The integral Weyl word in the long-root subgroup on wire j. -/
def wireWeyl (j : Fin n) : metaplecticK F n ψ hψ :=
  canonicalRootWeylWord (integralCanonicalLongRootHom F n ψ hψ j)
    (integralCanonicalNegativeLongRootHom F n ψ hψ j) 1

/-- The positive exponential phase of (4.2) as a unit. -/
def zetaEightUnit : ℂˣ := Units.mk0 zetaEight (Complex.exp_ne_zero _)

/-- The Weyl operator with its eighth-root phase removed on one wire. -/
def wireHadamard (j : Fin n) : U :=
  latticeScalar F n zetaEightUnit⁻¹ * τ (wireWeyl n ψ hψ j)

/-- The gate set with the chosen one-wire Weyl operators, and the original three other families. -/
def wireGenerators (w : Fin n → U) : Set U :=
  {u | (∃ j, τ (integralCanonicalLongRoot F n ψ hψ j 1) = u) ∨
    (∃ j, w j = u) ∨
    (∃ (i j : Fin n) (h : i ≠ j), τ (integralCanonicalDifferenceRoot F n ψ hψ i j h 1) = u) ∨
    (∃ (i j : Fin n) (h : i ≠ j), τ (integralCanonicalShortRoot F n ψ hψ i j h 1) = u)}

local notation "S" => fun j ↦ τ (integralCanonicalLongRoot F n ψ hψ j 1)
local notation "W" => fun j ↦ τ (wireWeyl n ψ hψ j)
local notation "H" => wireHadamard n ψ hψ
local notation "flip" => fun (x : Fin n → B) j ↦ x - Pi.single j 1
local notation "σ" => fun (b : B) ↦ ite (b = 0) (1 : ℂ) (-1)

/-- The binary integral representatives are a section of reduction. -/
theorem bit_representatives (x : Fin n → B) :
    reduceVector F n (fun j ↦ if x j = 0 then 0 else 1) = x := by
  let e := Classical.choice parameters.2.2.2.1
  funext j
  have bits : ∀ b : F₂, b = 0 ∨ b = 1 := by decide
  rcases bits (e (x j)) with h | h
  · have hx := e.injective (h.trans e.map_zero.symm)
    simp [reduceVector, hx]
  · have hx := e.injective (h.trans e.map_one.symm)
    simp [reduceVector, hx]

/-- The actual positive long root applies diag(1,i) to the designated bit. -/
theorem wire_phase_apply (hi : (ψ 1 : ℂ) = Complex.I) (j : Fin n) (f : L) (x : Fin n → B) :
    E ((S j).val f) x = (if x j = 0 then 1 else Complex.I) * E f x := by
  let a : Fin n → O := fun k ↦ if x k = 0 then 0 else 1
  have ha : reduceVector F n a = x := bit_representatives n x
  change E (tauL F n ψ hψ _ f) x = _
  rw [tauL_canonicalLongRoot]
  have eq := latticeLongRoot_finite F n ψ hψ j 1 f a
  rw [ha] at eq
  rw [eq]
  by_cases h : x j = 0 <;> simp [a, h, hi]

/-- The two genuine short-root operators are CNOT (control i, target j) and CZ. -/
theorem controlled_gates_apply (hi : (ψ 1 : ℂ) = Complex.I) (i j : Fin n) (h : i ≠ j)
    (f : L) (x : Fin n → B) :
    E ((τ (integralCanonicalDifferenceRoot F n ψ hψ i j h 1)).val f) x =
      E f (Function.update x j (x j + x i)) ∧
    E ((τ (integralCanonicalShortRoot F n ψ hψ i j h 1)).val f) x =
      (if x i = 0 ∨ x j = 0 then 1 else -1) * E f x := by
  let a : Fin n → O := fun k ↦ if x k = 0 then 0 else 1
  have ha : reduceVector F n a = x := bit_representatives n x
  have htwo : (ψ 2 : ℂ) = -1 := by
    rw [show (2 : F) = 1 + 1 by norm_num, ψ.map_add_eq_mul, Units.val_mul, hi,
      Complex.I_mul_I]
  constructor
  · change E (tauL F n ψ hψ _ f) x = _
    rw [tauL_canonicalDifferenceRoot]
    have e := latticeShear_finite F n i j h 1 f a
    rw [ha] at e
    rw [e]
    apply congrArg (E f)
    funext k
    have red (l : Fin n) : Ideal.Quotient.mk (rationalIdeal O 2) (a l) = x l :=
      congrFun ha l
    by_cases hk : k = j
    · subst k
      simp [reduceVector, integralRootShear, red]
    · simp [reduceVector, integralRootShear, hk, red]
  · change E (tauL F n ψ hψ _ f) x = _
    rw [tauL_canonicalShortRoot]
    have e := latticeShortRoot_finite F n ψ hψ i j 1 f a
    rw [ha] at e
    rw [e]
    by_cases p : x i = 0 <;> by_cases q : x j = 0 <;> simp [a, p, q, htwo]

/-- At parameter −2 the negative long root flips exactly the designated bit. -/
theorem wire_lower_two_apply (j : Fin n) (f : L) (x : Fin n → B) :
    E ((τ (integralCanonicalNegativeLongRoot F n ψ hψ j (-2))).val f) x =
      E f (flip x j) := by
  let q := Ideal.Quotient.mk (rationalIdeal O 2)
  have idem (b : B) : b ^ 2 = b := by
    let e := Classical.choice parameters.2.2.2.1
    apply e.injective
    rw [map_pow]
    exact (show ∀ c : F₂, c ^ 2 = c by decide) _
  have adj : residueSquareAdjoint F ψ hψ (q 1) = 1 := by
    apply sub_eq_zero.mp
    apply (binaryCharacter_annihilator F ψ hψ _).mp
    intro b
    rw [sub_mul, map_sub, residueSquareAdjoint_spec, q.map_one, idem, sub_self]
  dsimp only [q] at adj
  have he := congrFun (tauL_negativeLongRoot_two_finite F n ψ hψ j 1 f) x
  change E (tauL F n ψ hψ (integralCanonicalNegativeLongRoot F n ψ hψ j (-2)) f) x = _
  simpa only [mul_one, adj, finitePauliX, LinearMap.coe_mk, AddHom.coe_mk] using he

/-- The middle root of the Weyl word is a linear combination of identity and bit flip. -/
theorem wire_lower_apply (hi : (ψ 1 : ℂ) = Complex.I) (j : Fin n) (f : L) (x : Fin n → B) :
    E ((τ (integralCanonicalNegativeLongRoot F n ψ hψ j (-1))).val f) x =
      ((1 + Complex.I) / 2) * E f x + ((1 - Complex.I) / 2) * E f (flip x j) := by
  let s := (S j).val
  let v := (τ (integralCanonicalNegativeLongRoot F n ψ hψ j (-1))).val
  let T := normalizedLatticeFourier F n ψ hψ
  let a : ℂ := (1 + Complex.I) / 2
  let b : ℂ := (1 - Complex.I) / 2
  have arithmetic (c z : ℂ) (hc : c = 1 ∨ c = Complex.I) :
      c * z = a * z + b * (c * (c * z)) := by
    rcases hc with rfl | rfl
    · dsimp [a, b]
      ring
    · rw [← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
      dsimp [a, b]
      ring
  have poly (g : L) : s g = a • g + b • s (s g) := by
    apply (latticeEquivFinite F n).injective
    funext y
    rw [map_add, map_smul, map_smul]
    let c := if y j = 0 then (1 : ℂ) else Complex.I
    have eval (v : L) : E (s v) y = c * E v y := wire_phase_apply n ψ hψ hi j v y
    have hc : c = 1 ∨ c = Complex.I := by dsimp [c]; split <;> simp
    change E (s g) y = a * E g y + b * E (s (s g)) y
    rw [eval (s g), eval g]
    exact arithmetic c _ hc
  have conj (g : L) : v g = T.symm (s (T g)) := by
    have he := tauL_negativeLongRoot F n ψ hψ j (-1) g
    rw [neg_neg] at he
    exact he.trans (congrArg T.symm (tauL_canonicalLongRoot F n ψ hψ j 1 (T g)).symm)
  have vsq : T.symm (s (s (T f))) = v (v f) := by
    rw [conj (v f), conj f, T.apply_symm_apply]
  have sum : v f = a • f + b • v (v f) := by
    calc
      v f = T.symm (s (T f)) := conj f
      _ = T.symm (a • T f + b • s (s (T f))) := congrArg T.symm (poly (T f))
      _ = _ := by rw [map_add, map_smul, map_smul, T.symm_apply_apply, vsq]
  let r := integralCanonicalNegativeLongRootHom F n ψ hψ j
  let t := Multiplicative.ofAdd (-1 : O)
  have tt : t * t = Multiplicative.ofAdd (-2 : O) := by
    change Multiplicative.ofAdd ((-1 : O) + -1) = Multiplicative.ofAdd (-2)
    norm_num
  have twice := (r.map_mul t t).symm.trans (congrArg r tt)
  have op := ((τ).map_mul (r t) (r t)).symm.trans (congrArg (fun g ↦ τ g) twice)
  have step : E (v (v f)) x = E f (flip x j) := by
    have he := congrArg (fun u : U ↦ E (u.val f) x) op
    dsimp only [Units.val_mul, Module.End.mul_apply] at he
    exact Eq.trans (b := E ((τ (integralCanonicalNegativeLongRoot F n ψ hψ j (-2))).val f) x)
      he (wire_lower_two_apply n ψ hψ j f x)
  change E (v f) x = _
  rw [sum, map_add, map_smul, map_smul]
  change a * E f x + b * E (v (v f)) x = _
  rw [step]

/-- The actual long-root word is the coordinate copy of the phased matrix in (4.2). -/
theorem wire_weyl_apply (hi : (ψ 1 : ℂ) = Complex.I) (j : Fin n) (f : L) (x : Fin n → B) :
    E ((W j).val f) x = ((1 + Complex.I) / 2) * (σ (x j) * E f x + E f (flip x j)) := by
  have arithmetic (z v : ℂ) :
      (if x j = 0 then 1 else Complex.I) *
        (((1 + Complex.I) / 2) * ((if x j = 0 then 1 else Complex.I) * z) +
        ((1 - Complex.I) / 2) * ((if x j - 1 = 0 then 1 else Complex.I) * v)) =
        ((1 + Complex.I) / 2) * (σ (x j) * z + v) := by
    by_cases hx : x j = 0
    · simp [hx, CharTwo.neg_eq]; ring_nf; simp [Complex.I_sq]; ring
    · have hx' : x j = 1 := by
        simpa [reduceVector, hx] using (congrFun (bit_representatives n x) j).symm
      simp [hx']; ring_nf; simp [Complex.I_sq]; ring
  let p := integralCanonicalLongRoot F n ψ hψ j 1
  let m := integralCanonicalNegativeLongRoot F n ψ hψ j (-1)
  have word : wireWeyl n ψ hψ j = p * m * p := by
    unfold wireWeyl canonicalRootWeylWord
    simp only [inv_one, Units.val_one]
    rfl
  have triple {A : Type} [Monoid A] (ρ : A →* U) (g h : A) :
      (ρ (g * h * g)).val f = (ρ g).val ((ρ h).val ((ρ g).val f)) := by
    simp only [map_mul, Units.val_mul, Module.End.mul_apply]
  have e := (congrArg (fun g ↦ (τ g).val f) word).trans (triple τ p m)
  let g := (S j).val f
  let y : Fin n → B := flip x j
  let d := fun z : Fin n → B ↦ if z j = 0 then (1 : ℂ) else Complex.I
  let a : ℂ := (1 + Complex.I) / 2
  let b : ℂ := (1 - Complex.I) / 2
  calc
    E ((W j).val f) x = E ((S j).val ((τ m).val g)) x :=
      congrArg (fun v : L ↦ E v x) e
    _ = d x * E ((τ m).val g) x := wire_phase_apply n ψ hψ hi j _ x
    _ = d x * (a * E g x + b * E g y) :=
      congrArg (d x * ·) (wire_lower_apply n ψ hψ hi j g x)
    _ = d x * (a * (d x * E f x) + b * (d y * E f y)) :=
      congrArg₂ (fun l r : ℂ ↦ d x * (a * l + b * r))
        (wire_phase_apply n ψ hψ hi j f x) (wire_phase_apply n ψ hψ hi j f y)
    _ = _ := by
      have hy : y j = x j - 1 := by simp [y, Pi.sub_apply]
      simpa only [d, hy] using arithmetic (E f x) (E f y)

/-- Every entry of S, W, CNOT and CZ in any rank belongs to the field ℚ(i). -/
theorem canonical_generator_entries (hi : (ψ 1 : ℂ) = Complex.I) (u : U)
    (hu : u ∈ wireGenerators n ψ hψ W) (x y : Fin n → B) :
    residueMatrix n u.val x y ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) := by
  let K := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  let f : L := (latticeEquivFinite F n).symm (Pi.single y (1 : ℂ))
  have δ (b : Fin n → B) : E f b ∈ K := by
    change ((latticeEquivFinite F n) ((latticeEquivFinite F n).symm _) b) ∈ K
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : y = b <;> simp [h]
  have imag : Complex.I ∈ K := IntermediateField.mem_adjoin_simple_self ℚ Complex.I
  have coeff : (1 + Complex.I) / 2 ∈ K :=
    K.div_mem (K.add_mem K.one_mem imag) (K.natCast_mem 2)
  have sign_mem (b : B) : σ b ∈ K := by
    by_cases h : b = 0 <;> simp [h]
  change E (u.val f) x ∈ K
  rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
  · rw [wire_phase_apply n ψ hψ hi]
    exact K.mul_mem (by split_ifs <;> first | exact K.one_mem | exact imag) (δ x)
  · rw [wire_weyl_apply n ψ hψ hi]
    exact K.mul_mem coeff (K.add_mem (K.mul_mem (sign_mem _) (δ x)) (δ _))
  · rw [(controlled_gates_apply n ψ hψ hi i j h f x).1]
    exact δ _
  · rw [(controlled_gates_apply n ψ hψ hi i j h f x).2]
    exact K.mul_mem (by split_ifs <;> simp) (δ x)

/-- The replacement operator acts by the real normalized Hadamard block on each bit pair. -/
theorem wire_hadamard_apply (hi : (ψ 1 : ℂ) = Complex.I) (j : Fin n) (f : L) (x : Fin n → B) :
    E ((H j).val f) x = (Real.sqrt 2 : ℂ)⁻¹ * (σ (x j) * E f x + E f (flip x j)) := by
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0)
    hadamard_phase_calculation.2.1
  have e : zetaEight * (Real.sqrt 2 : ℂ)⁻¹ = (1 + Complex.I) / 2 := by
    simpa [hadamard] using he
  change E ((latticeScalar F n zetaEightUnit⁻¹).val ((W j).val f)) x = _
  rw [latticeScalar_apply, map_smul]
  change zetaEight⁻¹ * E ((W j).val f) x = _
  rw [wire_weyl_apply n ψ hψ hi, ← e]
  field_simp [show zetaEight ≠ 0 from Complex.exp_ne_zero _]

/-- The real gate set produces the eighth-root scalar, via the word (SH)³. -/
theorem real_gate_phase (hi : (ψ 1 : ℂ) = Complex.I) (j : Fin n) :
    (S j * H j) ^ 3 = latticeScalar F n zetaEightUnit := by
  let d : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hd : d ^ 2 = 1 / 2 := by
    change ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = _
    rw [inv_pow]
    have e : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [e, one_div]
  have hd3 : d ^ 3 = d / 2 := by rw [pow_succ, hd]; ring
  have hz : (zetaEightUnit : ℂ) = (1 + Complex.I) * d := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0)
      hadamard_phase_calculation.2.1
    have e : zetaEight * d = (1 + Complex.I) / 2 := by simpa [hadamard, d] using h
    change zetaEight = _
    linear_combination 2 * d * e - 2 * zetaEight * hd
  let u := S j * H j
  have step (g : L) (y : Fin n → B) : E (u.val g) y =
      (if y j = 0 then 1 else Complex.I) * (d * (σ (y j) * E g y + E g (flip y j))) := by
    change E ((S j).val ((H j).val g)) y = _
    rw [wire_phase_apply n ψ hψ hi, wire_hadamard_apply n ψ hψ hi]
  have back (y : Fin n → B) : flip (flip y j) j = y := by
    ext k
    change (y k - _ ) - _ = y k
    simp [sub_eq_add_neg, CharTwo.neg_eq, add_assoc, CharTwo.add_self_eq_zero]
  apply latticeUnit_ext F n (u ^ 3) (latticeScalar F n zetaEightUnit)
  intro f
  funext x
  rw [show u ^ 3 = u * (u * u) by rw [pow_succ, pow_two, mul_assoc], latticeScalar_apply, map_smul]
  change E (u.val (u.val (u.val f))) x = (zetaEightUnit : ℂ) * E f x
  simp only [step, back, hz]
  by_cases hx : x j = 0
  · simp [hx, Pi.sub_apply, CharTwo.neg_eq]
    ring_nf
    simp [hd3, Complex.I_sq]
    ring
  · have hx' : x j = 1 := by
      simpa [reduceVector, hx] using (congrFun (bit_representatives n x) j).symm
    simp [hx', Pi.sub_apply]
    ring_nf
    simp [hd3, Complex.I_sq]
    ring

/-- In positive rank the two gate closures differ, and the real gate group differs from Gₙ. -/
theorem hadamard_changes_group (hi : (ψ 1 : ℂ) = Complex.I) (hn : 0 < n) :
    let C := Subgroup.closure (wireGenerators n ψ hψ W)
    let D := Subgroup.closure (wireGenerators n ψ hψ H)
    C ≤ G n ψ hψ ∧ latticeScalar F n zetaEightUnit ∈ D ∧
      latticeScalar F n zetaEightUnit ∉ G n ψ hψ ∧ C ≠ D ∧ G n ψ hψ ≠ D := by
  let C := Subgroup.closure (wireGenerators n ψ hψ W)
  let D := Subgroup.closure (wireGenerators n ψ hψ H)
  have incl : C ≤ G n ψ hψ := by
    apply (Subgroup.closure_le _).mpr
    rintro u (⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩) <;> exact ⟨_, rfl⟩
  let j : Fin n := ⟨0, hn⟩
  have hS : S j ∈ D := Subgroup.subset_closure (Or.inl ⟨j, rfl⟩)
  have hH : H j ∈ D := Subgroup.subset_closure (Or.inr (Or.inl ⟨j, rfl⟩))
  have inside : latticeScalar F n zetaEightUnit ∈ D :=
    real_gate_phase n ψ hψ hi j ▸ D.pow_mem (D.mul_mem hS hH) 3
  have outside : latticeScalar F n zetaEightUnit ∉ G n ψ hψ := by
    rintro ⟨g, hg⟩
    have level : latticeScalar F n zetaEightUnit ∈ latticeWeilLevelTwoOperators F n ψ hψ :=
      ⟨g, tauL_scalar_modTwo F n ψ hψ g zetaEightUnit hg, hg⟩
    have pow := (latticeWeilLevelTwo_scalar_iff F n ψ hψ hn zetaEightUnit).mp level
    rw [congruenceScalarOrder, parameters.1, if_neg Nat.not_even_one] at pow
    have h4 : zetaEight ^ 4 = (1 : ℂ) := congrArg Units.val pow
    have hm : zetaEight ^ 4 = -1 := by
      rw [zetaEight, ← Complex.exp_nat_mul]
      refine Eq.trans ?_ Complex.exp_pi_mul_I
      congr 1
      push_cast
      ring
    exact (by norm_num : (-1 : ℂ) ≠ 1) (hm.symm.trans h4)
  change C ≤ G n ψ hψ ∧ _ ∧ _ ∧ C ≠ D ∧ G n ψ hψ ≠ D
  exact ⟨incl, inside, outside, fun e ↦ outside (incl (e.symm ▸ inside)),
    fun e ↦ outside (e.symm ▸ inside)⟩

end Char2Theta.Dyadic.Q2

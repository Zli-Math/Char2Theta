import Char2Theta.Section4.Q2Normalizer

/-!
# ℚ₂ 的规范 Weyl 算子与 Hadamard 相位

按秩一格的剩余类 0、1 排列 delta 基。在 ψ(1)=i 时比较正长根、归一化 Fourier
与规范 Weyl 根词的实际矩阵，计算式 (4.2) 及奇单位参数的 Weyl 和环面作用。
-/
set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.Q2
open scoped Char2Theta.Dyadic.BorelTopology Matrix
local notation "F" => ℚ_[2]
local notation "O" => Integers F
local notation "L" => (LocalLatticeSpace F 1)

/-- Index the two rank-one lattice classes by their residues 0 and 1. -/
def bitPoint : Fin 2 ≃ (Fin 1 → R O) :=
  (Classical.choice parameters.2.2.2.1).symm.toEquiv.trans (Equiv.funUnique (Fin 1) (R O)).symm

/-- Values on the two residue classes, in the order used for the matrices of (4.2). -/
def qubitSpace : L ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (latticeEquivFinite F 1).trans (LinearEquiv.funCongrLeft ℂ ℂ bitPoint)

/-- Matrix of a lattice endomorphism in the two ordered delta coordinates. -/
def qubitMatrix : Module.End ℂ L ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (qubitSpace.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

/-- The positive root gate at parameter one. -/
def phaseGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- The real normalized Hadamard matrix. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]

/-- The eighth root with positive real and imaginary parts. -/
def zetaEight : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

variable (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "τ" => tauL F 1 ψ hψ
local notation "x₊" => integralCanonicalLongRootHom F 1 ψ hψ (0 : Fin 1)
local notation "x₋" => integralCanonicalNegativeLongRootHom F 1 ψ hψ (0 : Fin 1)
local notation "w" => canonicalRootWeylWord x₊ x₋
local notation "hₐ" => canonicalRootTorusWord x₊ x₋
local notation "W" => qubitMatrix (τ (integralCanonicalWeyl F 1 ψ hψ))
local notation "red₄" => Ideal.Quotient.mk (rationalIdeal O 4)

/-- The simultaneous canonical Weyl lift is the long-root word in rank one. -/
theorem weyl_rank_one_word :
  integralCanonicalWeyl F 1 ψ hψ = w 1 := by
  let pos := integralCanonicalLongRoot F 1 ψ hψ 0 1
  let neg := integralCanonicalNegativeLongRoot F 1 ψ hψ 0 (-1)
  change integralCanonicalWeyl F 1 ψ hψ = pos * neg * pos
  have hn := integralCanonicalNegativeLongRoot_val F 1 ψ hψ 0 (-1)
  have he : neg.val = canonicalNegativeQuadraticRoot F 1 ψ hψ (QuadraticMap.proj 0 0)
      (Multiplicative.ofAdd (-1 : F)) := hn
  apply Subtype.ext
  change derivedIntertwinerWeyl F 1 ψ hψ = pos.val * neg.val * pos.val
  refine Eq.trans ?_ (congrArg (fun b ↦ pos.val * b * pos.val) he.symm)
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  dsimp only [pos, integralCanonicalLongRoot, derivedIntertwinerWeyl, canonicalLongRoot,
    canonicalQuadraticRoot, derivedIntertwinerUpper, canonicalNegativeQuadraticRoot,
    MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  simp [standardLocalQuadraticForm]
  apply congrArg (localIntertwinerLower F 1 ψ hψ)
  ext v
  simp [QuadraticMap.smul_apply, smul_eq_mul]

/-- The integral positive long-root lift at parameter one acts by S. -/
theorem qubit_long_root (hi : (ψ 1 : ℂ) = Complex.I) :
  qubitMatrix (τ (integralCanonicalLongRoot F 1 ψ hψ 0 1)) = phaseGate := by
  let e := (Classical.choice parameters.2.2.2.1).symm
  have p0 : bitPoint 0 = reduceVector F 1 0 := by
    funext k
    exact (map_zero e).trans (map_zero _).symm
  have p1 : bitPoint 1 = reduceVector F 1 1 := by
    funext k
    exact (map_one e).trans (map_one _).symm
  ext i j
  let f := qubitSpace.symm (Pi.single j (1 : ℂ))
  have hf (k : Fin 2) : latticeEquivFinite F 1 f (bitPoint k) = (Pi.single j (1 : ℂ) : Fin 2 → ℂ) k :=
    congrFun (qubitSpace.apply_symm_apply (Pi.single j 1)) k
  change latticeEquivFinite F 1 (τ (integralCanonicalLongRoot F 1 ψ hψ 0 1) f) (bitPoint i) = _
  rw [tauL_canonicalLongRoot]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [p0, latticeLongRoot_finite, ← p0, hf]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [phaseGate]
  · rw [p1, latticeLongRoot_finite, ← p1, hf]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [phaseGate, hi]

/-- The positive self-dual lattice Fourier transform acts by the real Hadamard matrix. -/
theorem qubit_fourier (hi : (ψ 1 : ℂ) = Complex.I) :
  qubitMatrix (normalizedLatticeFourier F 1 ψ hψ).toLinearMap = hadamard := by
  let e := (Classical.choice parameters.2.2.2.1).symm
  have p0 : bitPoint 0 = reduceVector F 1 0 := funext fun _ ↦ (map_zero e).trans (map_zero _).symm
  have p1 : bitPoint 1 = reduceVector F 1 1 := funext fun _ ↦ (map_one e).trans (map_one _).symm
  have hc : (ψ 2 : ℂ) = -1 := by
    rw [show (2 : F) = 1 + 1 by norm_num, ψ.map_add_eq_mul, Units.val_mul, hi, Complex.I_mul_I]
  have scale : (latticeFourierScale F 1 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
    have hc' : latticeLabelCard F 1 = 2 := (Fintype.card_congr bitPoint).symm.trans (Fintype.card_fin 2)
    simp [latticeFourierScale, hc']
  ext i j
  let f := qubitSpace.symm (Pi.single j (1 : ℂ))
  have hf (k : Fin 2) : latticeEquivFinite F 1 f (bitPoint k) = (Pi.single j (1 : ℂ) : Fin 2 → ℂ) k :=
    congrFun (qubitSpace.apply_symm_apply (Pi.single j 1)) k
  change latticeEquivFinite F 1 (normalizedLatticeFourier F 1 ψ hψ f) (bitPoint i) = _
  rw [normalizedLatticeFourier_finite]
  change (latticeFourierScale F 1 : ℂ) * finiteFourier F ψ hψ 1 (latticeEquivFinite F 1 f) (bitPoint i) = _
  rw [finiteFourier_apply, scale, ← bitPoint.sum_comp
    (fun a ↦ latticeEquivFinite F 1 f a * fourierPairingChar F ψ hψ 1 a (bitPoint i))]
  simp only [hf, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp [p0, p1, fourierPairingChar_integral, hadamard, hc]

/-- The actual Weyl root word acts as the ordered matrix product SHSHS. -/
theorem weyl_rank_one_product (hi : (ψ 1 : ℂ) = Complex.I) :
  W = phaseGate * hadamard * phaseGate * hadamard * phaseGate := by
  let T := normalizedLatticeFourier F 1 ψ hψ
  let pos := integralCanonicalLongRoot F 1 ψ hψ 0 1
  let neg := integralCanonicalNegativeLongRoot F 1 ψ hψ 0 (-1)
  have inv (f : L) : T.symm f = T f :=
    T.injective ((T.apply_symm_apply f).trans ((normalizedLatticeFourier_involutive F 1 ψ hψ f).symm))
  have lower : τ neg = T.toLinearMap * τ pos * T.toLinearMap := by
    apply LinearMap.ext
    intro f
    have h := tauL_negativeLongRoot F 1 ψ hψ 0 (-1) f
    simp only [neg_neg] at h
    exact h.trans ((inv _).trans (congrArg T (tauL_canonicalLongRoot F 1 ψ hψ 0 1 (T f)).symm))
  have word : integralCanonicalWeyl F 1 ψ hψ = pos * neg * pos := weyl_rank_one_word ψ hψ
  refine (congrArg (fun g ↦ qubitMatrix (τ g)) word).trans ?_
  have hpos : qubitMatrix (τ pos) = phaseGate := qubit_long_root ψ hψ hi
  have hT : qubitMatrix T.toLinearMap = hadamard := qubit_fourier ψ hψ hi
  have triple {A B : Type} [Monoid A] [Monoid B] (p : A →* B) (a b c : A) :
      p (a * b * c) = p a * p b * p c := by rw [map_mul, map_mul]
  have hneg : qubitMatrix (τ neg) = hadamard * phaseGate * hadamard :=
    (congrArg qubitMatrix lower).trans ((triple qubitMatrix.toRingHom.toMonoidHom _ _ _).trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) hT hpos) hT))
  let m := qubitMatrix.toRingHom.toMonoidHom.comp τ
  exact (triple m pos neg pos).trans ((congrArg₂ (· * ·) (congrArg₂ (· * ·) hpos hneg) hpos).trans
    (by simp only [mul_assoc]))

/-- Exact rank-one matrix arithmetic with the positive exponential eighth root. -/
theorem hadamard_phase_calculation :
  phaseGate * hadamard * phaseGate * hadamard * phaseGate = zetaEight • hadamard ∧
    zetaEight • hadamard = ((1 + Complex.I) / 2) • !![(1 : ℂ), 1; 1, -1] ∧
    (zetaEight • hadamard) ^ 2 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let d : ℂ := (Real.sqrt 2 : ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
  have hd : d * d = 2 := by
    dsimp [d]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hd0 : d ≠ 0 := by intro h; rw [h, zero_mul] at hd; norm_num at hd
  have hz : zetaEight = d / 2 + d / 2 * Complex.I := by
    rw [zetaEight, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rfl
  have hphase : zetaEight • hadamard = ((1 + Complex.I) / 2) • B := by
    change zetaEight • (d⁻¹ • B) = _
    rw [smul_smul, hz]
    congr 1
    field_simp
  have word : phaseGate * B * phaseGate * B * phaseGate = (1 + Complex.I) • B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, phaseGate, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have square : B * B = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨?_, hphase, ?_⟩
  · rw [hphase]
    change phaseGate * (d⁻¹ • B) * phaseGate * (d⁻¹ • B) * phaseGate = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, word, smul_smul, smul_smul]
    congr 1
    field_simp
    linear_combination -(1 + Complex.I) * hd
  · rw [hphase, pow_two, Matrix.smul_mul, Matrix.mul_smul, square, smul_smul, smul_smul]
    congr 1
    ring_nf
    simp [Complex.I_sq]

/-- Equation (4.2) in the actual rank-one lattice representation. -/
theorem equation_4_2 (hi : (ψ 1 : ℂ) = Complex.I) :
  W = zetaEight • hadamard ∧ W = ((1 + Complex.I) / 2) • !![(1 : ℂ), 1; 1, -1] ∧
    W ^ 2 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have eq := (weyl_rank_one_product ψ hψ hi).trans hadamard_phase_calculation.1
  exact ⟨eq, eq.trans hadamard_phase_calculation.2.1,
    (congrArg (fun M ↦ M ^ 2) eq).trans hadamard_phase_calculation.2.2⟩

/-- Weyl and torus actions for every odd unit in the two exhaustive residue classes. -/
theorem odd_unit_weyl_torus (hi : (ψ 1 : ℂ) = Complex.I) (a : Oˣ) :
  (red₄ (a : O) = 1 ∨ red₄ (a : O) = -1) ∧
    (red₄ (a : O) = 1 →
      qubitMatrix (τ (w a)) = zetaEight • hadamard ∧ qubitMatrix (τ (hₐ a)) = 1) ∧
    (red₄ (a : O) = -1 →
      qubitMatrix (τ (w a)) = zetaEight⁻¹ • hadamard ∧ qubitMatrix (τ (hₐ a)) = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let m := qubitMatrix.toRingHom.toMonoidHom.comp τ
  let q := Ideal.Quotient.mk (rationalIdeal O 4)
  let b := Classical.choice parameters.2.2.2.2
  have cases₄ : q (a : O) = 1 ∨ q (a : O) = -1 := by
    let u := Units.map (b.toRingHom.comp q).toMonoidHom a
    have allUnits : ∀ v : (ZMod 4)ˣ, v = 1 ∨ v = -1 := by decide
    rcases allUnits u with e | e
    · left
      apply b.injective
      exact (congrArg Units.val e).trans b.map_one.symm
    · right
      apply b.injective
      exact (congrArg Units.val e).trans (by simp)
  have same (s t : Oˣ) (hs : q (s : O) = q (t : O)) : m (w s) = m (w t) := by
    have hu : Units.map q.toMonoidHom s = Units.map q.toMonoidHom t := Units.ext hs
    have hi' : q (-(↑s⁻¹ : O)) = q (-(↑t⁻¹ : O)) := by
      let f := Units.map q.toMonoidHom
      have hinv := (f.map_inv s).trans ((congrArg Inv.inv hu).trans (f.map_inv t).symm)
      have hv : q (↑s⁻¹ : O) = q (↑t⁻¹ : O) := congrArg Units.val hinv
      exact (q.map_neg _).trans ((congrArg Neg.neg hv).trans (q.map_neg _).symm)
    have hp := tauL_longRoot_congr F 1 ψ hψ 0 (s : O) (t : O) hs
    have hm := tauL_negativeLongRoot_congr F 1 ψ hψ 0 _ _ hi'
    have triple {A B : Type} [Monoid A] [Monoid B] (p : A →* B) (g h : A) :
        p (g * h * g) = p g * p h * p g := by rw [map_mul, map_mul]
    have word (u : Oˣ) : τ (w u) =
        tauLOperator F 1 ψ hψ (integralCanonicalLongRoot F 1 ψ hψ 0 (u : O)) *
        tauLOperator F 1 ψ hψ (integralCanonicalNegativeLongRoot F 1 ψ hψ 0 (-(↑u⁻¹ : O))) *
        tauLOperator F 1 ψ hψ (integralCanonicalLongRoot F 1 ψ hψ 0 (u : O)) :=
      triple τ (integralCanonicalLongRoot F 1 ψ hψ 0 (u : O))
        (integralCanonicalNegativeLongRoot F 1 ψ hψ 0 (-(↑u⁻¹ : O)))
    exact congrArg qubitMatrix ((word s).trans
      ((congrArg₂ (· * ·) (congrArg₂ (· * ·) hp hm) hp).trans (word t).symm))
  let P := m (w 1)
  let N := m (w (-1))
  have r : W = P := congrArg (fun g ↦ qubitMatrix (τ g)) (weyl_rank_one_word ψ hψ)
  have e := equation_4_2 ψ hψ hi
  have hp : P = zetaEight • hadamard := r.symm.trans e.1
  have hp2 : P * P = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (pow_two P).symm.trans ((congrArg (fun X ↦ X ^ 2) r.symm).trans e.2.2)
  have hw := canonicalRootWeylWord_neg_one x₊ x₋
  have np : N * P = 1 := (m.map_mul (w (-1)) (w 1)).symm.trans
    ((congrArg m ((congrArg (· * w 1) hw).trans (inv_mul_cancel _))).trans m.map_one)
  have pn : P * N = 1 := (m.map_mul (w 1) (w (-1))).symm.trans
    ((congrArg m ((congrArg (w 1 * ·) hw).trans (mul_inv_cancel _))).trans m.map_one)
  have negOfInverse (X Y : Matrix (Fin 2) (Fin 2) ℂ) (h : Y * X = 1)
      (sq : X * X = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) : Y = (-Complex.I) • X := by
    apply left_inv_eq_right_inv h
    rw [Matrix.mul_smul, sq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hn := negOfInverse P N np hp2
  have hz : zetaEight * zetaEight = Complex.I := by
    rw [zetaEight, ← Complex.exp_add]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  have hinv : (-Complex.I) * zetaEight = zetaEight⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc, hz, neg_mul, Complex.I_mul_I, neg_neg]
  have hm : N = zetaEight⁻¹ • hadamard :=
    hn.trans ((congrArg ((-Complex.I) • ·) hp).trans
      ((smul_smul _ _ hadamard).trans (congrArg (· • hadamard) hinv)))
  have hn2 : N * N = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc
      N * N = (-Complex.I) • (P * N) := (congrArg (· * N) hn).trans (Matrix.smul_mul _ _ _)
      _ = _ := congrArg ((-Complex.I) • ·) pn
  refine ⟨cases₄, ?_, ?_⟩
  · intro ha
    have h : m (w a) = P := same a 1 (ha.trans q.map_one.symm)
    refine ⟨h.trans hp, ?_⟩
    change m (w a * w (-1)) = 1
    exact (m.map_mul _ _).trans ((congrArg (· * N) h).trans pn)
  · intro ha
    have h : m (w a) = N := same a (-1) (ha.trans (by simp))
    refine ⟨h.trans hm, ?_⟩
    change m (w a * w (-1)) = _
    exact (m.map_mul _ _).trans ((congrArg (· * N) h).trans hn2)

end Char2Theta.Dyadic.Q2

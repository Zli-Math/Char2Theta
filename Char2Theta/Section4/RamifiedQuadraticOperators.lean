import Char2Theta.Section4.RamifiedQuadraticCoefficients

/-!
# §7.2 分歧二次域的秩一格算子

在 ℚ₂(√2) 的剩余类顺序 0、ϖ、1、1+ϖ 下，陈述两个长根与 Fourier 的矩阵、
规范 Weyl 根词的相位以及实际 Weil 像的生成等式。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.RamifiedQuadratic
open scoped Char2Theta.Dyadic.BorelTopology Matrix Classical
local notation "O" => Integers F
local notation "L" => LocalLatticeSpace F 1
local notation "U" => (Module.End ℂ L)ˣ

def varpiInt : O := ⟨varpi, (integral_basis.1 _).mpr (by simp [varpi])⟩

def orderedPoint : Fin 4 ≃ (Fin 1 → R O) :=
  let bits : Fin 4 ≃ DualNumber F₂ := (finProdFinEquiv (m := 2) (n := 2)).symm
  (bits.trans mod_two_coordinates.choose.symm.toEquiv).trans (Equiv.funUnique _ _).symm

def orderedSpace : L ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  (latticeEquivFinite F 1).trans (LinearEquiv.funCongrLeft ℂ ℂ orderedPoint)

def orderedMatrix : Module.End ℂ L ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (orderedSpace.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

variable (χ : AddChar ℚ_[2] ℂˣ) (h₀ : HasConductorFour (Integers ℚ_[2]).toSubring χ)
local notation "τ" => Representation.asGroupHom (tauL F 1 (psi χ) (psi_conductor χ h₀))
local notation "x₊" => integralCanonicalLongRootHom F 1 (psi χ) (psi_conductor χ h₀) 0
local notation "x₋" => integralCanonicalNegativeLongRootHom F 1 (psi χ) (psi_conductor χ h₀) 0

def longGate (t : O) : U :=
  τ (integralCanonicalLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 t)

def fourierGate : U := LinearMap.GeneralLinearGroup.ofLinearEquiv
  (normalizedLatticeFourier F 1 (psi χ) (psi_conductor χ h₀))

local notation "D" => longGate χ h₀
local notation "H" => fourierGate χ h₀
local notation "q₄" => Ideal.Quotient.mk (rationalIdeal O 4)

/-- The four delta labels reduce the integral representatives 0, ϖ, 1, 1+ϖ in this order. -/
theorem orderedPoint_spec (i : Fin 4) :
    orderedPoint i = reduceVector F 1 (fun _ ↦ ![0, varpiInt, 1, 1 + varpiInt] i) := by
  let e := mod_two_coordinates.choose
  let q := Ideal.Quotient.mk (rationalIdeal O 2)
  have hπ : e (q varpiInt) = (⟨0, 1⟩ : DualNumber F₂) := by
    simpa only [map_zero, map_one] using mod_two_coordinates.choose_spec 0 1 varpiInt rfl
  funext k
  change e.symm ((finProdFinEquiv (m := 2) (n := 2)).symm i) =
    q (![0, varpiInt, 1, 1 + varpiInt] i)
  apply e.symm_apply_eq.mpr
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · change 0 = e (q 0)
    rw [map_zero, map_zero]
  · exact hπ.symm
  · change 1 = e (q 1)
    rw [map_one, map_one]
  · change (⟨1, 1⟩ : DualNumber F₂) = e (q (1 + varpiInt))
    rw [map_add, map_add, map_one, map_one, hπ]
    rfl

/-- Evaluate the upper long root at 1 on each ordered delta using the second coordinate of x². -/
theorem long_one_matrix (hi : (χ 1 : ℂ) = Complex.I) :
    orderedMatrix (D 1 : Module.End ℂ L) = Matrix.diagonal ![1, 1, 1, -1] := by
  let x : Fin 4 → O := ![0, varpiInt, 1, 1 + varpiInt]
  have hc (k : Fin 4) : ell ((x k : F) ^ 2) = ![0, 0, 0, 2] k := by
    change ((x k : F) ^ 2).im = _
    rw [pow_two]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · change (0 : ℚ_[2]) * 0 + 0 * 0 + 0 * 0 * 0 = 0
      norm_num
    · change (0 : ℚ_[2]) * 1 + 1 * 0 + 0 * 1 * 1 = 0
      norm_num
    · change (1 : ℚ_[2]) * 0 + 0 * 1 + 0 * 0 * 0 = 0
      norm_num
    · change (1 + 0 : ℚ_[2]) * (0 + 1) + (0 + 1) * (1 + 0) + 0 * (0 + 1) * (0 + 1) = 2
      norm_num
  have h₂ : (χ 2 : ℂ) = -1 := by
    rw [show (2 : ℚ_[2]) = 1 + 1 by norm_num, χ.map_add_eq_mul, Units.val_mul, hi, Complex.I_mul_I]
  have hv (k : Fin 4) : (psi χ ((1 : F) * (x k : F) ^ 2) : ℂ) = ![1, 1, 1, -1] k := by
    rw [one_mul]
    change (χ (ell ((x k : F) ^ 2)) : ℂ) = _
    rw [hc]
    fin_cases k <;> simp [h₂, χ.map_zero_eq_one]
  ext i j
  let f := orderedSpace.symm (Pi.single j (1 : ℂ))
  have hf := congrFun (orderedSpace.apply_symm_apply (Pi.single j (1 : ℂ))) i
  change latticeEquivFinite F 1 f (orderedPoint i) = _ at hf
  change latticeEquivFinite F 1 (tauL F 1 (psi χ) (psi_conductor χ h₀)
    (integralCanonicalLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 1) f) (orderedPoint i) = _
  rw [tauL_canonicalLongRoot, orderedPoint_spec, latticeLongRoot_finite, ← orderedPoint_spec, hf]
  change (psi χ ((1 : F) * (x i : F) ^ 2) : ℂ) * _ = _
  rw [hv]
  by_cases h : i = j <;> simp [h]

/-- Evaluate the upper long root at ϖ using the second coordinate of ϖx² and χ(1) = i. -/
theorem long_varpi_matrix (hi : (χ 1 : ℂ) = Complex.I) :
    orderedMatrix (D varpiInt : Module.End ℂ L) =
      Matrix.diagonal ![1, -1, Complex.I, -Complex.I] := by
  let x : Fin 4 → O := ![0, varpiInt, 1, 1 + varpiInt]
  have coord (y : F) : ell (varpi * y ^ 2) = y.re ^ 2 + 2 * y.im ^ 2 := by
    rw [pow_two]
    change 0 * _ + 1 * (y.re * y.re + 2 * y.im * y.im) + 0 * 1 * _ = _
    ring
  have hc (k : Fin 4) : ell (varpi * (x k : F) ^ 2) = ![0, 2, 1, 3] k := by
    rw [coord]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · change (0 : ℚ_[2]) ^ 2 + 2 * 0 ^ 2 = 0
      norm_num
    · change (0 : ℚ_[2]) ^ 2 + 2 * 1 ^ 2 = 2
      norm_num
    · change (1 : ℚ_[2]) ^ 2 + 2 * 0 ^ 2 = 1
      norm_num
    · change (1 + 0 : ℚ_[2]) ^ 2 + 2 * (0 + 1) ^ 2 = 3
      norm_num
  have h₂ : (χ 2 : ℂ) = -1 := by
    rw [show (2 : ℚ_[2]) = 1 + 1 by norm_num, χ.map_add_eq_mul, Units.val_mul, hi, Complex.I_mul_I]
  have h₃ : (χ 3 : ℂ) = -Complex.I := by
    rw [show (3 : ℚ_[2]) = 2 + 1 by norm_num, χ.map_add_eq_mul, Units.val_mul, h₂, hi, neg_one_mul]
  have hv (k : Fin 4) : (psi χ (varpi * (x k : F) ^ 2) : ℂ) =
      ![1, -1, Complex.I, -Complex.I] k := by
    change (χ (ell (varpi * (x k : F) ^ 2)) : ℂ) = _
    rw [hc]
    fin_cases k <;> simp [h₂, h₃, hi, χ.map_zero_eq_one]
  ext i j
  let f := orderedSpace.symm (Pi.single j (1 : ℂ))
  have hf := congrFun (orderedSpace.apply_symm_apply (Pi.single j (1 : ℂ))) i
  change latticeEquivFinite F 1 f (orderedPoint i) = _ at hf
  change latticeEquivFinite F 1 (tauL F 1 (psi χ) (psi_conductor χ h₀)
    (integralCanonicalLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 varpiInt) f) (orderedPoint i) = _
  rw [tauL_canonicalLongRoot, orderedPoint_spec, latticeLongRoot_finite, ← orderedPoint_spec, hf]
  change (psi χ (varpi * (x i : F) ^ 2) : ℂ) * _ = _
  rw [hv]
  by_cases h : i = j <;> simp [h]

/-- The binary second-coordinate pairing gives the Fourier kernel (−1)^(ad+bc)/2. -/
theorem fourier_matrix :
    orderedMatrix (H : Module.End ℂ L) =
      (2 : ℂ)⁻¹ • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1] := by
  let q := Ideal.Quotient.mk (rationalIdeal O 2)
  let p := q varpiInt
  let B := binaryCharacter F (psi χ) (psi_conductor χ h₀)
  have h₁ : B 1 = 0 := by
    simpa only [map_one, map_zero] using binary_second_coordinate χ (psi_conductor χ h₀) 1 0 1 rfl
  have hp : B p = 1 := by
    simpa only [map_one] using binary_second_coordinate χ (psi_conductor χ h₀) 0 1 varpiInt rfl
  have hs : p * p = 0 := by
    have hv : varpiInt * varpiInt = 2 := Subtype.ext (by
      change varpi * varpi = 2
      rw [← pow_two, varpi_uniformizer.1])
    change q varpiInt * q varpiInt = 0
    rw [← map_mul, hv, map_ofNat]
    exact CharP.cast_eq_zero _ 2
  have point (k : Fin 4) : orderedPoint k 0 = ![0, p, 1, 1 + p] k := by
    rw [orderedPoint_spec]
    change q (![0, varpiInt, 1, 1 + varpiInt] k) = _
    fin_cases k <;> simp [p]
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]
  have kernel (i j : Fin 4) : fourierPairingChar F (psi χ) (psi_conductor χ h₀) 1
      (orderedPoint j) (orderedPoint i) = M i j := by
    change (∏ k : Fin 1, (characterModTwo F (psi χ) (psi_conductor χ h₀)
      (orderedPoint j k * orderedPoint i k) : ℂ)) = _
    rw [Fin.prod_univ_one, ← binaryCharacterValue_spec]
    change sign (B (orderedPoint j 0 * orderedPoint i 0)) = _
    rw [point, point]
    fin_cases i <;> fin_cases j <;> simp [M, mul_add, add_mul, hs, h₁, hp]
  have card : latticeLabelCard F 1 = 4 :=
    (Fintype.card_congr orderedPoint).symm.trans (Fintype.card_fin 4)
  have scale : (latticeFourierScale F 1 : ℂ) = (2 : ℂ)⁻¹ := by
    have h : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    simp [latticeFourierScale, card, h]
  ext i j
  let f := orderedSpace.symm (Pi.single j (1 : ℂ))
  have hf (k : Fin 4) : latticeEquivFinite F 1 f (orderedPoint k) = (Pi.single j (1 : ℂ) : Fin 4 → ℂ) k :=
    congrFun (orderedSpace.apply_symm_apply (Pi.single j 1)) k
  change latticeEquivFinite F 1 (normalizedLatticeFourier F 1 (psi χ) (psi_conductor χ h₀) f)
    (orderedPoint i) = _
  rw [normalizedLatticeFourier_finite]
  change (latticeFourierScale F 1 : ℂ) * finiteFourier F (psi χ) (psi_conductor χ h₀) 1
    (latticeEquivFinite F 1 f) (orderedPoint i) = _
  rw [finiteFourier_apply, scale, ← orderedPoint.sum_comp
    (fun a ↦ latticeEquivFinite F 1 f a * fourierPairingChar F (psi χ) (psi_conductor χ h₀) 1 a (orderedPoint i))]
  simp only [hf, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [kernel]
  rfl

/-- Fourier involution and multiplication of the ordered matrices give the two identities of §7.2. -/
theorem gate_relations (hi : (χ 1 : ℂ) = Complex.I) :
    H ^ 2 = 1 ∧ D 1 * H * D 1 * H * D 1 = H := by
  constructor
  · apply Units.ext
    apply LinearMap.ext
    intro f
    exact normalizedLatticeFourier_involutive F 1 (psi χ) (psi_conductor χ h₀) f
  · apply Units.ext
    apply orderedMatrix.injective
    simp only [Units.val_mul, map_mul, long_one_matrix χ h₀ hi, fourier_matrix χ h₀]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.sum_univ_four, Matrix.smul_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- The integral lower root at t is Fourier conjugation of the upper root at −t. -/
theorem lower_gate (t : O) :
    τ (integralCanonicalNegativeLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 t) =
      H⁻¹ * D (-t) * H := by
  apply Units.ext
  apply LinearMap.ext
  intro f
  let T := normalizedLatticeFourier F 1 (psi χ) (psi_conductor χ h₀)
  exact (tauL_negativeLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 t f).trans
    (congrArg T.symm (tauL_canonicalLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 (-t) (T f)).symm)

/-- The rank-one Weyl word at 1 has middle parameter −1 and acts as the normalized Fourier operator. -/
theorem canonical_weyl_gate (hi : (χ 1 : ℂ) = Complex.I) :
    integralCanonicalWeyl F 1 (psi χ) (psi_conductor χ h₀) = canonicalRootWeylWord x₊ x₋ 1 ∧
      τ (canonicalRootWeylWord x₊ x₋ 1) = H := by
  have wordGen (E : Type) [NormedField E] [NormedAlgebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E]
      (ψ : AddChar E ℂˣ)
      (hψ : HasConductorFour (Integers E).toSubring ψ) :
      integralCanonicalWeyl E 1 ψ hψ = canonicalRootWeylWord
        (integralCanonicalLongRootHom E 1 ψ hψ 0) (integralCanonicalNegativeLongRootHom E 1 ψ hψ 0) 1 := by
    clear * - E ψ hψ
    let pos := integralCanonicalLongRoot E 1 ψ hψ 0 1
    let neg := integralCanonicalNegativeLongRoot E 1 ψ hψ 0 (-1)
    change integralCanonicalWeyl E 1 ψ hψ = pos * neg * pos
    let Q : QuadraticForm E (Fin 1 → E) := QuadraticMap.proj 0 0
    let S := standardLocalQuadraticForm E 1
    have hup : ((1 : Integers E) : E) • Q = S := by
      ext v
      simp [S, Q, standardLocalQuadraticForm]
    have hneg : ((-1 : Integers E) : E) = (-1 : E) :=
      (map_neg (Integers E).val 1).trans (congrArg Neg.neg (map_one (Integers E).val))
    have hlow : -(((-1 : Integers E) : E) • Q) = S := by
      rw [hneg]
      ext v
      simp [S, Q, standardLocalQuadraticForm, QuadraticMap.smul_apply, smul_eq_mul]
    have hp : pos.val.val = localIntertwinerUpper E 1 ψ hψ S :=
      congrArg (localIntertwinerUpper E 1 ψ hψ) hup
    have hn := integralCanonicalNegativeLongRoot_val E 1 ψ hψ 0 (-1)
    have hm : neg.val.val = localIntertwinerLower E 1 ψ hψ S :=
      (congrArg (fun a : Mp E 1 ψ hψ ↦ a.val) hn).trans
        (congrArg (localIntertwinerLower E 1 ψ hψ) hlow)
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg₂ (fun a b : LocalIntertwiner E 1 ψ hψ ↦ a * b * a) hp hm).symm
  refine ⟨wordGen F (psi χ) (psi_conductor χ h₀), ?_⟩
  let p := integralCanonicalLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 1
  let m := integralCanonicalNegativeLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 (-1)
  have wordAux {R G : Type} [CommRing R] [Group G] (f g : Multiplicative R →* G) :
      canonicalRootWeylWord f g 1 =
        f (Multiplicative.ofAdd 1) * g (Multiplicative.ofAdd (-1)) * f (Multiplicative.ofAdd 1) := by
    unfold canonicalRootWeylWord
    simp only [inv_one, Units.val_one]
  have word : canonicalRootWeylWord x₊ x₋ 1 = p * m * p := wordAux x₊ x₋
  have triple {A B : Type} [Monoid A] [Monoid B] (ρ : A →* B) (g h : A) :
      ρ (g * h * g) = ρ g * ρ h * ρ g :=
    (ρ.map_mul _ _).trans (congrArg (· * ρ g) (ρ.map_mul g h))
  have product {G : Type} [Group G] (a h b : G) (hs : h ^ 2 = 1)
      (hl : b = h⁻¹ * a * h) (hb : a * h * a * h * a = h) : a * b * a = h := by
    have hh : h⁻¹ = h := inv_eq_of_mul_eq_one_right ((pow_two h).symm.trans hs)
    rw [hl, hh]
    simpa only [mul_assoc] using hb
  have hn : τ m = H⁻¹ * D 1 * H := (lower_gate χ h₀ (-1)).trans
    (congrArg (fun t : O ↦ H⁻¹ * D t * H) (neg_neg (1 : O)))
  have gates := gate_relations χ h₀ hi
  exact (congrArg τ word).trans
    ((triple τ p m).trans (product (D 1) H (τ m) gates.1 hn gates.2))

/-- Use both coordinates modulo four and additivity of the upper root representation. -/
theorem long_gate_coordinates (t : O) :
    ∃ a b : Fin 4, q₄ t = q₄ ((a.val : O) + (b.val : O) * varpiInt) ∧
      D t = D 1 ^ a.val * D varpiInt ^ b.val := by
  obtain ⟨e, he⟩ := mod_four_coordinates.2
  let z := e (q₄ t)
  let a : Fin 4 := ⟨z.re.val, z.re.val_lt⟩
  let b : Fin 4 := ⟨z.im.val, z.im.val_lt⟩
  have hπ : e (q₄ varpiInt) = (⟨0, 1⟩ : QuadraticAlgebra (ZMod 4) 2 0) := by
    simpa only [map_zero, map_one] using he 0 1 varpiInt rfl
  have hc : q₄ t = q₄ ((a.val : O) + (b.val : O) * varpiInt) := by
    apply e.injective
    change z = e (q₄ _)
    simp only [map_add, map_mul, map_natCast, hπ]
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      <;> simp [a, b]
  refine ⟨a, b, hc, ?_⟩
  have hD : D t = D ((a.val : O) + (b.val : O) * varpiInt) :=
    Units.ext (tauL_longRoot_congr F 1 (psi χ) (psi_conductor χ h₀) 0 _ _ hc)
  refine hD.trans ?_
  let ρ : Multiplicative O →* U := MonoidHom.comp τ x₊
  have addpow {A G : Type} [AddCommMonoid A] [Monoid G] (f : Multiplicative A →* G)
      (i j : ℕ) (x y : A) : f (.ofAdd (i • x + j • y)) =
        f (.ofAdd x) ^ i * f (.ofAdd y) ^ j := by
    rw [ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_pow, map_pow]
  change ρ (.ofAdd ((a.val : O) + (b.val : O) * varpiInt)) =
    ρ (.ofAdd 1) ^ a.val * ρ (.ofAdd varpiInt) ^ b.val
  simpa only [nsmul_eq_mul, mul_one] using addpow ρ a.val b.val 1 varpiInt

/-- The Weyl word supplies the Fourier generator; the integral root generators give the reverse inclusion. -/
theorem latticeWeilImage_eq_closure (hi : (χ 1 : ℂ) = Complex.I) :
    latticeWeilImage F 1 (psi χ) (psi_conductor χ h₀) =
      Subgroup.closure ({D 1, D varpiInt, H} : Set U) := by
  let C := Subgroup.closure ({D 1, D varpiInt, H} : Set U)
  have h₁ : D 1 ∈ C := Subgroup.subset_closure (Or.inl rfl)
  have hπ : D varpiInt ∈ C := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have hH : H ∈ C := Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have upper (t : O) : D t ∈ C := by
    obtain ⟨a, b, _, eq⟩ := long_gate_coordinates χ h₀ t
    exact eq.symm ▸ C.mul_mem (C.pow_mem h₁ a.val) (C.pow_mem hπ b.val)
  have fromRoots {A B : Type} [Group A] [Group B] (f : A →* B) (s : Set A)
      (V : Subgroup B) (gen : Subgroup.closure s = ⊤)
      (incl : ∀ g ∈ s, f g ∈ V) : f.range ≤ V := by
    rw [f.range_eq_map, ← gen, f.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    exact incl g hg
  apply le_antisymm
  · apply fromRoots τ (integralCanonicalRootSet F 1 (psi χ) (psi_conductor χ h₀)) C
      (integralCanonicalRoots_generate F 1 (psi χ) (psi_conductor χ h₀) (by decide))
    intro g hg
    rcases hg with ⟨i, t, rfl⟩ | ⟨i, j, hij, _⟩ | ⟨i, j, hij, _⟩ | ⟨i, t, rfl⟩ | ⟨i, j, hij, _⟩
    · have hi₀ := Subsingleton.elim i (0 : Fin 1)
      subst i
      exact upper t
    · exact (hij (Subsingleton.elim i j)).elim
    · exact (hij (Subsingleton.elim i j)).elim
    · have lower : τ (integralCanonicalNegativeLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 t) ∈ C :=
        (lower_gate χ h₀ t).symm ▸ C.mul_mem (C.mul_mem (C.inv_mem hH) (upper (-t))) hH
      have hi₀ := Subsingleton.elim i (0 : Fin 1)
      subst i
      exact lower
    · exact (hij (Subsingleton.elim i j)).elim
  · apply (Subgroup.closure_le _).2
    rintro g (rfl | rfl | heq)
    · exact ⟨integralCanonicalLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 1, rfl⟩
    · exact ⟨integralCanonicalLongRoot F 1 (psi χ) (psi_conductor χ h₀) 0 varpiInt, rfl⟩
    · change g = H at heq
      exact ⟨canonicalRootWeylWord x₊ x₋ 1, (canonical_weyl_gate χ h₀ hi).2.trans heq.symm⟩

end Char2Theta.Dyadic.RamifiedQuadratic

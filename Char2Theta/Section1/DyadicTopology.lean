import Char2Theta.Section1.DyadicMetaplectic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.RepresentationTheory.Irreducible

/-!
# 实际 metaplectic 群的拓扑与光滑作用（§1.3）

本文件在原实际导出群上指定由辛投影和 Schwartz–Bruhat 向量的离散轨道
共同诱导的拓扑。局部相位与换元的局部恒定性用于验证投影的开性，继而将
已有精确二符号核接到 mathlib 的离散核覆盖定理。底层群、原投影和原作用
均沿用既有定义；拓扑以显式定义提供，不覆盖实际交织群原有的子空间实例。

后半部分统一 `Mp`、`metaplecticProjection`、`omegaPsi`、`metaplecticK` 与 `tauL`
接口，证明积分辛群及其覆盖原像紧开、覆盖投影 proper、实际群局部 profinite，
以及格表示的光滑性和 genuine 性；最后给出原文的不可约 `K`-type 出现条件。
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace Char2Theta.Dyadic
noncomputable section
open Filter Topology

section ActionTopology
variable {G H V : Type*} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup V] [Module ℂ V]

/-- The topology recording the projection and the action on discrete test vectors. -/
@[reducible] def representationTopology (p : G →* H) (ρ : Representation ℂ G V) : TopologicalSpace G :=
  letI : TopologicalSpace V := ⊥
  TopologicalSpace.induced (fun g ↦ (p g, fun v ↦ ρ g v)) inferInstance

variable (p : G →* H) (ρ : Representation ℂ G V)

/-- Continuity into this topology is exactly continuity of the projection and smooth orbits. -/
theorem continuous_representationTopology_iff {X : Type*} [TopologicalSpace X] (f : X → G) :
    letI := representationTopology p ρ
    Continuous f ↔ Continuous (fun x ↦ p (f x)) ∧
      ∀ v, IsLocallyConstant (fun x ↦ ρ (f x) v) := by
  letI : TopologicalSpace V := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  change @Continuous X G _ (TopologicalSpace.induced _ _) f ↔ _
  rw [continuous_induced_rng, continuous_prodMk, continuous_pi_iff]
  simp only [Function.comp_def, IsLocallyConstant.iff_continuous]

/-- The stabilizer topology is a group topology when the projection target is a topological group. -/
theorem representationTopology_isTopologicalGroup [IsTopologicalGroup H] :
    letI := representationTopology p ρ
    IsTopologicalGroup G := by
  letI := representationTopology p ρ
  have hid := (continuous_representationTopology_iff p ρ id).mp continuous_id
  have hp : Continuous p := hid.1
  have hv (v : V) : IsLocallyConstant (fun g ↦ ρ g v) := hid.2 v
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply (continuous_representationTopology_iff p ρ _).mpr
    refine ⟨?_, fun v ↦ ?_⟩
    · convert (hp.comp continuous_fst).mul (hp.comp continuous_snd) using 1
      exact funext fun x ↦ p.map_mul x.1 x.2
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      rintro ⟨a, b⟩
      filter_upwards [((hv (ρ b v)).comp_continuous continuous_fst).eventually_eq (a, b),
        ((hv v).comp_continuous continuous_snd).eventually_eq (a, b)] with g hg₁ hg₂
      change ρ g.2 v = ρ b v at hg₂
      simpa only [map_mul, Module.End.mul_apply, hg₂, Function.comp_def] using hg₁
  · apply (continuous_representationTopology_iff p ρ _).mpr
    refine ⟨?_, fun v ↦ ?_⟩
    · convert hp.inv using 1
      exact funext fun x ↦ p.map_inv x
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro a
      filter_upwards [(hv (ρ a⁻¹ v)).eventually_eq a] with b hb
      apply (ρ.apply_bijective b).injective
      simpa only [Representation.self_inv_apply] using hb.symm

/-- Faithfulness of the test-function action separates points. -/
theorem representationTopology_t2Space (hρ : Function.Injective ρ) :
    letI := representationTopology p ρ
    T2Space G := by
  letI := representationTopology p ρ
  letI : TopologicalSpace V := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  have hc := (continuous_representationTopology_iff p ρ id).mp continuous_id
  apply T2Space.of_injective_continuous (f := fun g v ↦ ρ g v)
  · intro a b h
    apply hρ
    exact LinearMap.ext fun v ↦ congrFun h v
  · exact continuous_pi fun v ↦ (hc.2 v).continuous

end ActionTopology

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
/-- The symplectic matrix topology has continuous multiplication and inversion. -/
theorem symplectic_isTopologicalGroup : IsTopologicalGroup (K F n) := by
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    change Continuous (fun p : K F n × K F n ↦ p.1.val * p.2.val)
    fun_prop
  · apply continuous_induced_rng.mpr
    change Continuous (fun g : K F n ↦ -Matrix.J (Fin n) F * g.val.transpose * Matrix.J (Fin n) F)
    fun_prop

/-- The open matrix chart on which the lower-left block is invertible. -/
abbrev SymplecticBigCell := {g : K F n // IsUnit g.val.toBlocks₂₁}

/-- Left quadratic coordinate chosen from the existing, unique Bruhat decomposition. -/
def symplecticBigCellLeft (g : SymplecticBigCell F n) : QuadraticForm F (Fin n → F) :=
  (symplectic_bigCell_decomposition F n g.val g.property).choose

/-- Linear coordinate of that same decomposition. -/
def symplecticBigCellLinear (g : SymplecticBigCell F n) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  (symplectic_bigCell_decomposition F n g.val g.property).choose_spec.choose

/-- Right quadratic coordinate of that same decomposition. -/
def symplecticBigCellRight (g : SymplecticBigCell F n) : QuadraticForm F (Fin n → F) :=
  (symplectic_bigCell_decomposition F n g.val g.property).choose_spec.choose_spec.choose

omit [FiniteDimensional ℚ_[2] F] in
/-- The chosen coordinates reconstruct the original symplectic matrix. -/
theorem symplecticBigCell_decomposition (g : SymplecticBigCell F n) :
    g.val = symplecticQuadraticShear F n (symplecticBigCellLeft F n g) *
      symplecticLinearChange F n (symplecticBigCellLinear F n g) * symplecticWeyl F n *
      symplecticQuadraticShear F n (symplecticBigCellRight F n g) := by
  unfold symplecticBigCellLeft symplecticBigCellLinear symplecticBigCellRight
  set_option maxRecDepth 4000 in
    exact (symplectic_bigCell_decomposition F n g.val g.property).choose_spec.choose_spec.choose_spec

omit [FiniteDimensional ℚ_[2] F] in
/-- The choice of Bruhat coordinates agrees with explicit rational matrix coordinates. -/
theorem symplecticBigCell_coordinates (g : SymplecticBigCell F n) :
    LinearMap.toMatrix' (symplecticBigCellLinear F n g).toLinearMap =
        -g.val.val.toBlocks₂₁⁻¹ ∧
    LinearMap.toMatrix' (symplecticBigCellLinear F n g).symm.toLinearMap =
        -g.val.val.toBlocks₂₁ ∧
    LinearMap.toMatrix' (quadraticPolarMap F n (symplecticBigCellLeft F n g)) =
        g.val.val.toBlocks₁₁ * g.val.val.toBlocks₂₁⁻¹ ∧
    LinearMap.toMatrix' (quadraticPolarMap F n (symplecticBigCellRight F n g)) =
        g.val.val.toBlocks₂₁⁻¹ * g.val.val.toBlocks₂₂ := by
  let e := symplecticBigCellLinear F n g
  let E := LinearMap.toMatrix' e.toLinearMap
  let I := LinearMap.toMatrix' e.symm.toLinearMap
  let C := g.val.val.toBlocks₂₁
  let P := LinearMap.toMatrix' (quadraticPolarMap F n (symplecticBigCellLeft F n g))
  let R := LinearMap.toMatrix' (quadraticPolarMap F n (symplecticBigCellRight F n g))
  letI : Invertible C := g.property.invertible
  have hm := congrArg Subtype.val (symplecticBigCell_decomposition F n g)
  rw [symplectic_bruhat_matrix] at hm
  have hA : g.val.val.toBlocks₁₁ = -P * I := congrArg Matrix.toBlocks₁₁ hm
  have hC : C = -I := congrArg Matrix.toBlocks₂₁ hm
  have hD : g.val.val.toBlocks₂₂ = -I * R := congrArg Matrix.toBlocks₂₂ hm
  have hI : I = -C := by simpa only [neg_neg] using congrArg Neg.neg hC.symm
  have hEI : E * I = 1 := by
    dsimp [E, I]
    rw [← LinearMap.toMatrix'_comp]
    simp
  have hEC : E * C = -1 := by rw [hC, mul_neg, hEI]
  have hE : E = -C⁻¹ := by
    have h := congrArg (fun M ↦ M * C⁻¹) hEC
    simpa [Matrix.mul_assoc] using h
  refine ⟨hE, hI, ?_, ?_⟩
  · change P = g.val.val.toBlocks₁₁ * C⁻¹
    rw [hA, hI]
    simp [Matrix.mul_assoc]
  · change R = C⁻¹ * g.val.val.toBlocks₂₂
    rw [hD, hI]
    simp

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
/-- The invertible-block chart is open in the original matrix topology. -/
theorem symplecticBigCell_isOpenEmbedding :
    IsOpenEmbedding (Subtype.val : SymplecticBigCell F n → K F n) := by
  apply IsOpen.isOpenEmbedding_subtypeVal
  change IsOpen {g : K F n | IsUnit g.val.toBlocks₂₁}
  have hc : Continuous (fun g : K F n ↦ g.val.toBlocks₂₁) :=
    continuous_matrix fun i j ↦ continuous_subtype_val.matrix_elem (Sum.inr i) (Sum.inl j)
  have ho : IsOpen {g : K F n | g.val.toBlocks₂₁.det ≠ 0} :=
    isOpen_ne_fun hc.matrix_det continuous_const
  simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using ho

/-- All four evaluation maps in the Bruhat chart are continuous. -/
theorem symplecticBigCell_coordinates_continuous :
    Continuous (fun p : (Fin n → F) × SymplecticBigCell F n ↦
      symplecticBigCellLeft F n p.2 p.1) ∧
    Continuous (fun p : (Fin n → F) × SymplecticBigCell F n ↦
      symplecticBigCellLinear F n p.2 p.1) ∧
    Continuous (fun p : (Fin n → F) × SymplecticBigCell F n ↦
      (symplecticBigCellLinear F n p.2).symm p.1) ∧
    Continuous (fun p : (Fin n → F) × SymplecticBigCell F n ↦
      symplecticBigCellRight F n p.2 p.1) := by
  let A (g : SymplecticBigCell F n) := g.val.val.toBlocks₁₁
  let C (g : SymplecticBigCell F n) := g.val.val.toBlocks₂₁
  let D (g : SymplecticBigCell F n) := g.val.val.toBlocks₂₂
  have hA : Continuous A := continuous_matrix fun i j ↦
    (continuous_subtype_val.comp continuous_subtype_val).matrix_elem (Sum.inl i) (Sum.inl j)
  have hC : Continuous C := continuous_matrix fun i j ↦
    (continuous_subtype_val.comp continuous_subtype_val).matrix_elem (Sum.inr i) (Sum.inl j)
  have hD : Continuous D := continuous_matrix fun i j ↦
    (continuous_subtype_val.comp continuous_subtype_val).matrix_elem (Sum.inr i) (Sum.inr j)
  have hI : Continuous (fun g ↦ (C g)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply (continuousAt_matrix_inv (C g) ?_).comp hC.continuousAt
    rw [show (Ring.inverse : F → F) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((C g).isUnit_iff_isUnit_det.mp g.property))
  have hform (Q : QuadraticForm F (Fin n → F)) (x : Fin n → F) :
      Q x = dotProduct ((LinearMap.toMatrix' (quadraticPolarMap F n Q)).mulVec x) x := by
    rw [LinearMap.toMatrix'_mulVec, dot_quadraticPolarMap, QuadraticMap.associated_eq_self_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : Continuous (fun p : (Fin n → F) × SymplecticBigCell F n ↦
        dotProduct ((A p.2 * (C p.2)⁻¹).mulVec p.1) p.1) := by
      exact Continuous.dotProduct
        (((hA.matrix_mul hI).comp continuous_snd).matrix_mulVec continuous_fst) continuous_fst
    convert h using 1
    funext p
    rw [hform, (symplecticBigCell_coordinates F n p.2).2.2.1]
  · have h : Continuous (fun p : (Fin n → F) × SymplecticBigCell F n ↦
        (-(C p.2)⁻¹).mulVec p.1) := by
      exact (hI.neg.comp continuous_snd).matrix_mulVec continuous_fst
    convert h using 1
    funext p
    change (symplecticBigCellLinear F n p.2).toLinearMap p.1 = _
    rw [← LinearMap.toMatrix'_mulVec (symplecticBigCellLinear F n p.2).toLinearMap,
      (symplecticBigCell_coordinates F n p.2).1]
  · have h : Continuous (fun p : (Fin n → F) × SymplecticBigCell F n ↦
        (-(C p.2)).mulVec p.1) := by
      exact (hC.neg.comp continuous_snd).matrix_mulVec continuous_fst
    convert h using 1
    funext p
    change (symplecticBigCellLinear F n p.2).symm.toLinearMap p.1 = _
    rw [← LinearMap.toMatrix'_mulVec (symplecticBigCellLinear F n p.2).symm.toLinearMap,
      (symplecticBigCell_coordinates F n p.2).2.1]
  · have h : Continuous (fun p : (Fin n → F) × SymplecticBigCell F n ↦
        dotProduct (((C p.2)⁻¹ * D p.2).mulVec p.1) p.1) := by
      exact Continuous.dotProduct
        (((hI.matrix_mul hD).comp continuous_snd).matrix_mulVec continuous_fst) continuous_fst
    convert h using 1
    funext p
    rw [hform, (symplecticBigCell_coordinates F n p.2).2.2.2]

/-- Squares contain a neighborhood of one in the original local-field topology. -/
theorem isSquare_mem_nhds_one : {a : F | IsSquare a} ∈ 𝓝 (1 : F) := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[2]
  letI : NontriviallyNormedField F := NontriviallyNormedField.ofNormNeOne
    ⟨algebraMap ℚ_[2] F c, by
      apply norm_pos_iff.mp
      rw [norm_algebraMap']
      linarith, by rw [norm_algebraMap']; exact ne_of_gt hc⟩
  have hd : HasStrictDerivAt (fun x : F ↦ x ^ 2) 2 1 := by
    simpa using hasStrictDerivAt_pow 2 (1 : F)
  have hm := hd.map_nhds_eq (two_ne_zero : (2 : F) ≠ 0)
  simp only [one_pow] at hm
  rw [← hm]
  change ∀ᶠ x : F in 𝓝 (1 : F), IsSquare (x ^ 2)
  exact Filter.Eventually.of_forall fun x ↦ ⟨x, pow_two x⟩

/-- A continuously varying homeomorphism acts locally constantly on each test function. -/
theorem schwartzPullback_family_isLocallyConstant {X P : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace P]
    (e : P → X ≃ₜ X) (he : Continuous (fun p : X × P ↦ e p.2 p.1))
    (hi : Continuous (fun p : X × P ↦ (e p.2).symm p.1)) (f : SchwartzBruhat X) :
    IsLocallyConstant (fun p ↦ schwartzPullback (e p) f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p₀
  let A : X × P → X := fun z ↦ e z.2 ((e p₀).symm z.1)
  let B : X × P → X := fun z ↦ e p₀ ((e z.2).symm z.1)
  have hA : Continuous A := he.comp ((e p₀).symm.continuous.comp continuous_fst |>.prodMk
    continuous_snd)
  have hB : Continuous B := (e p₀).continuous.comp hi
  have hloc := f.val.isLocallyConstant
  have hfix (C : X × P → X) (hC : Continuous C) (hC₀ : ∀ x, C (x, p₀) = x) :
      ∀ᶠ p in 𝓝 p₀, ∀ x ∈ tsupport f.val, f.val (C (x, p)) = f.val x := by
    have ho : IsOpen {z : X × P | f.val (C z) = f.val z.1} :=
      ((hloc.comp_continuous hC).prodMk (hloc.comp_continuous continuous_fst))
        {z | z.1 = z.2}
    obtain ⟨U, V, _, hV, hU, hp, hUV⟩ := generalized_tube_lemma f.property
      (isCompact_singleton (x := p₀)) ho (by rintro ⟨x, hx⟩ ⟨_, rfl⟩; simp [hC₀])
    filter_upwards [hV.mem_nhds (hp (Set.mem_singleton _))] with p hp'
    exact fun x hx ↦ hUV ⟨hU hx, hp'⟩
  filter_upwards [hfix A hA (by intro x; simp [A]),
    hfix B hB (by intro x; simp [B])] with p hpA hpB
  apply Subtype.ext
  ext x
  change f.val (e p x) = f.val (e p₀ x)
  by_cases h₀ : e p₀ x ∈ tsupport f.val
  · simpa [A] using hpA (e p₀ x) h₀
  · by_cases h : e p x ∈ tsupport f.val
    · simpa [B] using (hpB (e p x) h).symm
    · rw [image_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h₀]

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
/-- Compact support makes the quadratic phase locally constant in continuous parameters. -/
theorem quadraticPhase_family_isLocallyConstant {P : Type*} [TopologicalSpace P]
    (Q : P → QuadraticForm F (Fin n → F))
    (hQ : Continuous (fun p : (Fin n → F) × P ↦ Q p.2 p.1))
    (f : SchwartzBruhat (Fin n → F)) :
    IsLocallyConstant (fun p ↦ quadraticPhase F n ψ hψ (Q p) f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p₀
  let phase : (Fin n → F) × P → ℂˣ := fun z ↦ ψ (Q z.2 z.1)
  have hphase : IsLocallyConstant phase :=
    (smoothCharacter_of_hasConductorFour F ψ hψ).comp_continuous hQ
  have ho : IsOpen {z : (Fin n → F) × P | phase z = phase (z.1, p₀)} :=
    (hphase.prodMk (hphase.comp_continuous (by fun_prop))) {z | z.1 = z.2}
  obtain ⟨U, V, _, hV, hU, hp, hUV⟩ := generalized_tube_lemma f.property
    (isCompact_singleton (x := p₀)) ho (by rintro ⟨x, hx⟩ ⟨_, rfl⟩; rfl)
  filter_upwards [hV.mem_nhds (hp (Set.mem_singleton _))] with p hp'
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ tsupport f.val
  · have he := hUV (show (x, p) ∈ U ×ˢ V from ⟨hU hx, hp'⟩)
    exact congrArg (fun c : ℂˣ ↦ (c : ℂ) * f.val x) he
  · simp [quadraticPhase_apply, image_eq_zero_of_notMem_tsupport hx]

/-- Normalized linear changes are locally constant on every test vector. -/
theorem linearChange_family_isLocallyConstant {P : Type*} [TopologicalSpace P]
    (e : P → (Fin n → F) ≃ₗ[F] (Fin n → F))
    (he : Continuous (fun p : (Fin n → F) × P ↦ e p.2 p.1))
    (hi : Continuous (fun p : (Fin n → F) × P ↦ (e p.2).symm p.1))
    (f : SchwartzBruhat (Fin n → F)) :
    IsLocallyConstant (fun p ↦ linearChange F n (e p) f) := by
  let E (p : P) := linearHomeomorph F n (e p)
  have hpull (v : SchwartzBruhat (Fin n → F)) :=
    schwartzPullback_family_isLocallyConstant E he hi v
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p₀
  let v := (latticeDelta F n 0).val
  filter_upwards [(hpull f).eventually_eq p₀, (hpull v).eventually_eq p₀] with p hp hv
  have hnorm (q : P) :
      linearChangeScale F n (e q) *
        ‖schwartzToL2 (latticeFourierHaar F n) (schwartzPullback (E q) v)‖ =
      ‖schwartzToL2 (latticeFourierHaar F n) v‖ := by
    have h := linearChange_L2_norm F n (e q) v
    change ‖schwartzToL2 (latticeFourierHaar F n)
      ((linearChangeScale F n (e q) : ℂ) • schwartzPullback (E q) v)‖ = _ at h
    simpa only [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (linearChangeScale_pos F n (e q)).le] using h
  have hv₀ : ‖schwartzToL2 (latticeFourierHaar F n) v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (schwartzToL2_delta_ne_zero F n)
  have hb : ‖schwartzToL2 (latticeFourierHaar F n) (schwartzPullback (E p₀) v)‖ ≠ 0 := by
    intro h
    apply hv₀
    simpa [h] using (hnorm p₀).symm
  have hs : linearChangeScale F n (e p) = linearChangeScale F n (e p₀) := by
    apply mul_right_cancel₀ hb
    simpa only [hv] using (hnorm p).trans (hnorm p₀).symm
  change (linearChangeScale F n (e p) : ℂ) • schwartzPullback (E p) f =
    (linearChangeScale F n (e p₀) : ℂ) • schwartzPullback (E p₀) f
  rw [hs, hp]

/-- The squared Weil character is locally constant on the original unit group. -/
theorem rankOneWeilSquareHom_isLocallyConstant
    [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] :
    IsLocallyConstant (rankOneWeilSquareHom F ψ hψ) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  have ht : Tendsto (fun b : Fˣ ↦ (b : F) / (a : F)) (𝓝 a) (𝓝 (1 : F)) := by
    have h := (Units.continuous_val.div_const (a : F)).continuousAt (x := a)
    simpa only [ContinuousAt, div_self (Units.ne_zero a)] using h
  filter_upwards [ht (isSquare_mem_nhds_one F)] with b hb
  obtain ⟨s, hs⟩ := hb
  have hs₀ : s ≠ 0 := by
    intro h
    simp only [h, mul_zero] at hs
    exact (div_ne_zero (Units.ne_zero b) (Units.ne_zero a)) hs
  let u : Fˣ := Units.mk0 s hs₀
  have hu : b / a = u ^ 2 := by
    apply Units.ext
    simpa [u, pow_two] using hs
  have hh : rankOneWeilSquareHom F ψ hψ (b / a) = 1 := by
    rw [hu, map_pow]
    apply Subtype.ext
    exact rankOneWeilSquare_sq F ψ hψ u
  exact div_eq_one.mp (by simpa only [map_div] using hh)

/-- The actual derived subgroup is exactly the kernel of the already constructed square character. -/
theorem localIntertwiner_mem_derived_iff_squareCharacter_eq_one (hn : 0 < n)
    (a : LocalIntertwiner F n ψ hψ) :
    a ∈ localIntertwinerDerived F n ψ hψ ↔ localIntertwinerSquareCharacter F n ψ hψ a = 1 := by
  constructor
  · exact fun h ↦ Abelianization.commutator_subset_ker
      (localIntertwinerSquareCharacter F n ψ hψ) h
  · intro h
    obtain ⟨b, hb⟩ := derivedIntertwinerProjection_surjective F n ψ hψ
      (localIntertwinerProjection F n ψ hψ a)
    obtain ⟨c, hc, _⟩ := localIntertwiner_exists_unique_scalar F n ψ hψ a b.val hb.symm
    have hbχ : localIntertwinerSquareCharacter F n ψ hψ b.val = 1 :=
      Abelianization.commutator_subset_ker (localIntertwinerSquareCharacter F n ψ hψ) b.property
    rw [hc, map_mul, localIntertwinerSquareCharacter_scalar, hbχ, mul_one] at h
    have hs : c = 1 ∨ c = -1 := by
      have hh : (c : ℂ) ^ 2 = 1 := congrArg (fun z : unitary ℂ ↦ (z : ℂ)) h
      exact (sq_eq_one_iff.mp hh).imp Subtype.ext Subtype.ext
    rw [hc]
    exact (localIntertwinerDerived F n ψ hψ).mul_mem
      ((localIntertwinerScalar_mem_derived_iff F n ψ hψ hn c).mpr hs) b.property

/-- The unique global square character retains the proved Bruhat chart formula. -/
theorem localIntertwinerSquareCharacter_bruhat
    [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
    (c : unitary ℂ) (Q R : QuadraticForm F (Fin n → F))
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    localIntertwinerSquareCharacter F n ψ hψ
        (localIntertwinerScalar F n ψ hψ c * localIntertwinerBruhatWord F n ψ hψ Q e R) =
      c ^ 2 * rankOneWeilSquareHom F ψ hψ (LinearEquiv.det e) *
        (localWeilScalar F n ψ hψ (standardQuadraticDatum F n) ^ 2)⁻¹ := by
  obtain ⟨χ, hχ⟩ := exists_hom_of_thick_chart (localIntertwinerBigCell F n ψ hψ)
    (localIntertwinerBigCell_thick F n ψ hψ) (localIntertwinerBigCellSquare F n ψ hψ)
    (fun a ha b hb hab ↦ localIntertwinerBigCellSquare_mul F n ψ hψ a b ha hb hab)
  have hscalar (d : unitary ℂ) : χ (localIntertwinerScalar F n ψ hψ d) = d ^ 2 := by
    let e₀ : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.refl F _
    let x := localIntertwinerBruhatWord F n ψ hψ 0 e₀ 0
    have hx : x ∈ localIntertwinerBigCell F n ψ hψ :=
      localIntertwinerBruhatWord_mem_bigCell F n ψ hψ 0 0 e₀
    have hdx : localIntertwinerScalar F n ψ hψ d * x ∈
        localIntertwinerBigCell F n ψ hψ := by
      change IsUnit (localIntertwinerProjection F n ψ hψ _).val.toBlocks₂₁
      simpa only [map_mul, localIntertwinerScalar_projection, one_mul,
        localIntertwinerBigCell, Set.mem_setOf_eq] using hx
    have hv := localIntertwinerBigCellSquare_bruhat F n ψ hψ (1 : unitary ℂ) 0 0 e₀
    simp only [map_one, one_mul, one_pow] at hv
    have hd := hχ (localIntertwinerScalar F n ψ hψ d * x) hdx
    rw [map_mul, hχ x hx, hv, localIntertwinerBigCellSquare_bruhat] at hd
    simpa only [e₀, LinearEquiv.det_refl, map_one, mul_one, one_mul, mul_assoc,
      mul_left_inj] using hd
  rw [← localIntertwinerSquareCharacter_unique F n ψ hψ χ hscalar]
  have hx : localIntertwinerScalar F n ψ hψ c *
      localIntertwinerBruhatWord F n ψ hψ Q e R ∈ localIntertwinerBigCell F n ψ hψ := by
    change IsUnit (localIntertwinerProjection F n ψ hψ _).val.toBlocks₂₁
    simpa only [map_mul, localIntertwinerScalar_projection, one_mul,
      localIntertwinerBigCell, Set.mem_setOf_eq] using
      localIntertwinerBruhatWord_mem_bigCell F n ψ hψ Q R e
  rw [hχ _ hx, localIntertwinerBigCellSquare_bruhat]

/-- The existing actual action agrees with the normalized linear change on test functions. -/
theorem localIntertwinerSchwartz_linearChange
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (f : SchwartzBruhat (Fin n → F)) :
    localIntertwinerSchwartz F n ψ hψ (localIntertwinerLinearChange F n ψ hψ e) f =
      linearChange F n e f := by
  apply schwartzToL2_injective (latticeFourierHaar F n)
  change schwartzToL2 (latticeFourierHaar F n)
    (localIntertwinerSchwartzMap F n ψ hψ _ f) = _
  rw [localIntertwinerSchwartzMap_toL2]
  exact linearChangeL2_apply_test F n e f

/-- The chosen Bruhat word is locally constant on each test vector. -/
theorem localIntertwinerBruhatWord_isLocallyConstant (f : SchwartzBruhat (Fin n → F)) :
    IsLocallyConstant (fun g : SymplecticBigCell F n ↦
      localIntertwinerSchwartz F n ψ hψ
        (localIntertwinerBruhatWord F n ψ hψ (symplecticBigCellLeft F n g)
          (symplecticBigCellLinear F n g) (symplecticBigCellRight F n g)) f) := by
  obtain ⟨hQ, he, hi, hR⟩ := symplecticBigCell_coordinates_continuous F n
  have hq (v : SchwartzBruhat (Fin n → F)) := quadraticPhase_family_isLocallyConstant
    F n ψ hψ (symplecticBigCellLeft F n) hQ v
  have hr (v : SchwartzBruhat (Fin n → F)) := quadraticPhase_family_isLocallyConstant
    F n ψ hψ (symplecticBigCellRight F n) hR v
  have hl (v : SchwartzBruhat (Fin n → F)) := linearChange_family_isLocallyConstant
    F n (symplecticBigCellLinear F n) he hi v
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g₀
  let v := localFourierEquiv F n ψ hψ
    (quadraticPhase F n ψ hψ (symplecticBigCellRight F n g₀) f)
  filter_upwards [(hr f).eventually_eq g₀, (hl v).eventually_eq g₀,
    (hq (linearChange F n (symplecticBigCellLinear F n g₀) v)).eventually_eq g₀]
      with g hgr hge hgq
  simp only [localIntertwinerBruhatWord, map_mul, Module.End.mul_apply,
    localIntertwinerSchwartz_upper, localIntertwinerSchwartz_fourier,
    localIntertwinerSchwartz_linearChange]
  rw [hgr]
  change quadraticPhase F n ψ hψ (symplecticBigCellLeft F n g)
    (linearChange F n (symplecticBigCellLinear F n g) v) = _
  rw [hge]
  exact hgq

/-- The square character of the Bruhat word is locally constant in the matrix chart. -/
theorem localIntertwinerBruhatWord_squareCharacter_isLocallyConstant :
    IsLocallyConstant (fun g : SymplecticBigCell F n ↦
      localIntertwinerSquareCharacter F n ψ hψ
        (localIntertwinerBruhatWord F n ψ hψ (symplecticBigCellLeft F n g)
          (symplecticBigCellLinear F n g) (symplecticBigCellRight F n g))) := by
  letI : MeasurableSpace (Fin 1 → F) := borel _
  letI : BorelSpace (Fin 1 → F) := ⟨rfl⟩
  let e := symplecticBigCellLinear F n
  have he := (symplecticBigCell_coordinates_continuous F n).2.1
  have hM : Continuous (fun g ↦ LinearMap.toMatrix' (e g).toLinearMap) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun g ↦ e g (Pi.single j 1) i)
    exact (continuous_apply i).comp (he.comp (continuous_const.prodMk continuous_id))
  have hd : Continuous (fun g ↦ (LinearEquiv.det (e g) : F)) := by
    simpa only [LinearEquiv.coe_det, LinearMap.det_toMatrix'] using hM.matrix_det
  have hdu : Continuous (fun g ↦ LinearEquiv.det (e g)) := by
    apply Units.continuous_iff.mpr
    refine ⟨hd, ?_⟩
    convert hd.inv₀ (fun g ↦ Units.ne_zero _) using 1
    exact funext fun g ↦ Units.val_inv_eq_inv_val _
  have h := (rankOneWeilSquareHom_isLocallyConstant F ψ hψ).comp_continuous hdu
  have hv := h.mul (IsLocallyConstant.const
    ((localWeilScalar F n ψ hψ (standardQuadraticDatum F n) ^ 2)⁻¹))
  convert hv using 1
  funext g
  have hh := localIntertwinerSquareCharacter_bruhat F n ψ hψ (1 : unitary ℂ)
    (symplecticBigCellLeft F n g) (symplecticBigCellRight F n g) (e g)
  change localIntertwinerSquareCharacter F n ψ hψ
      (localIntertwinerBruhatWord F n ψ hψ (symplecticBigCellLeft F n g)
        (e g) (symplecticBigCellRight F n g)) =
    rankOneWeilSquareHom F ψ hψ (LinearEquiv.det (e g)) *
      (localWeilScalar F n ψ hψ (standardQuadraticDatum F n) ^ 2)⁻¹
  simpa only [map_one, one_mul, one_pow] using hh

/-- The topology on the original actual derived subgroup, with its original projection and action. -/
@[reducible] def derivedIntertwinerTopology : TopologicalSpace (localIntertwinerDerived F n ψ hψ) :=
  representationTopology (derivedIntertwinerProjection F n ψ hψ)
    (derivedIntertwinerSchwartz F n ψ hψ)

/-- The specified topology makes the original derived subgroup a Hausdorff topological group. -/
theorem derivedIntertwinerTopology_group :
    letI := derivedIntertwinerTopology F n ψ hψ
    IsTopologicalGroup (localIntertwinerDerived F n ψ hψ) ∧
      T2Space (localIntertwinerDerived F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  letI := symplectic_isTopologicalGroup F n
  refine ⟨representationTopology_isTopologicalGroup _ _, representationTopology_t2Space _ _ ?_⟩
  intro a b h
  apply Subtype.ext
  exact localIntertwinerSchwartz_injective F n ψ hψ h

/-- Every actual lift over the big cell lies on a continuous local section of the projection. -/
theorem derivedIntertwiner_local_section (hn : 0 < n)
    (a : localIntertwinerDerived F n ψ hψ)
    (ha : IsUnit (derivedIntertwinerProjection F n ψ hψ a).val.toBlocks₂₁) :
    letI := derivedIntertwinerTopology F n ψ hψ
    ∃ (U : Set (K F n)) (_ : IsOpen U)
      (haU : derivedIntertwinerProjection F n ψ hψ a ∈ U)
      (s : U → localIntertwinerDerived F n ψ hψ),
      Continuous s ∧ (∀ g, derivedIntertwinerProjection F n ψ hψ (s g) = g.val) ∧
        s ⟨derivedIntertwinerProjection F n ψ hψ a, haU⟩ = a := by
  letI := derivedIntertwinerTopology F n ψ hψ
  let p := derivedIntertwinerProjection F n ψ hψ
  let χ := localIntertwinerSquareCharacter F n ψ hψ
  let w (g : SymplecticBigCell F n) := localIntertwinerBruhatWord F n ψ hψ
    (symplecticBigCellLeft F n g) (symplecticBigCellLinear F n g) (symplecticBigCellRight F n g)
  have hpw (g : SymplecticBigCell F n) : localIntertwinerProjection F n ψ hψ (w g) = g.val := by
    exact (symplecticBigCell_decomposition F n g).symm
  let g₀ : SymplecticBigCell F n := ⟨p a, ha⟩
  have hpa : localIntertwinerProjection F n ψ hψ a.val =
      localIntertwinerProjection F n ψ hψ (w g₀) := by
    rw [hpw]
    rfl
  obtain ⟨c, hc, _⟩ := localIntertwiner_exists_unique_scalar F n ψ hψ a.val (w g₀)
    hpa
  let z := localIntertwinerScalar F n ψ hψ c
  let V : Set (SymplecticBigCell F n) := {g | χ (z * w g) = 1}
  have hV : IsOpen V := by
    have h := ((IsLocallyConstant.const (χ z)).mul
      (localIntertwinerBruhatWord_squareCharacter_isLocallyConstant F n ψ hψ)).isOpen_fiber 1
    simpa only [V, map_mul, Pi.mul_apply, Function.const_apply] using h
  have hg₀ : g₀ ∈ V := by
    change χ (z * w g₀) = 1
    rw [← hc]
    exact Abelianization.commutator_subset_ker χ a.property
  let a₀ : V := ⟨g₀, hg₀⟩
  let lift (g : V) : localIntertwinerDerived F n ψ hψ :=
    ⟨z * w g.val,
      (localIntertwiner_mem_derived_iff_squareCharacter_eq_one F n ψ hψ hn _).mpr g.property⟩
  have hplift (g : V) : p (lift g) = g.val.val := by
    change localIntertwinerProjection F n ψ hψ (z * w g.val) = g.val.val
    rw [map_mul, localIntertwinerScalar_projection, one_mul, hpw]
  have hlift : Continuous lift := by
    apply (continuous_representationTopology_iff p (derivedIntertwinerSchwartz F n ψ hψ) lift).mpr
    constructor
    · simpa only [hplift, Function.comp_def] using
        continuous_subtype_val.comp continuous_subtype_val
    · intro f
      change IsLocallyConstant (fun g : V ↦ localIntertwinerSchwartz F n ψ hψ (z * w g.val) f)
      have h := ((localIntertwinerBruhatWord_isLocallyConstant F n ψ hψ f).comp_continuous
        (show Continuous (Subtype.val : V → SymplecticBigCell F n) from
          continuous_subtype_val)).comp (localIntertwinerSchwartz F n ψ hψ z)
      simpa only [map_mul, Module.End.mul_apply, Function.comp_def] using h
  let j : V → K F n := fun g ↦ g.val.val
  have hj : IsOpenEmbedding j :=
    (symplecticBigCell_isOpenEmbedding F n).comp hV.isOpenEmbedding_subtypeVal
  let U := Set.range j
  let e : V ≃ₜ U := hj.toIsEmbedding.toHomeomorph
  have haU : p a ∈ U := ⟨a₀, rfl⟩
  let s : U → localIntertwinerDerived F n ψ hψ := lift ∘ e.symm
  refine ⟨U, hj.isOpen_range, haU, s, hlift.comp e.symm.continuous, ?_, ?_⟩
  · intro g
    have h := congrArg Subtype.val (e.apply_symm_apply g)
    change j (e.symm g) = g.val at h
    exact (hplift (e.symm g)).trans h
  · have he : e.symm ⟨p a, haU⟩ = a₀ := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      rfl
    change lift (e.symm ⟨p a, haU⟩) = a
    rw [he]
    exact Subtype.ext hc.symm

/-- The actual metaplectic projection is open for the topology of smooth test-vector orbits. -/
theorem derivedIntertwinerProjection_isOpenMap (hn : 0 < n) :
    letI := derivedIntertwinerTopology F n ψ hψ
    IsOpenMap (derivedIntertwinerProjection F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  letI := (derivedIntertwinerTopology_group F n ψ hψ).1
  letI := symplectic_isTopologicalGroup F n
  let p := derivedIntertwinerProjection F n ψ hψ
  let b := derivedIntertwinerWeyl F n ψ hψ
  have hb : IsUnit (p b).val.toBlocks₂₁ := by
    change IsUnit
      ((derivedIntertwinerProjection F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ)).val.toBlocks₂₁)
    rw [derivedIntertwinerWeyl_projection, symplecticWeyl_matrix]
    exact isUnit_one.neg
  obtain ⟨V, hV, hbV, s, hs, hps, hsb⟩ := derivedIntertwiner_local_section F n ψ hψ hn b hb
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  have ht : Tendsto (fun g : V ↦ b⁻¹ * s g) (𝓝 ⟨p b, hbV⟩) (𝓝 1) := by
    have h := ((continuous_const (y := b⁻¹)).mul hs).continuousAt (x := ⟨p b, hbV⟩)
    change Tendsto (fun g : V ↦ b⁻¹ * s g) (𝓝 ⟨p b, hbV⟩)
      (𝓝 (b⁻¹ * s ⟨p b, hbV⟩)) at h
    have hsb' : s ⟨p b, hbV⟩ = b := hsb
    rw [hsb', inv_mul_cancel] at h
    exact h
  have hj : IsOpenEmbedding (fun g : V ↦ (p b)⁻¹ * g.val) :=
    (Homeomorph.mulLeft (p b)⁻¹).isOpenEmbedding.comp hV.isOpenEmbedding_subtypeVal
  have hm : Filter.map (fun g : V ↦ (p b)⁻¹ * g.val) (𝓝 ⟨p b, hbV⟩) = 𝓝 1 := by
    simpa only [inv_mul_cancel] using hj.map_nhds_eq ⟨p b, hbV⟩
  have hle : Filter.map p (Filter.map (fun g : V ↦ b⁻¹ * s g) (𝓝 ⟨p b, hbV⟩)) ≤
      Filter.map p (𝓝 1) := Filter.map_mono ht
  rw [Filter.map_map] at hle
  have heq : p ∘ (fun g : V ↦ b⁻¹ * s g) = fun g ↦ (p b)⁻¹ * g.val := by
    funext g
    simp only [Function.comp_def, map_mul, map_inv]
    exact congrArg ((p b)⁻¹ * ·) (hps g)
  rw [heq, hm] at hle
  exact hle

/-- The actual metaplectic projection is a covering map of the full symplectic group. -/
theorem derivedIntertwinerProjection_isCoveringMap (hn : 0 < n) :
    letI := derivedIntertwinerTopology F n ψ hψ
    IsCoveringMap (derivedIntertwinerProjection F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  letI := (derivedIntertwinerTopology_group F n ψ hψ).1
  letI := (derivedIntertwinerTopology_group F n ψ hψ).2
  letI : T1Space (localIntertwinerDerived F n ψ hψ) := T2Space.t1Space
  have hc : Continuous (derivedIntertwinerProjection F n ψ hψ) :=
    ((continuous_representationTopology_iff
      (derivedIntertwinerProjection F n ψ hψ) (derivedIntertwinerSchwartz F n ψ hψ) id).mp
        continuous_id).1
  have hq := (derivedIntertwinerProjection_isOpenMap F n ψ hψ hn).isQuotientMap hc
    (derivedIntertwinerProjection_surjective F n ψ hψ)
  apply (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom ?_).isCoveringMap
  rw [derivedIntertwinerProjection_ker_eq_pair F n ψ hψ hn]
  exact (Set.toFinite _).isDiscrete

/-- Every fiber of the actual covering has exactly two elements. -/
theorem derivedIntertwinerProjection_fiber_card (hn : 0 < n) (g : K F n) :
    Nat.card {a : localIntertwinerDerived F n ψ hψ |
      derivedIntertwinerProjection F n ψ hψ a = g} = 2 := by
  obtain ⟨a, ha⟩ := derivedIntertwinerProjection_surjective F n ψ hψ g
  let p := derivedIntertwinerProjection F n ψ hψ
  have hc := Nat.card_congr (p.fiberEquivKer a)
  change p a = g at ha
  rw [ha] at hc
  change Nat.card (p ⁻¹' {g}) = 2
  rw [hc]
  change Nat.card ↥(p.ker : Set (localIntertwinerDerived F n ψ hψ)) = 2
  rw [derivedIntertwinerProjection_ker_eq_pair F n ψ hψ hn]
  simp [(derivedIntertwinerEpsilon_ne_one F n ψ hψ hn).symm]

/-- The original Weil action on the complete test-function space is smooth. -/
theorem derivedIntertwinerSchwartz_smooth :
    letI := derivedIntertwinerTopology F n ψ hψ
    SmoothRepresentation (derivedIntertwinerSchwartz F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  intro f
  exact ((continuous_representationTopology_iff
    (derivedIntertwinerProjection F n ψ hψ) (derivedIntertwinerSchwartz F n ψ hψ) id).mp
      continuous_id).2 f |>.isOpen_fiber f

/-- The nontrivial covering-kernel element acts by minus the identity on test functions. -/
theorem derivedIntertwinerSchwartz_genuine (hn : 0 < n) :
    Genuine (derivedIntertwinerSchwartz F n ψ hψ)
      (derivedIntertwinerEpsilon F n ψ hψ hn) := by
  intro f
  change localIntertwinerSchwartz F n ψ hψ (localIntertwinerScalar F n ψ hψ (-1)) f = -f
  rw [localIntertwinerSchwartz_scalar]
  exact neg_one_smul ℂ f

end
end Char2Theta.Dyadic

/-!
## 第一章的统一接口、紧开子群与 K-type

`Mp`、`metaplecticProjection`、`omegaPsi` 和 `tauL` 直接沿用原实际导出群、
投影及两种既有作用。拓扑仍在定理中显式使用 `derivedIntertwinerTopology`。
积分辛群通过原整数环嵌入局部辛群；其原像及同余原像没有选取截面。
`IsKType` 只表达紧群限制中不可约子表示的出现，不附加 Bernstein-type 条件，
也不将第一章对 `τ_L` 的命名误作其不可约性的断言。
-/

namespace Char2Theta.Dyadic
noncomputable section
open Topology

section CompactKernel
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G]

/-- An open continuous surjective homomorphism with compact kernel is proper. -/
theorem proper_of_compact_kernel (p : G →* H) (hp : Topology.IsQuotientMap p)
    (hk : IsCompact (p.ker : Set G)) : IsProperMap p := by
  have hsaturate (s : Set G) : p ⁻¹' (p '' s) = Set.image2 (· * ·) s (p.ker : Set G) := by
    ext x
    constructor
    · rintro ⟨a, ha, he⟩
      refine ⟨a, ha, a⁻¹ * x, ?_, by simp⟩
      change p (a⁻¹ * x) = 1
      simp [map_mul, map_inv, he]
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, ha, ?_⟩
      have hb' : p b = 1 := hb
      simp [map_mul, hb']
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨hp.continuous, ?_, ?_⟩
  · intro s hs
    rw [← hp.isClosed_preimage, hsaturate]
    exact hs.mul_right_of_isCompact hk
  · intro y
    obtain ⟨a, rfl⟩ := hp.surjective y
    have he : p ⁻¹' {p a} = (fun k ↦ a * k) '' (p.ker : Set G) := by
      ext x
      constructor
      · intro hx
        refine ⟨a⁻¹ * x, ?_, by simp⟩
        change p (a⁻¹ * x) = 1
        have hx' : p x = p a := hx
        simp [map_mul, map_inv, hx']
      · rintro ⟨k, hk, rfl⟩
        have hk' : p k = 1 := hk
        simp [map_mul, hk']
    rw [he]
    exact hk.image (continuous_const.mul continuous_id)
end CompactKernel

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

/-- Inclusion of the polarized integral lattice `L = L_X ⊕ L_Y` into `W`. -/
def integralPolarizedEmbedding : W (Integers F) n →ₗ[Integers F] W F n where
  toFun v := (integralVector F n v.1, integralVector F n v.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℚ_[2] F] in
/-- The inclusion of the integral lattice is injective. -/
theorem integralPolarizedEmbedding_injective :
    Function.Injective (integralPolarizedEmbedding F n) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  apply Prod.ext
  · funext i
    exact Subtype.ext (congrArg (fun z : W F n ↦ z.1 i) h)
  · funext i
    exact Subtype.ext (congrArg (fun z : W F n ↦ z.2 i) h)

omit [FiniteDimensional ℚ_[2] F] in
/-- The two integral summands have exactly the expected image in the local polarization. -/
theorem integralPolarizedEmbedding_range :
    Set.range (integralPolarizedEmbedding F n) =
      (integralLattice F n) ×ˢ (integralLattice F n) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun i ↦ (w.1 i).property, fun i ↦ (w.2 i).property⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(fun i ↦ ⟨v.1 i, hx i⟩, fun i ↦ ⟨v.2 i, hy i⟩), rfl⟩

omit [FiniteDimensional ℚ_[2] F] in
/-- Inclusion preserves the sign and value of the original symplectic form. -/
theorem integralPolarizedEmbedding_pairing (v w : W (Integers F) n) :
    pairing (integralPolarizedEmbedding F n v) (integralPolarizedEmbedding F n w) =
      ((pairing v w : Integers F) : F) := by
  simp [pairing, integralPolarizedEmbedding, integralVector, dotProduct]

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
/-- The local symplectic space has dimension twice its symplectic rank. -/
theorem symplecticSpace_finrank : Module.finrank F (W F n) = 2 * n := by
  simp [W, Module.finrank_prod, two_mul]

/-- The integral symplectic group as an actual subgroup of the local symplectic group. -/
abbrev integralSymplecticSubgroup : Subgroup (K F n) :=
  (symplecticMap n (Integers F).val.toRingHom).range

omit [FiniteDimensional ℚ_[2] F] in
/-- Integral symplectic matrices are precisely local symplectic matrices with integral entries. -/
theorem mem_integralSymplecticSubgroup_iff (g : K F n) :
    g ∈ integralSymplecticSubgroup F n ↔ ∀ i j, g.val i j ∈ Integers F := by
  classical
  constructor
  · rintro ⟨k, rfl⟩ i j
    exact (k.val i j).property
  · intro h
    let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F) :=
      fun i j ↦ ⟨g.val i j, h i j⟩
    have hM : M.map (Integers F).val.toRingHom = g.val := rfl
    have hm : M ∈ Matrix.symplecticGroup (Fin n) (Integers F) := by
      rw [SymplecticGroup.mem_iff]
      apply Matrix.map_injective (f := (Integers F).val.toRingHom) Subtype.val_injective
      simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J, hM] using (SymplecticGroup.mem_iff.mp g.property)
    exact ⟨⟨M, hm⟩, Subtype.ext hM⟩

omit [FiniteDimensional ℚ_[2] F] in
/-- The entrywise inclusion of integral symplectic matrices is continuous and injective. -/
theorem integralSymplecticMap_continuous_injective :
    Continuous (symplecticMap n (Integers F).val.toRingHom) ∧
      Function.Injective (symplecticMap n (Integers F).val.toRingHom) := by
  constructor
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_subtype_val.comp ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_subtype_val))
  · intro g h he
    apply Subtype.ext
    funext i j
    exact Subtype.ext (congrArg (fun k : K F n ↦ k.val i j) he)

/-- The integral symplectic subgroup is compact and open in the standard matrix topology. -/
theorem integralSymplecticSubgroup_compact_open :
    IsCompact (integralSymplecticSubgroup F n : Set (K F n)) ∧
      IsOpen (integralSymplecticSubgroup F n : Set (K F n)) := by
  classical
  constructor
  · have hc : IsClosed (Matrix.symplecticGroup (Fin n) (Integers F) :
        Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F))) := by
      change IsClosed {M | M * Matrix.J (Fin n) (Integers F) * M.transpose =
        Matrix.J (Fin n) (Integers F)}
      exact isClosed_eq (by fun_prop) continuous_const
    letI : CompactSpace (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Integers F)) :=
      inferInstanceAs (CompactSpace ((Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Integers F))
    letI : CompactSpace (K (Integers F) n) := isCompact_iff_compactSpace.mp hc.isCompact
    exact isCompact_range (integralSymplecticMap_continuous_injective F n).1
  · have he : (integralSymplecticSubgroup F n : Set (K F n)) =
        ⋂ i, ⋂ j, {g : K F n | g.val i j ∈ Integers F} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      change (g ∈ integralSymplecticSubgroup F n) ↔ _
      exact mem_integralSymplecticSubgroup_iff F n g
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (integers_isOpen F).preimage ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_subtype_val))

variable (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- `Mp(W)` is the original concrete derived group, with no replacement extension. -/
abbrev Mp := localIntertwinerDerived F n ψ hψ

/-- The notes' projection `p`, with the full local symplectic group as codomain. -/
abbrev metaplecticProjection : Mp F n ψ hψ →* K F n :=
  derivedIntertwinerProjection F n ψ hψ

/-- The nontrivial kernel element `ε` for the notes' positive symplectic rank. -/
abbrev metaplecticEpsilon (hn : 0 < n) : Mp F n ψ hψ :=
  derivedIntertwinerEpsilon F n ψ hψ hn

/-- The complete smooth Weil representation `ωψ` on Schwartz–Bruhat functions. -/
abbrev omegaPsi : Representation ℂ (Mp F n ψ hψ) (SchwartzBruhat (Fin n → F)) :=
  derivedIntertwinerSchwartz F n ψ hψ

/-- `K̃ = p⁻¹(Sp(L))`, using the actual integral embedding. -/
abbrev metaplecticK : Subgroup (Mp F n ψ hψ) :=
  integralDerivedIntertwinerGroup F n ψ hψ

/-- `K̃(r)` uses the ideal generated by the rational integer `r`. -/
def metaplecticKlevel (r : ℕ) : Subgroup (Mp F n ψ hψ) :=
  ((Klevel (O := Integers F) n r).map
    (symplecticMap n (Integers F).val.toRingHom)).comap (metaplecticProjection F n ψ hψ)

/-- The uniformizer level is defined separately from the rational-integer levels. -/
def metaplecticKuniformizer (π : Integers F) : Subgroup (Mp F n ψ hψ) :=
  ((Kuniformizer n π).map (symplecticMap n (Integers F).val.toRingHom)).comap
    (metaplecticProjection F n ψ hψ)

/-- Membership in `K̃(r)` is the original integral congruence condition above the projection. -/
theorem mem_metaplecticKlevel_iff (r : ℕ) (g : Mp F n ψ hψ) :
    g ∈ metaplecticKlevel F n ψ hψ r ↔ ∃ k : K (Integers F) n,
      k ∈ Klevel n r ∧ symplecticMap n (Integers F).val.toRingHom k =
        metaplecticProjection F n ψ hψ g := by
  rfl

/-- Every lifted congruence subgroup lies in the lifted integral symplectic group. -/
theorem metaplecticKlevel_le (r : ℕ) :
    metaplecticKlevel F n ψ hψ r ≤ metaplecticK F n ψ hψ := by
  intro g hg
  obtain ⟨k, _, hk⟩ := (mem_metaplecticKlevel_iff F n ψ hψ r g).mp hg
  exact ⟨k, hk⟩

/-- The uniformizer subgroup is the inverse image of the residue-field reduction kernel. -/
theorem metaplecticKuniformizer_eq_residue (π : Uniformizer (Integers F)) :
    metaplecticKuniformizer F n ψ hψ π.val =
      (((symplecticMap n (IsLocalRing.residue (Integers F))).ker).map
        (symplecticMap n (Integers F).val.toRingHom)).comap
          (metaplecticProjection F n ψ hψ) := by
  unfold metaplecticKuniformizer Kuniformizer congruence
  rw [← π.property.maximalIdeal_eq]
  rfl

/-- The actual metaplectic projection is proper: compact subsets have compact inverse images. -/
theorem metaplecticProjection_isProperMap (hn : 0 < n) :
    letI := derivedIntertwinerTopology F n ψ hψ
    IsProperMap (metaplecticProjection F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  letI := (derivedIntertwinerTopology_group F n ψ hψ).1
  have hc := (derivedIntertwinerProjection_isCoveringMap F n ψ hψ hn).continuous
  apply proper_of_compact_kernel _
    ((derivedIntertwinerProjection_isOpenMap F n ψ hψ hn).isQuotientMap hc
      (derivedIntertwinerProjection_surjective F n ψ hψ))
  change IsCompact ((derivedIntertwinerProjection F n ψ hψ).ker :
    Set (localIntertwinerDerived F n ψ hψ))
  rw [derivedIntertwinerProjection_ker_eq_pair F n ψ hψ hn]
  exact (Set.toFinite _).isCompact

/-- `K̃` is a compact open subgroup of the actual topological metaplectic group. -/
theorem metaplecticK_compact_open (hn : 0 < n) :
    letI := derivedIntertwinerTopology F n ψ hψ
    IsCompact (metaplecticK F n ψ hψ : Set (Mp F n ψ hψ)) ∧
      IsOpen (metaplecticK F n ψ hψ : Set (Mp F n ψ hψ)) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  have hp := metaplecticProjection_isProperMap F n ψ hψ hn
  exact ⟨hp.isCompact_preimage (integralSymplecticSubgroup_compact_open F n).1,
    (integralSymplecticSubgroup_compact_open F n).2.preimage hp.continuous⟩

/-- The chosen topology makes `Mp(W)` locally profinite. -/
theorem metaplectic_locallyProfinite (hn : 0 < n) :
    letI := derivedIntertwinerTopology F n ψ hψ
    LocallyCompactSpace (Mp F n ψ hψ) ∧ TotallyDisconnectedSpace (Mp F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  letI := (derivedIntertwinerTopology_group F n ψ hψ).1
  constructor
  · obtain ⟨hc, ho⟩ := metaplecticK_compact_open F n ψ hψ hn
    exact hc.locallyCompactSpace_of_mem_nhds_of_group (ho.mem_nhds
      (show (1 : Mp F n ψ hψ) ∈ metaplecticK F n ψ hψ from
        (metaplecticK F n ψ hψ).one_mem))
  · let S := SchwartzBruhat (Fin n → F)
    letI : TopologicalSpace S := ⊥
    letI : DiscreteTopology S := ⟨rfl⟩
    let f : Mp F n ψ hψ → S → S := fun g v ↦ omegaPsi F n ψ hψ g v
    have hc : Continuous f := continuous_pi fun v ↦
      ((continuous_representationTopology_iff (metaplecticProjection F n ψ hψ)
        (omegaPsi F n ψ hψ) id).mp continuous_id).2 v |>.continuous
    have hi : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      apply localIntertwinerSchwartz_injective F n ψ hψ
      exact LinearMap.ext fun v ↦ congrFun h v
    apply (totallyDisconnectedSpace_iff _).mpr
    exact isTotallyDisconnected_of_image hc.continuousOn hi
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The lattice representation `τ_L` is the existing restriction of the actual Weil action. -/
abbrev tauL : Representation ℂ (metaplecticK F n ψ hψ) (LocalLatticeSpace F n) :=
  integralDerivedIntertwinerLatticeRepresentation F n ψ hψ

/-- Its inclusion into the full restriction is an intertwining linear map. -/
def tauLInclusion : Representation.IntertwiningMap (tauL F n ψ hψ)
    ((omegaPsi F n ψ hψ).comp (metaplecticK F n ψ hψ).subtype) where
  toLinearMap := (LocalLatticeSpace F n).subtype
  isIntertwining' _ := rfl

/-- The inclusion of the lattice representation is faithful as a map of vector spaces. -/
theorem tauLInclusion_injective : Function.Injective (tauLInclusion F n ψ hψ) := by
  exact Subtype.val_injective

/-- The lattice representation is smooth for the subgroup topology on `K̃`. -/
theorem tauL_smooth :
    letI := derivedIntertwinerTopology F n ψ hψ
    SmoothRepresentation (G := metaplecticK F n ψ hψ)
      (V := LocalLatticeSpace F n) (tauL F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  intro v
  have h := (derivedIntertwinerSchwartz_smooth F n ψ hψ v.val).preimage
    (show Continuous (Subtype.val : metaplecticK F n ψ hψ → Mp F n ψ hψ) from
      continuous_subtype_val)
  convert h using 1
  ext g
  exact Subtype.ext_iff

/-- The nontrivial covering-kernel element belongs to `K̃`. -/
theorem metaplecticEpsilon_mem_K (hn : 0 < n) :
    metaplecticEpsilon F n ψ hψ hn ∈ metaplecticK F n ψ hψ := by
  change metaplecticProjection F n ψ hψ (metaplecticEpsilon F n ψ hψ hn) ∈
    integralSymplecticSubgroup F n
  rw [derivedIntertwinerEpsilon_projection]
  exact (integralSymplecticSubgroup F n).one_mem

/-- The same nontrivial kernel element, viewed in `K̃`. -/
def metaplecticKEpsilon (hn : 0 < n) : metaplecticK F n ψ hψ :=
  ⟨metaplecticEpsilon F n ψ hψ hn, metaplecticEpsilon_mem_K F n ψ hψ hn⟩

/-- The lattice representation is genuine. -/
theorem tauL_genuine (hn : 0 < n) : Genuine (V := LocalLatticeSpace F n) (tauL F n ψ hψ)
    (metaplecticKEpsilon F n ψ hψ hn) := by
  intro v
  apply Subtype.ext
  exact derivedIntertwinerSchwartz_genuine F n ψ hψ hn v.val

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
/-- The representation space of `τ_L` has the notes' dimension `q^(en)`. -/
theorem tauL_finrank : Module.finrank ℂ (LocalLatticeSpace F n) =
    residueCard F ^ (ramificationIndex (Integers F) * n) := by
  exact localLatticeSpace_finrank F n

end

section KType
variable {G V E : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]

/-- A `K`-type means an irreducible subrepresentation occurring on restriction to a compact
subgroup. This definition makes no Bernstein-type assertion. -/
def IsKType (H : Subgroup G) (σ : Representation ℂ H E) (ρ : Representation ℂ G V) : Prop :=
  IsCompact (H : Set G) ∧ Representation.IsIrreducible σ ∧
    ∃ i : Representation.IntertwiningMap σ (ρ.comp H.subtype), Function.Injective i

/-- For an irreducible representation, occurrence can equivalently be tested by a nonzero
intertwining map, reusing mathlib's Schur lemma. -/
theorem isKType_iff_nonzero (H : Subgroup G) (σ : Representation ℂ H E)
    (ρ : Representation ℂ G V) :
    IsKType H σ ρ ↔ IsCompact (H : Set G) ∧ Representation.IsIrreducible σ ∧
      ∃ i : Representation.IntertwiningMap σ (ρ.comp H.subtype), i ≠ 0 := by
  constructor
  · rintro ⟨hH, hσ, i, hi⟩
    letI := hσ
    refine ⟨hH, hσ, i, ?_⟩
    intro he
    have hzero : ∀ x : E, x = 0 := by
      intro x
      apply hi
      simp [he]
    have hbot : (⊥ : Subrepresentation σ) = ⊤ := by
      ext x
      simp [hzero x]
    exact bot_ne_top hbot
  · rintro ⟨hH, hσ, i, hi⟩
    letI := hσ
    exact ⟨hH, hσ, i, (Representation.IsIrreducible.injective_or_eq_zero i).resolve_right hi⟩
end KType

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- Every irreducible representation occurring in the lattice model is a `K̃`-type of `ωψ`.
Irreducibility here is the definition of a type, not a new hypothesis on the local field. -/
theorem isKType_of_tauL_occurrence (hn : 0 < n) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : Representation ℂ (metaplecticK F n ψ hψ) E) [Representation.IsIrreducible σ]
    (i : Representation.IntertwiningMap σ (tauL F n ψ hψ)) (hi : i ≠ 0) :
    letI := derivedIntertwinerTopology F n ψ hψ
    IsKType (metaplecticK F n ψ hψ) σ (omegaPsi F n ψ hψ) := by
  letI := derivedIntertwinerTopology F n ψ hψ
  refine ⟨(metaplecticK_compact_open F n ψ hψ hn).1, inferInstance,
    (tauLInclusion F n ψ hψ).comp i, ?_⟩
  have hinj : Function.Injective i := by
    set_option backward.isDefEq.respectTransparency false in
      exact (Representation.IsIrreducible.injective_or_eq_zero
        (G := metaplecticK F n ψ hψ) (k := ℂ) (V := E) (W := LocalLatticeSpace F n)
        (ρ := σ) (σ := tauL F n ψ hψ) i).resolve_right hi
  intro x y h
  apply hinj
  exact tauLInclusion_injective F n ψ hψ h

end
end Char2Theta.Dyadic

import Char2Theta.Section1.DyadicFourier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Separation.Profinite
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# 完整 L² 酉算子、Gaussian 积分与 Schrödinger 协变（§1.3）

本文件承接 `DyadicFourier` 的自对偶测度与测试函数 Fourier。先证明测试函数
在实际 `L²(Fⁿ,μ)` 中稠密，构造 Fourier 的唯一酉延拓，再构造二次相位、
归一化线性换元及下相位，证明代表元公式、复合律和 Fourier 协变。

随后对非退化二次型 `Q`，以 `Q(x+y)=Q(x)+Q(y)+2x·By` 记录极化映射，
定义 `Q∨=Q∘B⁻¹`。紧开球上的 Gaussian 积分最终恒定，其值 `C(Q)` 经
`γ(Q)=√δ(B)C(Q)` 归一化后模长为 1。主要关系为
`F M_Q F = γ(Q) M_(-Q∨) D_(B⁻¹) F⁻¹ M_(-Q∨)`；标准型 `q=∑xᵢ²`
满足 `(F M_q)³=γ(q)·Id`，并有 `F⁴=Id`，均给出实际酉群中的等式。

主要入口：`localFourierL2`、`quadraticPhaseL2`、`linearChangeL2`、
`gaussianTruncation_stabilizes`、`localWeilIndex`、`localFourierL2Unitary_quadratic_bruhat`。
最后复用双线性中心扩张构造局部 Heisenberg 群及其乘积拓扑，证明 Schrödinger
表示在测试函数上光滑、在完整 L² 上酉且强连续，并给出所有 L² 代表元的几乎处处公式。
`localFourierL2_schrodinger`、`linearChangeL2_schrodinger`、`quadraticPhaseL2_schrodinger`
将三类算子与中心固定群自同构连接；二次相位也允许退化型。
进一步构造完整辛矩阵群的忠实连续 Heisenberg 作用，识别三类变换的辛矩阵，
并将其 L² 协变统一到 `heisenbergSymplecticAction`。
末节构造具体酉交织对及其导出子群，证明二次根提升属于其中，并计算标准 Weyl
根词的 Gaussian 标量。通过对称剪切生成完整辛群，进一步证明导出群投影满射；
并精确刻画 Schrödinger 核、证明具体酉作用忠实，将投影核实现为酉中心化子中的子群。
通过紧支撑 Schrödinger 积分及秩一算子分解，证明完整 L² 中心化子的标量性，
将环境投影核识别为标量单位圆，并证明实际导出核中心性。核恰有两个元素的定理仍待完成。

秩一归一化指数另取 `γ(ax²)/γ(x²)`。一般 L² 元素由连续延拓定义，Gaussian
通过紧域积分定义；未声称相应全空间积分逐点绝对收敛。末尾证明 Weil 指数的
共轭与换元恒等式、平方类不变性、自对偶 Haar 的坐标乘积公式、对角乘法性及双曲平面
指数为一。另给出二元型的显式换元关系，将秩一平方指数的乘法性准确归约为
四维 Pfister 型的指数平方为一；该算术结论、实际交织群上的平方特征、规范提升的
识别及完整 metaplectic 表示仍待完成。最后用压缩映射证明小参数二次方程有根，
并据此建立各向异性二次型的极化估计和非阿基米德不等式，作为局部算术的准备。
另将任意实际酉交织算子的作用限制到整个 Schwartz–Bruhat 空间，验证表示律、
忠实性、标量作用、Schrödinger 协变及根算子公式。该表示定义在实际交织群及其
导出子群上；另通过 Heisenberg 固定向量刻画证明整个整数辛群原像保持 `S_L`，
构造环境交织群及实际导出子群的格表示。将这些表示识别为原文的 `ωψ` 与 `τ_L`
仍需二重覆盖的核定理。
-/

set_option autoImplicit false

/-!
## Dense embedding of local test functions in L²

Regularity approximates finite-measure sets by compact sets inside open sets.
Compact open intermediates then give Schwartz–Bruhat indicator approximations.
This uses the existing function space, without replacing L² by its test-function closure.
-/

namespace Char2Theta.Dyadic
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A locally compact totally disconnected space has a basis of compact open sets. -/
theorem schwartz_prespectral [LocallyCompactSpace X] [TotallyDisconnectedSpace X] :
    PrespectralSpace X := by
  constructor
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun U hU => hU.1)
  intro x U hx hU
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  obtain ⟨V, hV, hxV, hVK⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open hxK isOpen_interior
  exact ⟨V, ⟨hV.2, hK.of_isClosed_subset hV.1 (hVK.trans interior_subset)⟩,
    hxV, hVK.trans (interior_subset.trans hKU)⟩

variable [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν]

/-- Every local test function defines an actual L² equivalence class. -/
theorem schwartz_memLp_two (f : SchwartzBruhat X) : MemLp f.val 2 ν :=
  f.val.continuous.memLp_of_hasCompactSupport f.property

/-- The canonical complex-linear map from the original test functions to L². -/
def schwartzToL2 : SchwartzBruhat X →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f := (schwartz_memLp_two ν f).toLp f.val
  map_add' f g := by
    exact MemLp.toLp_add (schwartz_memLp_two ν f) (schwartz_memLp_two ν g)
  map_smul' c f := rfl

/-- The L² class has the original test function as an almost-everywhere representative. -/
theorem schwartzToL2_coeFn (f : SchwartzBruhat X) :
    (schwartzToL2 ν f : X → ℂ) =ᵐ[ν] f.val :=
  (schwartz_memLp_two ν f).coeFn_toLp

/-- For measures positive on nonempty opens, passing to L² loses no test functions. -/
theorem schwartzToL2_injective [ν.IsOpenPosMeasure] :
    Function.Injective (schwartzToL2 (X := X) ν) := by
  intro f g h
  apply Subtype.ext
  apply LocallyConstant.ext
  have hae : (f.val : X → ℂ) =ᵐ[ν] g.val :=
    (schwartzToL2_coeFn ν f).symm.trans (h ▸ schwartzToL2_coeFn ν g)
  exact congrFun (Measure.eq_of_ae_eq hae f.val.continuous g.val.continuous)

/-- The L² inner product agrees with the original Hermitian integral. -/
theorem schwartzToL2_inner (f g : SchwartzBruhat X) :
    inner ℂ (schwartzToL2 ν f) (schwartzToL2 ν g) =
      ∫ x, (starRingEnd ℂ) (f.val x) * g.val x ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [schwartzToL2_coeFn ν f, schwartzToL2_coeFn ν g] with x hf hg
  rw [hf, hg]
  change g.val x * (starRingEnd ℂ) (f.val x) = _
  exact mul_comm _ _

variable [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [ν.OuterRegular] [ν.InnerRegularCompactLTTop]

/-- Compactly supported locally constant functions approximate every L² function. -/
theorem exists_schwartz_eLpNorm_sub_le {f : X → ℂ} (hf : MemLp f 2 ν)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : SchwartzBruhat X, eLpNorm (f - (g.val : X → ℂ)) 2 ν ≤ ε := by
  letI : PrespectralSpace X := schwartz_prespectral
  have ha : ∃ g : X → ℂ, eLpNorm (f - g) 2 ν ≤ ε ∧
      IsLocallyConstant g ∧ HasCompactSupport g := by
    apply hf.induction_dense (by norm_num) _ _ _ _ hε
    · intro c t ht htν ε hε
      obtain ⟨δ, hδ, hadd⟩ := exists_Lp_half ℂ ν 2 hε
      obtain ⟨η, hη, hsmall⟩ := exists_eLpNorm_indicator_le (μ := ν) (p := 2)
        (by norm_num) c hδ.ne'
      have hη' : (η : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hη).ne'
      obtain ⟨K, hKt, hK, hdiff⟩ := ht.exists_isCompact_sdiff_lt htν.ne hη'
      have hKν : ν K ≠ ∞ := ne_top_of_le_ne_top htν.ne (measure_mono hKt)
      obtain ⟨U, hKU, hU, _, hUK⟩ := hK.isClosed.measurableSet.exists_isOpen_sdiff_lt hKν hη'
      obtain ⟨V, hV, hVo, hKV, hVU⟩ :=
        PrespectralSpace.exists_isCompact_and_isOpen_between hK hU hKU
      let g : LocallyConstant X ℂ := (LocallyConstant.const X c).indicator ⟨hV.isClosed, hVo⟩
      have hg : HasCompactSupport (g : X → ℂ) :=
        HasCompactSupport.of_support_subset_isCompact hV Set.support_indicator_subset
      have hmem : MemLp g 2 ν := g.continuous.memLp_of_hasCompactSupport hg
      have h1 : eLpNorm ((K.indicator fun _ => c) - t.indicator (fun _ => c)) 2 ν ≤ δ := by
        rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hKt]
        exact hsmall _ hdiff.le
      have h2 : eLpNorm ((g : X → ℂ) - K.indicator (fun _ => c)) 2 ν ≤ δ := by
        change eLpNorm ((V.indicator fun _ => c) - K.indicator (fun _ => c)) 2 ν ≤ δ
        rw [← indicator_sdiff hKV]
        exact hsmall _ ((measure_mono (sdiff_subset_sdiff_left hVU)).trans hUK.le)
      refine ⟨g, ?_, g.isLocallyConstant, hg⟩
      simpa only [sub_add_sub_cancel] using (hadd _ _
        (hmem.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hK.isClosed.measurableSet))
        ((aestronglyMeasurable_const.indicator hK.isClosed.measurableSet).sub
          (aestronglyMeasurable_const.indicator ht)) h2 h1).le
    · intro f g hf hg
      exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
    · intro f hf
      exact hf.1.continuous.aestronglyMeasurable
  obtain ⟨g, hg, hloc, hcomp⟩ := ha
  exact ⟨⟨⟨g, hloc⟩, hcomp⟩, hg⟩

/-- Density is in the full mathlib L² space, for the given regular measure. -/
theorem schwartzToL2_denseRange : DenseRange (schwartzToL2 (X := X) ν) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hg⟩ := exists_schwartz_eLpNorm_sub_le ν (Lp.memLp f)
    (ENNReal.ofReal_ne_zero_iff.mpr hhalf)
  refine ⟨g, ?_⟩
  rw [dist_edist]
  have he : edist f (schwartzToL2 ν g) = eLpNorm ((f : X → ℂ) - (g.val : X → ℂ)) 2 ν := by
    simpa only [schwartzToL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.toLp_coeFn] using
      Lp.edist_toLp_toLp (f : X → ℂ) (g.val : X → ℂ) (Lp.memLp f) (schwartz_memLp_two ν g)
  rw [he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg).trans_lt
    (by rw [ENNReal.toReal_ofReal hhalf.le]; linarith)

end
end Char2Theta.Dyadic

/-!
## Unitary Fourier transform on the full L² space

The same self-dual Haar measure is used in the source and target. Density and
Parseval allow mathlib's `LinearEquiv.extendOfIsometry` to extend the already
bijective test-function transform. Compatibility is equality of L² classes,
and hence an almost-everywhere equality of representatives.
-/

namespace Char2Theta.Dyadic
noncomputable section
open MeasureTheory

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

local notation "μ" => latticeFourierHaar F n

/-- The Hilbert space is mathlib's full L² space for the fixed self-dual Haar measure. -/
abbrev LocalL2 := Lp ℂ 2 μ

/-- Parseval supplies exactly the norm condition required for dense extension. -/
theorem schwartz_fourier_L2_norm (f : SchwartzBruhat (Fin n → F)) :
    ‖schwartzToL2 μ (localFourierEquiv F n ψ hψ f)‖ = ‖schwartzToL2 μ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    schwartzToL2_inner, schwartzToL2_inner, localFourierEquiv_apply,
    localFourierOperator_parseval]

/-- The unique extension of the local Fourier transform to a surjective complex-linear
isometry of the full L² space. No density or surjectivity hypothesis is added. -/
def localFourierL2 : LocalL2 F n ≃ₗᵢ[ℂ] LocalL2 F n :=
  (localFourierEquiv F n ψ hψ).extendOfIsometry
    (schwartzToL2 μ) (schwartzToL2 μ)
    (schwartzToL2_denseRange μ) (schwartzToL2_denseRange μ)
    (schwartz_fourier_L2_norm F n ψ hψ)

/-- Compatibility with the original Fourier operator on every test function. -/
@[simp]
theorem localFourierL2_apply_test (f : SchwartzBruhat (Fin n → F)) :
    localFourierL2 F n ψ hψ (schwartzToL2 μ f) =
      schwartzToL2 μ (localFourierOperator F n ψ hψ μ f) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- The L² extension has the original Fourier integral as its a.e. representative
when the input is a Schwartz–Bruhat function. -/
theorem localFourierL2_coeFn_test (f : SchwartzBruhat (Fin n → F)) :
    (localFourierL2 F n ψ hψ (schwartzToL2 μ f) : (Fin n → F) → ℂ) =ᵐ[μ]
      fun y => ∫ x, localFourierKernel F n ψ hψ y x * f.val x ∂μ := by
  rw [localFourierL2_apply_test]
  exact schwartzToL2_coeFn μ _

/-- The inverse L² operator also extends the already proved inverse on test functions. -/
@[simp]
theorem localFourierL2_symm_apply_test (f : SchwartzBruhat (Fin n → F)) :
    (localFourierL2 F n ψ hψ).symm (schwartzToL2 μ f) =
      schwartzToL2 μ ((localFourierEquiv F n ψ hψ).symm f) :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ f

/-- Plancherel as norm preservation for all L² classes. -/
theorem localFourierL2_norm (f : LocalL2 F n) :
    ‖localFourierL2 F n ψ hψ f‖ = ‖f‖ :=
  (localFourierL2 F n ψ hψ).norm_map f

/-- Parseval for arbitrary elements of the full Hilbert space. -/
theorem localFourierL2_inner (f g : LocalL2 F n) :
    inner ℂ (localFourierL2 F n ψ hψ f) (localFourierL2 F n ψ hψ g) = inner ℂ f g :=
  (localFourierL2 F n ψ hψ).inner_map_map f g

/-- Surjectivity is part of the constructed equivalence, not merely dense range. -/
theorem localFourierL2_surjective : Function.Surjective (localFourierL2 F n ψ hψ) :=
  (localFourierL2 F n ψ hψ).surjective

/-- The same operator packaged in mathlib's unitary group of bounded operators. -/
def localFourierL2Unitary : unitary (LocalL2 F n →L[ℂ] LocalL2 F n) :=
  Unitary.linearIsometryEquiv.symm (localFourierL2 F n ψ hψ)

@[simp]
theorem localFourierL2Unitary_apply (f : LocalL2 F n) :
    (localFourierL2Unitary F n ψ hψ : LocalL2 F n →L[ℂ] LocalL2 F n) f =
      localFourierL2 F n ψ hψ f := rfl

/-- A continuous linear extension compatible with the original transform is unique. -/
theorem localFourierL2_unique (T : LocalL2 F n →L[ℂ] LocalL2 F n)
    (hT : ∀ f : SchwartzBruhat (Fin n → F),
      T (schwartzToL2 μ f) = schwartzToL2 μ (localFourierOperator F n ψ hψ μ f)) :
    T = (localFourierL2 F n ψ hψ : LocalL2 F n →L[ℂ] LocalL2 F n) := by
  apply ContinuousLinearMap.ext
  exact (schwartzToL2_denseRange μ).induction
    (by rintro _ ⟨f, rfl⟩
        exact (hT f).trans (localFourierL2_apply_test F n ψ hψ f).symm)
    (isClosed_eq T.continuous (localFourierL2 F n ψ hψ).continuous)

/-- The Hilbert adjoint is the inverse transform on the entire L² space. -/
theorem localFourierL2_adjoint :
    ContinuousLinearMap.adjoint
      (localFourierL2 F n ψ hψ : LocalL2 F n →L[ℂ] LocalL2 F n) =
      ((localFourierL2 F n ψ hψ).symm : LocalL2 F n →L[ℂ] LocalL2 F n) :=
  (localFourierL2 F n ψ hψ).adjoint_eq_symm

/-- Fourier transforms of test-function approximations converge to the L² transform. -/
theorem localFourierL2_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → SchwartzBruhat (Fin n → F)} {u : LocalL2 F n}
    (hf : Filter.Tendsto (fun i => schwartzToL2 μ (f i)) l (nhds u)) :
    Filter.Tendsto (fun i => schwartzToL2 μ (localFourierOperator F n ψ hψ μ (f i)))
      l (nhds (localFourierL2 F n ψ hψ u)) := by
  simpa only [Function.comp_def, localFourierL2_apply_test] using
    ((localFourierL2 F n ψ hψ).continuous.tendsto u).comp hf

end
end Char2Theta.Dyadic

/-!
## Basic unitary operators on the full L² space

The convention is `M_Q f(x) = ψ(Q(x)) f(x)` and
`D_e f(x) = √δ(e) f(e x)`, where mathlib's additive Haar character is
characterized by `δ(e) • map e μ = μ`. Thus `δ(e)` is the image-volume
factor, not the reciprocal pushforward factor. Both operators are defined on
all L² classes; their representative formulas hold almost everywhere.

The transpose uses the bilinear coordinate pairing `x·y`. With the existing
positive-sign Fourier kernel, `F D_e = D_(e⁻ᵀ) F`. The lower phase is defined
explicitly as `F⁻¹ M_Q F`; no metaplectic lift or Weil scalar is asserted here.
-/

namespace Char2Theta.Dyadic
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

/-- Every quadratic form in finitely many local coordinates is continuous. -/
theorem quadraticForm_continuous (Q : QuadraticForm F (Fin n → F)) : Continuous Q := by
  letI : Invertible (2 : F) := invertibleOfNonzero (by norm_num)
  letI : NontriviallyNormedField F := NontriviallyNormedField.ofNormNeOne
    ⟨2, by norm_num, by
      have h := norm_algebraMap' F (2 : ℚ_[2])
      rw [map_ofNat] at h
      rw [h]
      exact (Padic.norm_natCast_lt_one_iff.mpr (dvd_refl 2)).ne⟩
  let B := Q.associated
  let C : (Fin n → F) →L[F] (Fin n → F) →L[F] F :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  have h : (fun x => C x x) = Q := by
    funext x
    exact Q.associated_eq_self_apply F x
  rw [← h]
  exact C.continuous.clm_apply continuous_id

/-- Coordinate duality for the bilinear dot product (no complex conjugation). -/
def coordinateDual : (Fin n → F) ≃ₗ[F] Module.Dual F (Fin n → F) :=
  (Pi.basisFun F (Fin n)).toDualEquiv

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem coordinateDual_apply (x y : Fin n → F) :
    coordinateDual F n x y = ∑ i, x i * y i := by
  let b := Pi.basisFun F (Fin n)
  have h := b.sum_repr y
  conv_lhs => rw [← h]
  change b.toDual x (∑ i, (b.repr y) i • b i) = _
  simp only [map_sum, map_smul, b.toDual_apply_left]
  simp [b, mul_comm]

/-- Transpose with respect to `x·y`, constructed from mathlib's dual equivalence. -/
def linearTranspose (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  ((coordinateDual F n).trans e.dualMap).trans (coordinateDual F n).symm

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
theorem dot_linearTranspose (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (x y : Fin n → F) :
    (∑ i, x i * linearTranspose F n e y i) = ∑ i, e x i * y i := by
  have h : coordinateDual F n (linearTranspose F n e y) x = coordinateDual F n y (e x) := by
    simp [linearTranspose, LinearEquiv.dualMap_apply]
  simpa only [coordinateDual_apply, mul_comm] using h

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem linearTranspose_symm (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearTranspose F n e.symm = (linearTranspose F n e).symm := by
  ext y : 1
  apply (coordinateDual F n).injective
  simp [linearTranspose, LinearEquiv.dualMap_symm]

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
local notation "μ" => latticeFourierHaar F n

/-- Equality on local test functions determines a continuous map on the full L² space. -/
theorem localL2_ext {T S : LocalL2 F n → LocalL2 F n}
    (hT : Continuous T) (hS : Continuous S)
    (h : ∀ f : SchwartzBruhat (Fin n → F), T (schwartzToL2 μ f) = S (schwartzToL2 μ f)) :
    T = S := by
  funext u
  exact (schwartzToL2_denseRange μ).induction
    (by rintro _ ⟨f, rfl⟩; exact h f) (isClosed_eq hT hS) u

/-! ### Normalized linear changes and their full L² representative formula -/

/-- A local linear equivalence is automatically a homeomorphism. -/
def linearHomeomorph (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (Fin n → F) ≃ₜ (Fin n → F) :=
  (e.restrictScalars ℚ_[2]).toContinuousLinearEquiv.toHomeomorph

/-- Haar modulus: `δ(e) • map e μ = μ`, independent of the Haar normalization. -/
def linearHaarModulus (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ≥0 :=
  addEquivAddHaarChar (e.restrictScalars ℚ_[2]).toContinuousLinearEquiv.toContinuousAddEquiv

theorem linearHaarModulus_pos (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    0 < linearHaarModulus F n e := addEquivAddHaarChar_pos _

theorem linearHaarModulus_smul_map (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearHaarModulus F n e • Measure.map e μ = μ :=
  addEquivAddHaarChar_smul_map μ _

@[simp] theorem linearHaarModulus_refl :
    linearHaarModulus F n (LinearEquiv.refl F _) = 1 :=
  addEquivAddHaarChar_refl

@[simp] theorem linearHaarModulus_symm (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearHaarModulus F n e.symm = (linearHaarModulus F n e)⁻¹ :=
  by
    unfold linearHaarModulus
    rw [show (e.symm.restrictScalars ℚ_[2]).toContinuousLinearEquiv.toContinuousAddEquiv =
      (e.restrictScalars ℚ_[2]).toContinuousLinearEquiv.toContinuousAddEquiv.symm by ext x; rfl]
    exact addEquivAddHaarChar_symm

theorem linearHaarModulus_trans (e a : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearHaarModulus F n (e.trans a) = linearHaarModulus F n e * linearHaarModulus F n a :=
  by
    unfold linearHaarModulus
    rw [show ((e.trans a).restrictScalars ℚ_[2]).toContinuousLinearEquiv.toContinuousAddEquiv =
      ((e.restrictScalars ℚ_[2]).toContinuousLinearEquiv.toContinuousAddEquiv).trans
      ((a.restrictScalars ℚ_[2]).toContinuousLinearEquiv.toContinuousAddEquiv) by ext x; rfl]
    exact addEquivAddHaarChar_trans

/-- Positive square root of the Haar modulus, for the convention `f(x) ↦ f(e x)`. -/
def linearChangeScale (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ :=
  Real.sqrt (linearHaarModulus F n e : ℝ)

theorem linearChangeScale_pos (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    0 < linearChangeScale F n e := Real.sqrt_pos.mpr (linearHaarModulus_pos F n e)

theorem linearChangeScale_sq (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearChangeScale F n e ^ 2 = (linearHaarModulus F n e : ℝ) := Real.sq_sqrt (by positivity)

@[simp] theorem linearChangeScale_symm (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearChangeScale F n e.symm = (linearChangeScale F n e)⁻¹ := by
  simp [linearChangeScale, Real.sqrt_inv]

theorem linearChangeScale_trans (e a : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearChangeScale F n (e.trans a) = linearChangeScale F n e * linearChangeScale F n a := by
  simp [linearChangeScale, linearHaarModulus_trans, Real.sqrt_mul (NNReal.coe_nonneg _)]

/-- Change of variables, stated with the factor on the left to avoid reciprocal ambiguity. -/
theorem linearHaarModulus_integral (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (g : (Fin n → F) → ℂ) :
    (linearHaarModulus F n e : ℂ) * (∫ x, g (e x) ∂μ) = ∫ x, g x ∂μ := by
  have h := congrArg (fun ν : Measure (Fin n → F) => ∫ x, g x ∂ν)
    (linearHaarModulus_smul_map F n e)
  rw [integral_smul_nnreal_measure] at h
  have hm : (∫ x, g x ∂Measure.map e μ) = ∫ x, g (e x) ∂μ :=
    (linearHomeomorph F n e).isClosedEmbedding.integral_map g
  rw [hm] at h
  exact h

/-- The normalized pullback on the original test-function space. -/
def linearChange (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    SchwartzBruhat (Fin n → F) ≃ₗ[ℂ] SchwartzBruhat (Fin n → F) :=
  (schwartzPullback (linearHomeomorph F n e)).trans
    (LinearEquiv.smulOfNeZero ℂ (SchwartzBruhat (Fin n → F)) (linearChangeScale F n e : ℂ)
      (Complex.ofReal_ne_zero.mpr (linearChangeScale_pos F n e).ne'))

@[simp] theorem linearChange_apply (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) (x : Fin n → F) :
    (linearChange F n e f).val x = (linearChangeScale F n e : ℂ) * f.val (e x) := rfl

/-- The square-root factor exactly compensates the Haar Jacobian. -/
theorem linearChange_L2_norm (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    ‖schwartzToL2 μ (linearChange F n e f)‖ = ‖schwartzToL2 μ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), schwartzToL2_inner, schwartzToL2_inner]
  congr 1
  calc
    _ = ∫ x, (linearHaarModulus F n e : ℂ) *
        ((starRingEnd ℂ) (f.val (e x)) * f.val (e x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [linearChange_apply, map_mul, Complex.conj_ofReal]
      rw [← linearChangeScale_sq F n e, Complex.ofReal_pow]
      ring
    _ = _ := by
      rw [integral_const_mul]
      exact linearHaarModulus_integral F n e (fun x => (starRingEnd ℂ) (f.val x) * f.val x)

/-- Normalized linear changes on the complete Hilbert space, for every `e ∈ GL(Fⁿ)`. -/
def linearChangeL2 (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) : LocalL2 F n ≃ₗᵢ[ℂ] LocalL2 F n :=
  (linearChange F n e).extendOfIsometry
    (schwartzToL2 μ) (schwartzToL2 μ)
    (schwartzToL2_denseRange μ) (schwartzToL2_denseRange μ)
    (linearChange_L2_norm F n e)

@[simp] theorem linearChangeL2_apply_test (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    linearChangeL2 F n e (schwartzToL2 μ f) = schwartzToL2 μ (linearChange F n e f) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- The pushforward measure, with its precise reciprocal Haar factor. -/
theorem linearHaarModulus_map (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    Measure.map e μ = (linearHaarModulus F n e)⁻¹ • μ := by
  have h := congrArg (fun ν : Measure (Fin n → F) => (linearHaarModulus F n e)⁻¹ • ν)
    (linearHaarModulus_smul_map F n e)
  simpa only [smul_smul, inv_mul_cancel₀ (linearHaarModulus_pos F n e).ne', one_smul] using h

/-- The normalized change is the actual weighted composition on every L² representative. -/
theorem linearChangeL2_coeFn (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (u : LocalL2 F n) :
    (linearChangeL2 F n e u : (Fin n → F) → ℂ) =ᵐ[μ]
      fun x => (linearChangeScale F n e : ℂ) * u (e x) := by
  let c : ℝ≥0∞ := ((linearHaarModulus F n e)⁻¹ : ℝ≥0)
  have hc : c ≠ ⊤ := ENNReal.coe_ne_top
  have he : Measure.map e μ ≤ c • μ := le_of_eq (linearHaarModulus_map F n e)
  have hm : Measurable e := (linearHomeomorph F n e).continuous.measurable
  let R : LocalL2 F n →L[ℝ] Lp ℂ 2 (Measure.map e μ) := Lp.LpToLpOfMeasureLeSMul hc he
  let P : Lp ℂ 2 (Measure.map e μ) →ₗᵢ[ℝ] LocalL2 F n :=
    Lp.compMeasurePreservingₗᵢ ℝ e ⟨hm, rfl⟩
  let T : LocalL2 F n →L[ℝ] LocalL2 F n :=
    linearChangeScale F n e • (P.toContinuousLinearMap.comp R)
  have hT (v : LocalL2 F n) : (T v : (Fin n → F) → ℂ) =ᵐ[μ]
      fun x => (linearChangeScale F n e : ℂ) * v (e x) := by
    filter_upwards [Lp.coeFn_smul (linearChangeScale F n e) (P (R v)),
      Lp.coeFn_compMeasurePreserving (R v) (show MeasurePreserving e μ (Measure.map e μ) from ⟨hm, rfl⟩),
      ae_eq_comp hm.aemeasurable (Lp.coeFn_LpToLpOfMeasureLeSMul hc he v)] with x hx hp hr
    change (P (R v) : (Fin n → F) → ℂ) x = (R v) (e x) at hp
    change (R v) (e x) = v (e x) at hr
    exact hx.trans (by rw [Pi.smul_apply, hp, hr]; rfl)
  have heq : (linearChangeL2 F n e : LocalL2 F n → LocalL2 F n) = T := by
    apply localL2_ext F n (linearChangeL2 F n e).continuous T.continuous
    intro f
    rw [linearChangeL2_apply_test]
    apply Lp.ext
    have hac : Measure.map e μ ≪ μ := Measure.absolutelyContinuous_of_le_smul he
    filter_upwards [schwartzToL2_coeFn μ (linearChange F n e f), hT (schwartzToL2 μ f),
      ae_eq_comp hm.aemeasurable (hac.ae_eq (schwartzToL2_coeFn μ f))] with x hf ht hx
    change (schwartzToL2 μ f : (Fin n → F) → ℂ) (e x) = f.val (e x) at hx
    rw [hf, ht, hx]
    rfl
  rw [congrFun heq u]
  exact hT u

/-- Pullback reverses composition: `D_e D_a = D_(a ∘ e)`. -/
theorem linearChangeL2_trans (e a : (Fin n → F) ≃ₗ[F] (Fin n → F)) (u : LocalL2 F n) :
    linearChangeL2 F n (e.trans a) u = linearChangeL2 F n e (linearChangeL2 F n a u) := by
  exact congrFun (localL2_ext F n
    (T := fun u => linearChangeL2 F n (e.trans a) u)
    (S := fun u => linearChangeL2 F n e (linearChangeL2 F n a u))
    (by fun_prop) (by fun_prop) (fun f => by
    simp only [linearChangeL2_apply_test]
    congr 1
    apply Subtype.ext
    ext x
    simp [linearChange_apply, linearChangeScale_trans, mul_assoc])) u

@[simp] theorem linearChangeL2_refl (u : LocalL2 F n) :
    linearChangeL2 F n (LinearEquiv.refl F _) u = u := by
  apply Lp.ext
  filter_upwards [linearChangeL2_coeFn F n (LinearEquiv.refl F _) u] with x hx
  simpa [linearChangeScale] using hx

/-- Inverting the linear change gives the inverse unitary operator. -/
theorem linearChangeL2_symm (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (linearChangeL2 F n e).symm = linearChangeL2 F n e.symm := by
  ext u : 1
  apply (linearChangeL2 F n e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← linearChangeL2_trans]
  simp

/-- Normalized linear change as an actual unitary bounded operator. -/
def linearChangeL2Unitary (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    unitary (LocalL2 F n →L[ℂ] LocalL2 F n) :=
  Unitary.linearIsometryEquiv.symm (linearChangeL2 F n e)

theorem linearChangeL2_adjoint (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    ContinuousLinearMap.adjoint (linearChangeL2 F n e : LocalL2 F n →L[ℂ] LocalL2 F n) =
      (linearChangeL2 F n e.symm : LocalL2 F n →L[ℂ] LocalL2 F n) := by
  rw [(linearChangeL2 F n e).adjoint_eq_symm, linearChangeL2_symm]

/-! ### Quadratic phase multipliers -/

variable (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The quadratic multiplier on the original Schwartz–Bruhat space. -/
def quadraticPhase (Q : QuadraticForm F (Fin n → F)) :=
  schwartzMultiplier (polynomialPhase F n ψ hψ Q (quadraticForm_continuous F n Q))

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
@[simp] theorem quadraticPhase_apply (Q : QuadraticForm F (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) (x : Fin n → F) :
    (quadraticPhase F n ψ hψ Q f).val x = (ψ (Q x) : ℂ) * f.val x := rfl

/-- Unit-modulus phases preserve the actual L² norm of a test function. -/
theorem quadraticPhase_L2_norm (Q : QuadraticForm F (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    ‖schwartzToL2 μ (quadraticPhase F n ψ hψ Q f)‖ = ‖schwartzToL2 μ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), schwartzToL2_inner, schwartzToL2_inner]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [quadraticPhase_apply, map_mul]
  have hm : (starRingEnd ℂ) (ψ (Q x) : ℂ) * (ψ (Q x) : ℂ) = 1 := by
    rw [Complex.conj_mul', norm_character_of_hasConductorFour F ψ hψ]
    norm_num
  calc
    _ = ((starRingEnd ℂ) (ψ (Q x) : ℂ) * (ψ (Q x) : ℂ)) *
        ((starRingEnd ℂ) (f.val x) * f.val x) := by ring
    _ = _ := by rw [hm, one_mul]

/-- Multiplication by `ψ(Q(x))`, extended to the full L² space as a unitary equivalence. -/
def quadraticPhaseL2 (Q : QuadraticForm F (Fin n → F)) : LocalL2 F n ≃ₗᵢ[ℂ] LocalL2 F n :=
  (quadraticPhase F n ψ hψ Q).extendOfIsometry
    (schwartzToL2 μ) (schwartzToL2 μ)
    (schwartzToL2_denseRange μ) (schwartzToL2_denseRange μ)
    (quadraticPhase_L2_norm F n ψ hψ Q)

@[simp] theorem quadraticPhaseL2_apply_test (Q : QuadraticForm F (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    quadraticPhaseL2 F n ψ hψ Q (schwartzToL2 μ f) =
      schwartzToL2 μ (quadraticPhase F n ψ hψ Q f) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-! ### Fourier covariance and reciprocal transpose modulus -/

/-- Fourier changes a linear pullback into the inverse transpose pullback.
This preliminary identity keeps the positive normalization factors explicit. -/
theorem localFourier_linearChange_scaled (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    (linearChangeScale F n e : ℂ) • localFourierOperator F n ψ hψ μ (linearChange F n e f) =
      schwartzPullback (linearHomeomorph F n (linearTranspose F n e.symm))
        (localFourierOperator F n ψ hψ μ f) := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro y
  change (linearChangeScale F n e : ℂ) *
    (∫ x, localFourierKernel F n ψ hψ y x *
      ((linearChangeScale F n e : ℂ) * f.val (e x)) ∂μ) =
    ∫ x, localFourierKernel F n ψ hψ (linearTranspose F n e.symm y) x * f.val x ∂μ
  have hk (x : Fin n → F) : localFourierKernel F n ψ hψ y x =
      localFourierKernel F n ψ hψ (linearTranspose F n e.symm y) (e x) := by
    simp only [localFourierKernel_apply, dot_linearTranspose, e.symm_apply_apply]
  simp_rw [hk, mul_left_comm _ (linearChangeScale F n e : ℂ)]
  rw [integral_const_mul, ← mul_assoc, ← pow_two, ← Complex.ofReal_pow, linearChangeScale_sq]
  exact linearHaarModulus_integral F n e
    (fun x => localFourierKernel F n ψ hψ (linearTranspose F n e.symm y) x * f.val x)

/-- The zero-coset indicator supplies a nonzero L² class, including in dimension zero. -/
theorem schwartzToL2_delta_ne_zero :
    schwartzToL2 μ (latticeDelta F n 0).val ≠ 0 := by
  intro h
  have hf := (schwartzToL2_injective μ) (h.trans (map_zero (schwartzToL2 μ)).symm)
  have h0 := congrArg (fun f : SchwartzBruhat (Fin n → F) => f.val (integralVector F n 0)) hf
  have hz : reduceVector F n 0 = 0 := by ext i; exact map_zero (Ideal.Quotient.mk _)
  simp [latticeDelta_integralVector, hz] at h0

/-- Self-duality forces the inverse transpose to have reciprocal Haar modulus.
The proof uses the already proved Plancherel theorem, without assuming a determinant formula. -/
theorem linearChangeScale_mul_inverseTranspose
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearChangeScale F n e * linearChangeScale F n (linearTranspose F n e.symm) = 1 := by
  let ψ := conductorFourCharacter F
  have hψ := conductorFourCharacter_hasConductorFour F
  let f := (latticeDelta F n 0).val
  let t := linearTranspose F n e.symm
  have h : ((linearChangeScale F n t : ℂ) * (linearChangeScale F n e : ℂ)) •
      localFourierOperator F n ψ hψ μ (linearChange F n e f) =
      linearChange F n t (localFourierOperator F n ψ hψ μ f) := by
    rw [mul_smul, localFourier_linearChange_scaled]
    rfl
  have hn := congrArg (fun g => ‖schwartzToL2 μ g‖) h
  simp only [map_smul, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (linearChangeScale_pos F n t).le,
    Real.norm_of_nonneg (linearChangeScale_pos F n e).le,
    linearChange_L2_norm] at hn
  change _ * ‖schwartzToL2 μ (localFourierEquiv F n ψ hψ (linearChange F n e f))‖ =
    ‖schwartzToL2 μ (localFourierEquiv F n ψ hψ f)‖ at hn
  rw [schwartz_fourier_L2_norm, schwartz_fourier_L2_norm, linearChange_L2_norm] at hn
  have hne : ‖schwartzToL2 μ f‖ ≠ 0 := norm_ne_zero_iff.mpr (schwartzToL2_delta_ne_zero F n)
  have he := (mul_right_cancel₀ hne) (hn.trans (one_mul _).symm)
  simpa only [mul_comm] using he

/-- Exact normalized covariance on all local test functions. -/
theorem localFourier_linearChange (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    localFourierOperator F n ψ hψ μ (linearChange F n e f) =
      linearChange F n (linearTranspose F n e.symm) (localFourierOperator F n ψ hψ μ f) := by
  have h := congrArg (fun g => (linearChangeScale F n (linearTranspose F n e.symm) : ℂ) • g)
    (localFourier_linearChange_scaled F n ψ hψ e f)
  rw [smul_smul, ← Complex.ofReal_mul, mul_comm,
    linearChangeScale_mul_inverseTranspose F n, Complex.ofReal_one, one_smul] at h
  exact h

/-- Fourier intertwines a normalized linear change with its inverse transpose on all L². -/
theorem localFourierL2_linearChange (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (linearChangeL2 F n e u) =
      linearChangeL2 F n (linearTranspose F n e.symm) (localFourierL2 F n ψ hψ u) := by
  exact congrFun (localL2_ext F n
    (T := fun u => localFourierL2 F n ψ hψ (linearChangeL2 F n e u))
    (S := fun u => linearChangeL2 F n (linearTranspose F n e.symm) (localFourierL2 F n ψ hψ u))
    (by fun_prop) (by fun_prop) (fun f => by
    simp only [linearChangeL2_apply_test, localFourierL2_apply_test, localFourier_linearChange])) u

/-! ### Phase algebra, coordinate covariance and Fourier conjugation -/

/-- The multiplier agrees a.e. with pointwise multiplication for every L² input. -/
theorem quadraticPhaseL2_coeFn (Q : QuadraticForm F (Fin n → F)) (u : LocalL2 F n) :
    (quadraticPhaseL2 F n ψ hψ Q u : (Fin n → F) → ℂ) =ᵐ[μ]
      fun x => (ψ (Q x) : ℂ) * u x := by
  let m : (Fin n → F) → ℂ := fun x => (ψ (Q x) : ℂ)
  have hm : MemLp m ⊤ μ := memLp_top_of_bound
    (((polynomialPhase F n ψ hψ Q (quadraticForm_continuous F n Q)).map (fun u : ℂˣ => (u : ℂ))).continuous.aestronglyMeasurable)
    1 (Filter.Eventually.of_forall (fun x => (norm_character_of_hasConductorFour F ψ hψ (Q x)).le))
  let T : LocalL2 F n →L[ℂ] LocalL2 F n :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hm.toLp m)
  have hT (v : LocalL2 F n) : (T v : (Fin n → F) → ℂ) =ᵐ[μ] fun x => m x * v x := by
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp m) v,
      hm.coeFn_toLp] with x hx hm'
    exact hx.trans (congrArg (fun c => c * v x) hm')
  have he : (quadraticPhaseL2 F n ψ hψ Q : LocalL2 F n → LocalL2 F n) = T := by
    apply localL2_ext F n (quadraticPhaseL2 F n ψ hψ Q).continuous T.continuous
    intro f
    rw [quadraticPhaseL2_apply_test]
    apply Lp.ext
    filter_upwards [schwartzToL2_coeFn μ (quadraticPhase F n ψ hψ Q f),
      hT (schwartzToL2 μ f), schwartzToL2_coeFn μ f] with x hf ht hx
    rw [hf, ht, hx]
    rfl
  rw [congrFun he u]
  exact hT u

/-- Quadratic phases form an additive family on the complete Hilbert space. -/
theorem quadraticPhaseL2_add (Q R : QuadraticForm F (Fin n → F)) (u : LocalL2 F n) :
    quadraticPhaseL2 F n ψ hψ (Q + R) u =
      quadraticPhaseL2 F n ψ hψ Q (quadraticPhaseL2 F n ψ hψ R u) := by
  apply Lp.ext
  filter_upwards [quadraticPhaseL2_coeFn F n ψ hψ (Q + R) u,
    quadraticPhaseL2_coeFn F n ψ hψ Q (quadraticPhaseL2 F n ψ hψ R u),
    quadraticPhaseL2_coeFn F n ψ hψ R u] with x h1 h2 h3
  rw [h1, h2, h3]
  simp [ψ.map_add_eq_mul, mul_assoc]

@[simp] theorem quadraticPhaseL2_zero (u : LocalL2 F n) :
    quadraticPhaseL2 F n ψ hψ 0 u = u := by
  apply Lp.ext
  filter_upwards [quadraticPhaseL2_coeFn F n ψ hψ 0 u] with x hx
  simpa using hx

/-- Negating the quadratic form gives the inverse, and therefore the Hilbert adjoint. -/
theorem quadraticPhaseL2_symm (Q : QuadraticForm F (Fin n → F)) :
    (quadraticPhaseL2 F n ψ hψ Q).symm = quadraticPhaseL2 F n ψ hψ (-Q) := by
  ext u : 1
  apply (quadraticPhaseL2 F n ψ hψ Q).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← quadraticPhaseL2_add, add_neg_cancel,
    quadraticPhaseL2_zero]

/-- The phase as an element of the actual unitary group of bounded operators. -/
def quadraticPhaseL2Unitary (Q : QuadraticForm F (Fin n → F)) :
    unitary (LocalL2 F n →L[ℂ] LocalL2 F n) :=
  Unitary.linearIsometryEquiv.symm (quadraticPhaseL2 F n ψ hψ Q)

theorem quadraticPhaseL2_adjoint (Q : QuadraticForm F (Fin n → F)) :
    ContinuousLinearMap.adjoint (quadraticPhaseL2 F n ψ hψ Q : LocalL2 F n →L[ℂ] LocalL2 F n) =
      (quadraticPhaseL2 F n ψ hψ (-Q) : LocalL2 F n →L[ℂ] LocalL2 F n) := by
  rw [(quadraticPhaseL2 F n ψ hψ Q).adjoint_eq_symm, quadraticPhaseL2_symm]

/-- Change of variables pulls the quadratic form back by the same linear map. -/
theorem linearChangeL2_quadraticPhase (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (Q : QuadraticForm F (Fin n → F)) (u : LocalL2 F n) :
    linearChangeL2 F n e (quadraticPhaseL2 F n ψ hψ Q u) =
      quadraticPhaseL2 F n ψ hψ (Q.comp e.toLinearMap) (linearChangeL2 F n e u) := by
  exact congrFun (localL2_ext F n
    (T := fun u => linearChangeL2 F n e (quadraticPhaseL2 F n ψ hψ Q u))
    (S := fun u => quadraticPhaseL2 F n ψ hψ (Q.comp e.toLinearMap) (linearChangeL2 F n e u))
    (by fun_prop) (by fun_prop) (fun f => by
    simp only [quadraticPhaseL2_apply_test, linearChangeL2_apply_test]
    congr 1
    apply Subtype.ext
    ext x
    change (linearChangeScale F n e : ℂ) * ((ψ (Q (e x)) : ℂ) * f.val (e x)) =
      (ψ (Q (e x)) : ℂ) * ((linearChangeScale F n e : ℂ) * f.val (e x))
    ring)) u

/-- Lower quadratic phase, with the explicit convention `F⁻¹ M_Q F`. -/
def lowerQuadraticPhaseL2 (Q : QuadraticForm F (Fin n → F)) :
    LocalL2 F n ≃ₗᵢ[ℂ] LocalL2 F n :=
  ((localFourierL2 F n ψ hψ).trans (quadraticPhaseL2 F n ψ hψ Q)).trans
    (localFourierL2 F n ψ hψ).symm

/-- Fourier turns the lower phase into the upper multiplication operator. -/
theorem localFourierL2_lowerQuadraticPhase (Q : QuadraticForm F (Fin n → F)) (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (lowerQuadraticPhaseL2 F n ψ hψ Q u) =
      quadraticPhaseL2 F n ψ hψ Q (localFourierL2 F n ψ hψ u) :=
  (localFourierL2 F n ψ hψ).apply_symm_apply _

/-- The lower phase restricts to the original test-function operators. -/
theorem lowerQuadraticPhaseL2_apply_test (Q : QuadraticForm F (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    lowerQuadraticPhaseL2 F n ψ hψ Q (schwartzToL2 μ f) =
      schwartzToL2 μ ((localFourierEquiv F n ψ hψ).symm
        (quadraticPhase F n ψ hψ Q (localFourierEquiv F n ψ hψ f))) := by
  simp [lowerQuadraticPhaseL2, localFourierEquiv_apply]

/-- Lower phases satisfy the same additive parameter law. -/
theorem lowerQuadraticPhaseL2_add (Q R : QuadraticForm F (Fin n → F)) (u : LocalL2 F n) :
    lowerQuadraticPhaseL2 F n ψ hψ (Q + R) u =
      lowerQuadraticPhaseL2 F n ψ hψ Q (lowerQuadraticPhaseL2 F n ψ hψ R u) := by
  simp [lowerQuadraticPhaseL2, quadraticPhaseL2_add]

/-- Long-root phases from the existing lattice model are instances of the full L² construction. -/
theorem quadraticPhaseL2_longRoot (i : Fin n) (t : Integers F)
    (f : SchwartzBruhat (Fin n → F)) :
    quadraticPhaseL2 F n ψ hψ ((t : F) • QuadraticMap.proj i i) (schwartzToL2 μ f) =
      schwartzToL2 μ (longRootOperator F n ψ hψ i t f) := by
  rw [quadraticPhaseL2_apply_test]
  congr 1
  apply Subtype.ext
  ext x
  simp [quadraticPhase_apply, longRootOperator, longRootPhase, polynomialPhase, pow_two]

/-- The upper short-root convention is `ψ(2t xᵢxⱼ)`, including its factor two. -/
theorem quadraticPhaseL2_shortRoot (i j : Fin n) (t : Integers F)
    (f : SchwartzBruhat (Fin n → F)) :
    quadraticPhaseL2 F n ψ hψ ((2 * (t : F)) • QuadraticMap.proj i j) (schwartzToL2 μ f) =
      schwartzToL2 μ (shortRootOperator F n ψ hψ i j t f) := by
  rw [quadraticPhaseL2_apply_test]
  congr 1
  apply Subtype.ext
  ext x
  simp [quadraticPhase_apply, shortRootOperator, shortRootPhase, polynomialPhase, mul_assoc]

/-- Quadratic phases commute with Fourier squared because `Q(-x)=Q(x)`. -/
theorem localFourierL2_sq_quadraticPhase (Q : QuadraticForm F (Fin n → F)) (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ Q u)) =
      quadraticPhaseL2 F n ψ hψ Q (localFourierL2 F n ψ hψ (localFourierL2 F n ψ hψ u)) := by
  exact congrFun (localL2_ext F n
    (T := fun u => localFourierL2 F n ψ hψ (localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ Q u)))
    (S := fun u => quadraticPhaseL2 F n ψ hψ Q (localFourierL2 F n ψ hψ (localFourierL2 F n ψ hψ u)))
    (by fun_prop) (by fun_prop) (fun f => by
    simp only [quadraticPhaseL2_apply_test, localFourierL2_apply_test]
    congr 1
    apply Subtype.ext
    ext x
    simp only [quadraticPhase_apply, localFourierOperator_sq, Q.map_neg])) u

/-- The opposite conjugation gives the same lower phase with this positive-sign Fourier convention. -/
theorem localFourierL2_quadraticPhase (Q : QuadraticForm F (Fin n → F)) (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ Q u) =
      lowerQuadraticPhaseL2 F n ψ hψ Q (localFourierL2 F n ψ hψ u) := by
  apply (localFourierL2 F n ψ hψ).injective
  rw [localFourierL2_lowerQuadraticPhase, localFourierL2_sq_quadraticPhase]

/-- The lower quadratic phase is also an element of the unitary group. -/
def lowerQuadraticPhaseL2Unitary (Q : QuadraticForm F (Fin n → F)) :
    unitary (LocalL2 F n →L[ℂ] LocalL2 F n) :=
  Unitary.linearIsometryEquiv.symm (lowerQuadraticPhaseL2 F n ψ hψ Q)

@[simp] theorem lowerQuadraticPhaseL2_zero (u : LocalL2 F n) :
    lowerQuadraticPhaseL2 F n ψ hψ 0 u = u := by
  simp [lowerQuadraticPhaseL2]

theorem lowerQuadraticPhaseL2_symm (Q : QuadraticForm F (Fin n → F)) :
    (lowerQuadraticPhaseL2 F n ψ hψ Q).symm = lowerQuadraticPhaseL2 F n ψ hψ (-Q) := by
  ext u : 1
  apply (lowerQuadraticPhaseL2 F n ψ hψ Q).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← lowerQuadraticPhaseL2_add, add_neg_cancel,
    lowerQuadraticPhaseL2_zero]

end
end Char2Theta.Dyadic

namespace Char2Theta.Dyadic
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

/-! ## Nondegenerate quadratic data and completion of the square -/

/-- A quadratic form together with its invertible polar map for the pairing `2x·y`. -/
@[ext] structure LocalQuadraticDatum (F : Type*) [Field F] (n : ℕ) where
  form : QuadraticForm F (Fin n → F)
  polarEquiv : (Fin n → F) ≃ₗ[F] (Fin n → F)
  map_add : ∀ x y, form (x + y) = form x + form y + 2 * ∑ i, x i * polarEquiv y i

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

namespace LocalQuadraticDatum
variable {F n} (D : LocalQuadraticDatum F n)

/-- Dual quadratic form obtained by completing the square. -/
def dualForm : QuadraticForm F (Fin n → F) := D.form.comp D.polarEquiv.symm.toLinearMap

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem dualForm_apply (x : Fin n → F) : D.dualForm x = D.form (D.polarEquiv.symm x) := rfl

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
/-- Completion of the square with exactly the original Fourier factor two. -/
theorem complete_square (x y : Fin n → F) :
    D.form x + 2 * ∑ i, x i * y i = D.form (x + D.polarEquiv.symm y) - D.dualForm y := by
  rw [D.map_add, D.polarEquiv.apply_symm_apply, dualForm_apply]
  ring

omit [FiniteDimensional ℚ_[2] F] in
/-- The polar map is symmetric for the coordinate dot product. -/
theorem polar_symmetric (x y : Fin n → F) :
    ∑ i, x i * D.polarEquiv y i = ∑ i, y i * D.polarEquiv x i := by
  have h := D.map_add x y
  have h' := D.map_add y x
  rw [add_comm y x] at h'
  apply (mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0))
  linear_combination h' - h

omit [FiniteDimensional ℚ_[2] F] in
/-- The inverse polar map is the polar map of the dual quadratic form. -/
theorem dualForm_map_add (x y : Fin n → F) :
    D.dualForm (x + y) = D.dualForm x + D.dualForm y +
      2 * ∑ i, x i * D.polarEquiv.symm y i := by
  simp only [dualForm_apply, LinearEquiv.map_add, D.map_add, D.polarEquiv.apply_symm_apply]
  congr 2
  have h := D.polar_symmetric (D.polarEquiv.symm x) (D.polarEquiv.symm y)
  simp only [D.polarEquiv.apply_symm_apply] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Construct the polar equivalence from mathlib's nondegeneracy predicate and duality. -/
def ofNondegenerate (Q : QuadraticForm F (Fin n → F)) (hQ : Q.Nondegenerate) :
    LocalQuadraticDatum F n := by
  let B : LinearMap.BilinForm F (Fin n → F) := Q.associated
  have hB : B.Nondegenerate := (QuadraticMap.nondegenerate_associated_iff (Q := Q)).mpr hQ
  let e := (B.toDual hB).trans (coordinateDual F n).symm
  refine ⟨Q, e, fun x y => ?_⟩
  have hd : (∑ i, x i * e y i) = B y x := by
    have he : coordinateDual F n (e y) x = B y x := by
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        LinearMap.BilinForm.toDual_def]
    simpa only [coordinateDual_apply, mul_comm] using he
  rw [hd, show B y x = B x y from QuadraticMap.associated_isSymm F Q y x]
  have hp := congrArg (fun b : LinearMap.BilinForm F (Fin n → F) => b x y)
    (QuadraticMap.two_nsmul_associated F Q)
  change 2 • B x y = Q (x + y) - Q x - Q y at hp
  simp only [two_smul] at hp
  linear_combination -hp

omit [FiniteDimensional ℚ_[2] F] in
@[simp] theorem ofNondegenerate_form (Q : QuadraticForm F (Fin n → F)) (hQ : Q.Nondegenerate) :
    (ofNondegenerate Q hQ).form = Q := rfl

end LocalQuadraticDatum

/-- The standard quadratic form, built from mathlib coordinate quadratic maps. -/
def standardLocalQuadraticForm : QuadraticForm F (Fin n → F) :=
  ∑ i : Fin n, QuadraticMap.proj i i

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem standardLocalQuadraticForm_apply (x : Fin n → F) :
    standardLocalQuadraticForm F n x = ∑ i, x i ^ 2 := by
  simp [standardLocalQuadraticForm, QuadraticMap.sum_apply, pow_two]

/-- Scalar nondegenerate forms `a∑xᵢ²`, including the rank-one Gaussian for every unit `a`. -/
def scalarQuadraticDatum (a : Fˣ) : LocalQuadraticDatum F n where
  form := (a : F) • standardLocalQuadraticForm F n
  polarEquiv := LinearEquiv.smulOfUnit a
  map_add x y := by
    change (a : F) * standardLocalQuadraticForm F n (x + y) =
      (a : F) * standardLocalQuadraticForm F n x +
      (a : F) * standardLocalQuadraticForm F n y + 2 * ∑ i, x i * ((a : F) * y i)
    simp only [standardLocalQuadraticForm_apply, Pi.add_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The standard form has identity polar map. -/
def standardQuadraticDatum : LocalQuadraticDatum F n where
  form := standardLocalQuadraticForm F n
  polarEquiv := LinearEquiv.refl F _
  map_add x y := by
    simp only [standardLocalQuadraticForm_apply, Pi.add_apply, LinearEquiv.refl_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem standardQuadraticDatum_dualForm :
    (standardQuadraticDatum F n).dualForm = standardLocalQuadraticForm F n := by
  ext x
  rfl

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem standardQuadraticDatum_form :
    (standardQuadraticDatum F n).form = standardLocalQuadraticForm F n := rfl

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem standardQuadraticDatum_polarEquiv :
    (standardQuadraticDatum F n).polarEquiv = LinearEquiv.refl F _ := rfl

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem scalarQuadraticDatum_one :
    scalarQuadraticDatum F n 1 = standardQuadraticDatum F n := by
  apply LocalQuadraticDatum.ext
  · simp [scalarQuadraticDatum, standardQuadraticDatum]
  · ext x i
    change (1 : F) * x i = x i
    exact one_mul _

/-! ## Compact open cutoffs and stabilization of Gaussian integrals -/

/-- Compact open ball indicator, used only at positive radii. -/
def gaussianCutoff (r : ℝ) (hr : 0 < r) : SchwartzBruhat (Fin n → F) :=
  ⟨(LocallyConstant.const (Fin n → F) (1 : ℂ)).indicator
    ⟨Metric.isClosed_closedBall, IsUltrametricDist.isOpen_closedBall _ hr.ne'⟩,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
      Set.support_indicator_subset⟩

@[simp] theorem gaussianCutoff_apply (r : ℝ) (hr : 0 < r) (x : Fin n → F) :
    (gaussianCutoff F n r hr).val x = if ‖x‖ ≤ r then 1 else 0 := by
  change (Metric.closedBall (0 : Fin n → F) r).indicator (fun _ => (1 : ℂ)) x = _
  by_cases hx : ‖x‖ ≤ r
  · rw [Set.indicator_of_mem (by simpa using hx), if_pos hx]
  · rw [Set.indicator_of_notMem (by simpa using hx), if_neg hx]

/-- Ultrametric balls are invariant under translations by their own elements. -/
theorem gaussianCutoff_add (r : ℝ) (hr : 0 < r) (a x : Fin n → F) (ha : ‖a‖ ≤ r) :
    (gaussianCutoff F n r hr).val (x + a) = (gaussianCutoff F n r hr).val x := by
  have hx : ‖x + a‖ ≤ r ↔ ‖x‖ ≤ r := by
    constructor
    · intro h
      have hh := IsUltrametricDist.norm_add_le_max (x + a) (-a)
      simpa using hh.trans (max_le h (by simpa using ha))
    · intro h
      exact (IsUltrametricDist.norm_add_le_max x a).trans (max_le h ha)
  simp only [gaussianCutoff_apply, hx]

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "μ" => latticeFourierHaar F n
local notation "𝓕" => localFourierOperator F n ψ hψ μ

/-- A genuine finite integral: the oscillatory quadratic functional on test functions. -/
def gaussianFunctional (Q : QuadraticForm F (Fin n → F)) (f : SchwartzBruhat (Fin n → F)) : ℂ :=
  ∫ x, (ψ (Q x) : ℂ) * f.val x ∂μ

include hψ in
/-- The quadratic functional is always integrated against a compactly supported integrable function. -/
theorem gaussianFunctional_integrable (Q : QuadraticForm F (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    Integrable (fun x => (ψ (Q x) : ℂ) * f.val x) μ :=
  (quadraticPhase F n ψ hψ Q f).val.continuous.integrable_of_hasCompactSupport
    (quadraticPhase F n ψ hψ Q f).property

/-- Gaussian integrals over compact open balls; the unrestricted phase is not integrated. -/
def gaussianTruncation (Q : QuadraticForm F (Fin n → F)) (r : ℝ) (hr : 0 < r) : ℂ :=
  gaussianFunctional F n ψ Q (gaussianCutoff F n r hr)

/-- Completing the square on a ball containing the required translation. -/
theorem fourier_gaussianCutoff (D : LocalQuadraticDatum F n) (r : ℝ) (hr : 0 < r)
    (y : Fin n → F) (hy : ‖D.polarEquiv.symm y‖ ≤ r) :
    (𝓕 (quadraticPhase F n ψ hψ D.form (gaussianCutoff F n r hr))).val y =
      (ψ (-D.dualForm y) : ℂ) * gaussianTruncation F n ψ D.form r hr := by
  change (∫ x, localFourierKernel F n ψ hψ y x *
    ((ψ (D.form x) : ℂ) * (gaussianCutoff F n r hr).val x) ∂μ) = _
  have hi (x : Fin n → F) : localFourierKernel F n ψ hψ y x * (ψ (D.form x) : ℂ) =
      (ψ (-D.dualForm y) : ℂ) * (ψ (D.form (x + D.polarEquiv.symm y)) : ℂ) := by
    simp only [localFourierKernel_apply, ← Units.val_mul, ← ψ.map_add_eq_mul]
    congr 2
    have h := D.complete_square x y
    linear_combination h
  calc
    _ = ∫ x, (ψ (-D.dualForm y) : ℂ) *
        ((ψ (D.form (x + D.polarEquiv.symm y)) : ℂ) *
          (gaussianCutoff F n r hr).val (x + D.polarEquiv.symm y)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [gaussianCutoff_add F n r hr _ _ hy, ← mul_assoc, hi, mul_assoc]
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_add_right_eq_self
        (fun x => (ψ (D.form x) : ℂ) * (gaussianCutoff F n r hr).val x) _

/-- Truncated Fourier duality once both compact supports fit in the cutoff ball. -/
theorem gaussian_duality_truncated (D : LocalQuadraticDatum F n)
    (f : SchwartzBruhat (Fin n → F)) (r : ℝ) (hr : 0 < r)
    (hf : ∀ x ∈ Function.support (𝓕 f).val, ‖x‖ ≤ r)
    (he : ∀ y ∈ Function.support f.val, ‖D.polarEquiv.symm y‖ ≤ r) :
    gaussianFunctional F n ψ D.form (𝓕 f) =
      gaussianTruncation F n ψ D.form r hr * gaussianFunctional F n ψ (-D.dualForm) f := by
  let g := quadraticPhase F n ψ hψ D.form (gaussianCutoff F n r hr)
  calc
    _ = ∫ x, g.val x * (𝓕 f).val x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : (𝓕 f).val x = 0
      · simp [hx]
      · simp [g, quadraticPhase_apply, gaussianCutoff_apply, hf x hx]
    _ = ∫ y, (𝓕 g).val y * f.val y ∂μ := (localFourierOperator_bilinear F n ψ hψ μ g f).symm
    _ = ∫ y, gaussianTruncation F n ψ D.form r hr *
        ((ψ ((-D.dualForm) y) : ℂ) * f.val y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : f.val y = 0
      · simp [hy]
      · rw [show (𝓕 g).val y = (ψ (-D.dualForm y) : ℂ) *
          gaussianTruncation F n ψ D.form r hr from
          fourier_gaussianCutoff F n ψ hψ D r hr y (he y hy)]
        simp only [QuadraticMap.neg_apply]
        ring
    _ = _ := integral_const_mul _ _

/-- Compactness supplies a common cutoff for every larger radius. -/
theorem gaussian_duality_large_radius (D : LocalQuadraticDatum F n)
    (f : SchwartzBruhat (Fin n → F)) :
    ∃ R > 0, ∀ r, R ≤ r → ∀ hr : 0 < r,
      gaussianFunctional F n ψ D.form (𝓕 f) =
        gaussianTruncation F n ψ D.form r hr * gaussianFunctional F n ψ (-D.dualForm) f := by
  obtain ⟨a, ha, hfa⟩ := (𝓕 f).property.isBounded.exists_pos_norm_le
  obtain ⟨b, hb, hfb⟩ := (f.property.image
    (linearHomeomorph F n D.polarEquiv.symm).continuous).isBounded.exists_pos_norm_le
  refine ⟨max a b, lt_max_of_lt_left ha, fun r hr hrpos =>
    gaussian_duality_truncated F n ψ hψ D f r hrpos ?_ ?_⟩
  · intro x hx
    exact (hfa x (subset_tsupport _ hx)).trans ((le_max_left a b).trans hr)
  · intro y hy
    exact (hfb _ ⟨y, subset_tsupport _ hy, rfl⟩).trans ((le_max_right a b).trans hr)

/-- Opposite phases cancel inside the convergent test-function integral. -/
theorem gaussianFunctional_neg_phase (Q : QuadraticForm F (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    gaussianFunctional F n ψ (-Q) (quadraticPhase F n ψ hψ Q f) = ∫ x, f.val x ∂μ := by
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [quadraticPhase_apply, QuadraticMap.neg_apply, ← mul_assoc,
    ← Units.val_mul, ← ψ.map_add_eq_mul, neg_add_cancel, ψ.map_zero_eq_one, Units.val_one, one_mul]

/-- A fixed reference test function with nonzero opposite-phase integral. -/
def gaussianReference (D : LocalQuadraticDatum F n) : SchwartzBruhat (Fin n → F) :=
  quadraticPhase F n ψ hψ D.dualForm (latticeDelta F n 0).val

theorem gaussianReference_integral_ne_zero (D : LocalQuadraticDatum F n) :
    gaussianFunctional F n ψ (-D.dualForm) (gaussianReference F n ψ hψ D) ≠ 0 := by
  rw [gaussianReference, gaussianFunctional_neg_phase]
  simpa [fourierTest, schwartzDilate, schwartzPullback] using integral_fourierTest_ne_zero F n (1 : Fˣ)

/-- The local oscillatory Gaussian integral, defined by convergent test-function integrals.
The stabilization theorem below identifies it with every sufficiently large ball integral. -/
def localGaussianIntegral (D : LocalQuadraticDatum F n) : ℂ :=
  gaussianFunctional F n ψ D.form (𝓕 (gaussianReference F n ψ hψ D)) /
    gaussianFunctional F n ψ (-D.dualForm) (gaussianReference F n ψ hψ D)

/-- Gaussian truncations are eventually exactly constant, not merely convergent. -/
theorem gaussianTruncation_stabilizes (D : LocalQuadraticDatum F n) :
    ∃ R > 0, ∀ r, R ≤ r → ∀ hr : 0 < r,
      gaussianTruncation F n ψ D.form r hr = localGaussianIntegral F n ψ hψ D := by
  obtain ⟨R, hR, h⟩ := gaussian_duality_large_radius F n ψ hψ D (gaussianReference F n ψ hψ D)
  refine ⟨R, hR, fun r hr hrpos => ?_⟩
  unfold localGaussianIntegral
  rw [h r hr hrpos, mul_div_cancel_right₀ _ (gaussianReference_integral_ne_zero F n ψ hψ D)]

/-- The Fourier transform of the Gaussian as a distribution on the original test space. -/
theorem gaussian_fourier_duality (D : LocalQuadraticDatum F n) (f : SchwartzBruhat (Fin n → F)) :
    gaussianFunctional F n ψ D.form (𝓕 f) =
      localGaussianIntegral F n ψ hψ D * gaussianFunctional F n ψ (-D.dualForm) f := by
  obtain ⟨R, hR, h⟩ := gaussian_duality_large_radius F n ψ hψ D f
  obtain ⟨S, hS, hstab⟩ := gaussianTruncation_stabilizes F n ψ hψ D
  have hp : 0 < max R S := lt_max_of_lt_left hR
  rw [h (max R S) (le_max_left _ _) hp, hstab (max R S) (le_max_right _ _) hp]

/-- The Fourier duality identity uniquely determines the Gaussian scalar. -/
theorem localGaussianIntegral_unique (D : LocalQuadraticDatum F n) (c : ℂ)
    (hc : ∀ f : SchwartzBruhat (Fin n → F),
      gaussianFunctional F n ψ D.form (𝓕 f) = c * gaussianFunctional F n ψ (-D.dualForm) f) :
    c = localGaussianIntegral F n ψ hψ D := by
  unfold localGaussianIntegral
  rw [hc, mul_div_cancel_right₀ _ (gaussianReference_integral_ne_zero F n ψ hψ D)]

/-! ## The Bruhat identity and the normalized Gaussian scalar -/

/-- Translation of the dual Gaussian functional is an inverse Fourier transform. -/
theorem gaussianFunctional_translate (D : LocalQuadraticDatum F n)
    (f : SchwartzBruhat (Fin n → F)) (y : Fin n → F) :
    gaussianFunctional F n ψ (-D.dualForm) (schwartzTranslate F n (-y) f) =
      (ψ (-D.dualForm y) : ℂ) *
        ((localFourierEquiv F n ψ hψ).symm (quadraticPhase F n ψ hψ (-D.dualForm) f)).val
          (D.polarEquiv.symm y) := by
  rw [localFourierEquiv_symm_apply]
  change (∫ x, (ψ (-D.dualForm x) : ℂ) * f.val (x + -y) ∂μ) =
    (ψ (-D.dualForm y) : ℂ) *
      ∫ x, localFourierKernel F n ψ hψ (-(D.polarEquiv.symm y)) x *
        ((ψ (-D.dualForm x) : ℂ) * f.val x) ∂μ
  rw [← integral_add_right_eq_self
    (fun x => (ψ (-D.dualForm x) : ℂ) * f.val (x + -y)) y, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [add_neg_cancel_right]
  have hp : (ψ (-D.dualForm (x + y)) : ℂ) =
      (ψ (-D.dualForm y) : ℂ) *
        (localFourierKernel F n ψ hψ (-(D.polarEquiv.symm y)) x * (ψ (-D.dualForm x) : ℂ)) := by
    simp only [localFourierKernel_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      ← Units.val_mul, ← ψ.map_add_eq_mul]
    congr 2
    rw [D.dualForm_map_add]
    ring
  rw [hp]
  ring

/-- The unnormalized Bruhat identity, with the actual stabilized Gaussian integral. -/
theorem localFourier_quadratic_bruhat_raw (D : LocalQuadraticDatum F n)
    (f : SchwartzBruhat (Fin n → F)) (y : Fin n → F) :
    (𝓕 (quadraticPhase F n ψ hψ D.form (𝓕 f))).val y =
      localGaussianIntegral F n ψ hψ D * (ψ (-D.dualForm y) : ℂ) *
        ((localFourierEquiv F n ψ hψ).symm (quadraticPhase F n ψ hψ (-D.dualForm) f)).val
          (D.polarEquiv.symm y) := by
  have ht : 𝓕 (schwartzTranslate F n (-y) f) = schwartzModulate F n ψ hψ y (𝓕 f) := by
    rw [localFourierOperator_translate, neg_neg]
  calc
    _ = gaussianFunctional F n ψ D.form (𝓕 (schwartzTranslate F n (-y) f)) := by
      rw [ht]
      apply integral_congr_ae
      filter_upwards [] with x
      change localFourierKernel F n ψ hψ y x * ((ψ (D.form x) : ℂ) * (𝓕 f).val x) =
        (ψ (D.form x) : ℂ) * (localFourierKernel F n ψ hψ y x * (𝓕 f).val x)
      ring
    _ = _ := by
      rw [gaussian_fourier_duality, gaussianFunctional_translate, mul_assoc]

/-- Weil index for the self-dual Haar measure and the positive kernel `ψ(2x·y)`.
The positive factor is the square root of the Haar modulus of the polar map. -/
def localWeilIndex (D : LocalQuadraticDatum F n) : ℂ :=
  (linearChangeScale F n D.polarEquiv : ℂ) * localGaussianIntegral F n ψ hψ D

/-- Normalized Bruhat relation on all Schwartz–Bruhat functions. -/
theorem localFourier_quadratic_bruhat (D : LocalQuadraticDatum F n)
    (f : SchwartzBruhat (Fin n → F)) :
    𝓕 (quadraticPhase F n ψ hψ D.form (𝓕 f)) =
      localWeilIndex F n ψ hψ D •
        quadraticPhase F n ψ hψ (-D.dualForm)
          (linearChange F n D.polarEquiv.symm
            ((localFourierEquiv F n ψ hψ).symm (quadraticPhase F n ψ hψ (-D.dualForm) f))) := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro y
  change _ = localWeilIndex F n ψ hψ D *
    (quadraticPhase F n ψ hψ (-D.dualForm)
      (linearChange F n D.polarEquiv.symm
        ((localFourierEquiv F n ψ hψ).symm (quadraticPhase F n ψ hψ (-D.dualForm) f)))).val y
  simp only [localFourier_quadratic_bruhat_raw, quadraticPhase_apply, linearChange_apply,
    QuadraticMap.neg_apply, localWeilIndex, linearChangeScale_symm, Complex.ofReal_inv]
  have hs : (linearChangeScale F n D.polarEquiv : ℂ) ≠ 0 := by
    exact_mod_cast (linearChangeScale_pos F n D.polarEquiv).ne'
  field_simp

/-- The same scalar and Bruhat identity on the full, completed L² space. -/
theorem localFourierL2_quadratic_bruhat (D : LocalQuadraticDatum F n) (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ D.form (localFourierL2 F n ψ hψ u)) =
      localWeilIndex F n ψ hψ D •
        quadraticPhaseL2 F n ψ hψ (-D.dualForm)
          (linearChangeL2 F n D.polarEquiv.symm
            ((localFourierL2 F n ψ hψ).symm (quadraticPhaseL2 F n ψ hψ (-D.dualForm) u))) := by
  exact congrFun (localL2_ext F n
    (T := fun u => localFourierL2 F n ψ hψ
      (quadraticPhaseL2 F n ψ hψ D.form (localFourierL2 F n ψ hψ u)))
    (S := fun u => localWeilIndex F n ψ hψ D •
      quadraticPhaseL2 F n ψ hψ (-D.dualForm)
        (linearChangeL2 F n D.polarEquiv.symm
          ((localFourierL2 F n ψ hψ).symm (quadraticPhaseL2 F n ψ hψ (-D.dualForm) u))))
    (by fun_prop) (by fun_prop) (fun f => by
      simp only [localFourierL2_apply_test, quadraticPhaseL2_apply_test,
        localFourierL2_symm_apply_test, linearChangeL2_apply_test,
        localFourier_quadratic_bruhat, map_smul])) u

/-- The normalized Gaussian scalar has modulus one, forced by the unitary Bruhat identity. -/
theorem norm_localWeilIndex (D : LocalQuadraticDatum F n) :
    ‖localWeilIndex F n ψ hψ D‖ = 1 := by
  have h := congrArg norm (localFourierL2_quadratic_bruhat F n ψ hψ D
    (schwartzToL2 μ (latticeDelta F n 0).val))
  simp only [LinearIsometryEquiv.norm_map, norm_smul] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (schwartzToL2_delta_ne_zero F n))
    (h.symm.trans (one_mul _).symm)

/-- The oscillatory Gaussian integral is nonzero. -/
theorem localGaussianIntegral_ne_zero (D : LocalQuadraticDatum F n) :
    localGaussianIntegral F n ψ hψ D ≠ 0 := by
  intro hz
  have h := norm_localWeilIndex F n ψ hψ D
  simp [localWeilIndex, hz] at h

/-! ## Compact-domain limits, absolute values and cubic relations -/

/-- The cutoff definition equals the usual integral over the compact open ball. -/
theorem gaussianTruncation_eq_setIntegral (Q : QuadraticForm F (Fin n → F))
    (r : ℝ) (hr : 0 < r) :
    gaussianTruncation F n ψ Q r hr =
      ∫ x in Metric.closedBall (0 : Fin n → F) r, (ψ (Q x) : ℂ) ∂μ := by
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with x
  change (ψ (Q x) : ℂ) * (gaussianCutoff F n r hr).val x = _
  rw [gaussianCutoff_apply]
  by_cases hx : ‖x‖ ≤ r
  · rw [if_pos hx, mul_one, Set.indicator_of_mem (by simpa using hx)]
  · rw [if_neg hx, mul_zero, Set.indicator_of_notMem (by simpa using hx)]

/-- The oscillatory integral is the eventual value of genuine compact-domain integrals. -/
theorem localGaussianIntegral_eventually_eq (D : LocalQuadraticDatum F n) :
    (fun r : ℝ => ∫ x in Metric.closedBall (0 : Fin n → F) r, (ψ (D.form x) : ℂ) ∂μ)
      =ᶠ[atTop] fun _ => localGaussianIntegral F n ψ hψ D := by
  obtain ⟨R, hR, h⟩ := gaussianTruncation_stabilizes F n ψ hψ D
  filter_upwards [eventually_ge_atTop R] with r hr
  rw [← gaussianTruncation_eq_setIntegral F n ψ D.form r (hR.trans_le hr)]
  exact h r hr (hR.trans_le hr)

/-- In particular these ball integrals converge to the local Gaussian integral. -/
theorem tendsto_gaussianIntegral (D : LocalQuadraticDatum F n) :
    Tendsto (fun r : ℝ => ∫ x in Metric.closedBall (0 : Fin n → F) r, (ψ (D.form x) : ℂ) ∂μ)
      atTop (𝓝 (localGaussianIntegral F n ψ hψ D)) :=
  tendsto_const_nhds.congr' (localGaussianIntegral_eventually_eq F n ψ hψ D).symm

/-- The exact absolute value of the unnormalized Gaussian integral. -/
theorem norm_localGaussianIntegral (D : LocalQuadraticDatum F n) :
    ‖localGaussianIntegral F n ψ hψ D‖ = (linearChangeScale F n D.polarEquiv)⁻¹ := by
  have h := norm_localWeilIndex F n ψ hψ D
  rw [localWeilIndex, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (linearChangeScale_pos F n D.polarEquiv).le] at h
  apply (mul_left_cancel₀ (linearChangeScale_pos F n D.polarEquiv).ne')
  rw [h, mul_inv_cancel₀ (linearChangeScale_pos F n D.polarEquiv).ne']

/-- Cancelling a phase and its negative on the full Hilbert space. -/
theorem quadraticPhaseL2_neg_cancel (Q : QuadraticForm F (Fin n → F)) (u : LocalL2 F n) :
    quadraticPhaseL2 F n ψ hψ (-Q) (quadraticPhaseL2 F n ψ hψ Q u) = u := by
  rw [← quadraticPhaseL2_add, neg_add_cancel, quadraticPhaseL2_zero]

/-- With positive Fourier kernel, the standard Weyl–unipotent word has cube `γ(q)·Id`. -/
theorem localFourierL2_standard_cubic (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ (standardLocalQuadraticForm F n)
      (localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ (standardLocalQuadraticForm F n)
        (localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ (standardLocalQuadraticForm F n) u))))) =
      localWeilIndex F n ψ hψ (standardQuadraticDatum F n) • u := by
  have h := localFourierL2_quadratic_bruhat F n ψ hψ (standardQuadraticDatum F n)
    (quadraticPhaseL2 F n ψ hψ (standardLocalQuadraticForm F n)
      (localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ (standardLocalQuadraticForm F n) u)))
  simpa only [standardQuadraticDatum_form, standardQuadraticDatum_dualForm,
    standardQuadraticDatum_polarEquiv, LinearEquiv.refl_symm, quadraticPhaseL2_neg_cancel,
    LinearIsometryEquiv.symm_apply_apply, linearChangeL2_refl] using h

/-- Standard cubic relation already holds on the original test-function space. -/
theorem localFourier_standard_cubic (f : SchwartzBruhat (Fin n → F)) :
    𝓕 (quadraticPhase F n ψ hψ (standardLocalQuadraticForm F n)
      (𝓕 (quadraticPhase F n ψ hψ (standardLocalQuadraticForm F n)
        (𝓕 (quadraticPhase F n ψ hψ (standardLocalQuadraticForm F n) f))))) =
      localWeilIndex F n ψ hψ (standardQuadraticDatum F n) • f := by
  apply schwartzToL2_injective μ
  simpa only [localFourierL2_apply_test, quadraticPhaseL2_apply_test, map_smul] using
    localFourierL2_standard_cubic F n ψ hψ (schwartzToL2 μ f)

/-! ## Relations in the actual unitary group -/

/-- The normalized Gaussian scalar belongs to mathlib's unitary group of complex scalars. -/
def localWeilScalar (D : LocalQuadraticDatum F n) : unitary ℂ := by
  refine ⟨localWeilIndex F n ψ hψ D, ?_, ?_⟩
  · change (starRingEnd ℂ) _ * _ = 1
    rw [Complex.conj_mul', norm_localWeilIndex]
    norm_num
  · change _ * (starRingEnd ℂ) _ = 1
    rw [mul_comm, Complex.conj_mul', norm_localWeilIndex]
    norm_num

/-- Central scalar operator associated to the Weil index. -/
def localWeilScalarL2 (D : LocalQuadraticDatum F n) :
    unitary (LocalL2 F n →L[ℂ] LocalL2 F n) :=
  Unitary.linearIsometryEquiv.symm
    (localWeilScalar F n ψ hψ D • LinearIsometryEquiv.refl ℂ (LocalL2 F n))

@[simp] theorem localWeilScalarL2_apply (D : LocalQuadraticDatum F n) (u : LocalL2 F n) :
    (localWeilScalarL2 F n ψ hψ D : LocalL2 F n →L[ℂ] LocalL2 F n) u =
      localWeilIndex F n ψ hψ D • u := rfl

/-- Bruhat relation in the actual unitary group; multiplication is operator composition. -/
theorem localFourierL2Unitary_quadratic_bruhat (D : LocalQuadraticDatum F n) :
    localFourierL2Unitary F n ψ hψ * quadraticPhaseL2Unitary F n ψ hψ D.form *
      localFourierL2Unitary F n ψ hψ =
    localWeilScalarL2 F n ψ hψ D * quadraticPhaseL2Unitary F n ψ hψ (-D.dualForm) *
      linearChangeL2Unitary F n D.polarEquiv.symm * (localFourierL2Unitary F n ψ hψ)⁻¹ *
        quadraticPhaseL2Unitary F n ψ hψ (-D.dualForm) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro u
  change localFourierL2 F n ψ hψ (quadraticPhaseL2 F n ψ hψ D.form (localFourierL2 F n ψ hψ u)) =
    localWeilIndex F n ψ hψ D • quadraticPhaseL2 F n ψ hψ (-D.dualForm)
      (linearChangeL2 F n D.polarEquiv.symm
        (ContinuousLinearMap.adjoint (localFourierL2 F n ψ hψ : LocalL2 F n →L[ℂ] LocalL2 F n)
          (quadraticPhaseL2 F n ψ hψ (-D.dualForm) u)))
  rw [localFourierL2_adjoint]
  exact localFourierL2_quadratic_bruhat F n ψ hψ D u

/-- The standard cubic Weil relation as an equality of elements of the unitary group. -/
theorem localFourierL2Unitary_standard_cubic :
    (localFourierL2Unitary F n ψ hψ *
      quadraticPhaseL2Unitary F n ψ hψ (standardLocalQuadraticForm F n)) ^ 3 =
      localWeilScalarL2 F n ψ hψ (standardQuadraticDatum F n) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro u
  exact localFourierL2_standard_cubic F n ψ hψ u

/-- The fourth-power Weyl relation on the completed Hilbert space. -/
theorem localFourierL2_four (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (localFourierL2 F n ψ hψ
      (localFourierL2 F n ψ hψ (localFourierL2 F n ψ hψ u))) = u := by
  exact congrFun (localL2_ext F n
    (T := fun u => localFourierL2 F n ψ hψ (localFourierL2 F n ψ hψ
      (localFourierL2 F n ψ hψ (localFourierL2 F n ψ hψ u))))
    (S := id) (by fun_prop) (by fun_prop) (fun f => by
      simp only [localFourierL2_apply_test, id_eq]
      congr 1
      apply Subtype.ext
      ext x
      rw [localFourierOperator_sq, localFourierOperator_sq, neg_neg])) u

/-- The fourth-power Weyl relation in mathlib's unitary group. -/
theorem localFourierL2Unitary_pow_four : (localFourierL2Unitary F n ψ hψ) ^ 4 = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro u
  exact localFourierL2_four F n ψ hψ u

end

/-! ## The normalized rank-one Weil index -/

noncomputable section
open MeasureTheory
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Rank-one Weil index normalized to equal one at the coefficient `1`.
This is a ratio of the two oscillatory indices, not the scalar of the Bruhat formula itself. -/
def normalizedRankOneWeilIndex (a : Fˣ) : ℂ :=
  localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 a) /
    localWeilIndex F 1 ψ hψ (standardQuadraticDatum F 1)

/-- The normalized rank-one index still has modulus one. -/
theorem norm_normalizedRankOneWeilIndex (a : Fˣ) :
    ‖normalizedRankOneWeilIndex F ψ hψ a‖ = 1 := by
  rw [normalizedRankOneWeilIndex, norm_div, norm_localWeilIndex, norm_localWeilIndex, div_self one_ne_zero]

@[simp] theorem normalizedRankOneWeilIndex_one :
    normalizedRankOneWeilIndex F ψ hψ 1 = 1 := by
  rw [normalizedRankOneWeilIndex, scalarQuadraticDatum_one, div_self]
  exact norm_ne_zero_iff.mp (by rw [norm_localWeilIndex]; exact one_ne_zero)

end
end Char2Theta.Dyadic

/-!
## Local Heisenberg representation and covariance (§1.3, equation (2.1))

The central cocycle is the notes' pairing, without a factor one half. The existing
Fourier, linear-change and quadratic-phase operators intertwine the resulting
Schrödinger representation on both test functions and the full Hilbert space.
These are concrete Heisenberg automorphisms and intertwiners; they do not yet
construct the metaplectic double cover or its lattice representation.
-/

namespace Char2Theta.Dyadic
noncomputable section

/-- The local central cocycle is the original symplectic pairing, with no factor `1/2`. -/
def localHeisenbergCocycle (F : Type*) [CommRing F] (n : ℕ) : W F n →+ W F n →+ F where
  toFun v :=
    { toFun := pairing v
      map_zero' := by simp [pairing]
      map_add' := by
        intro w z
        simp [pairing, dotProduct_add, add_dotProduct]
        ring }
  map_zero' := by ext w; simp [pairing]
  map_add' v w := by
    ext z
    simp [pairing, dotProduct_add, add_dotProduct]
    ring

/-- The group `H(W)=W×F` with central product `t+t'+⟨v,v'⟩`. -/
abbrev LocalHeisenberg (F : Type*) [CommRing F] (n : ℕ) :=
  BilinearExtension (localHeisenbergCocycle F n)

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The Schrödinger operator of (2.1), on the original test-function space. -/
def localSchrodinger (h : LocalHeisenberg F n) :
    SchwartzBruhat (Fin n → F) ≃ₗ[ℂ] SchwartzBruhat (Fin n → F) :=
  (schwartzTranslate F n (-h.label.2)).trans
    (schwartzMultiplier (polynomialPhase F n ψ hψ
      (fun z => h.central + 2 * dotProduct h.label.1 z - dotProduct h.label.1 h.label.2)
      (by unfold dotProduct; fun_prop)))

@[simp] theorem localSchrodinger_apply (h : LocalHeisenberg F n)
    (f : SchwartzBruhat (Fin n → F)) (z : Fin n → F) :
    (localSchrodinger F n ψ hψ h f).val z =
      (ψ (h.central + 2 * dotProduct h.label.1 z - dotProduct h.label.1 h.label.2) : ℂ) *
        f.val (z - h.label.2) := by
  simp [localSchrodinger, schwartzTranslate, polynomialPhase, sub_eq_add_neg]

@[simp] theorem localSchrodinger_one (f : SchwartzBruhat (Fin n → F)) :
    localSchrodinger F n ψ hψ 1 f = f := by
  apply Subtype.ext
  ext z
  simp [localSchrodinger_apply]

/-- Composition is the group law with the pairing and sign conventions of the notes. -/
theorem localSchrodinger_mul (g h : LocalHeisenberg F n)
    (f : SchwartzBruhat (Fin n → F)) :
    localSchrodinger F n ψ hψ (g * h) f =
      localSchrodinger F n ψ hψ g (localSchrodinger F n ψ hψ h f) := by
  apply Subtype.ext
  ext z
  simp only [localSchrodinger_apply, BilinearExtension.mul_label,
    BilinearExtension.mul_central, Prod.fst_add, Prod.snd_add]
  rw [← mul_assoc, ← Units.val_mul, ← ψ.map_add_eq_mul]
  congr 2
  · congr 1
    change g.central + h.central + pairing g.label h.label +
      2 * dotProduct (g.label.1 + h.label.1) z -
        dotProduct (g.label.1 + h.label.1) (g.label.2 + h.label.2) = _
    simp only [pairing, add_dotProduct, dotProduct_add, dotProduct_sub]
    ring
  · abel

/-- The local Heisenberg group acts linearly on the original test-function space. -/
def localSchrodingerRepresentation :
    Representation ℂ (LocalHeisenberg F n) (SchwartzBruhat (Fin n → F)) where
  toFun h := (localSchrodinger F n ψ hψ h).toLinearMap
  map_one' := by apply LinearMap.ext; intro f; exact localSchrodinger_one F n ψ hψ f
  map_mul' g h := by apply LinearMap.ext; intro f; exact localSchrodinger_mul F n ψ hψ g h f

/-- The center acts by the originally chosen character. -/
theorem localSchrodinger_center (t : F) (f : SchwartzBruhat (Fin n → F)) :
    localSchrodinger F n ψ hψ (BilinearExtension.ofCenter t) f = (ψ t : ℂ) • f := by
  apply Subtype.ext
  ext z
  simp [localSchrodinger_apply]

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
local notation "μ" => latticeFourierHaar F n

/-- The character has modulus one and translation preserves Haar measure. -/
theorem localSchrodinger_L2_norm (h : LocalHeisenberg F n)
    (f : SchwartzBruhat (Fin n → F)) :
    ‖schwartzToL2 μ (localSchrodinger F n ψ hψ h f)‖ = ‖schwartzToL2 μ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), schwartzToL2_inner, schwartzToL2_inner]
  congr 1
  calc
    _ = ∫ z, (starRingEnd ℂ) (f.val (z - h.label.2)) * f.val (z - h.label.2) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with z
      rw [localSchrodinger_apply, map_mul]
      have hm : (starRingEnd ℂ) (ψ (h.central + 2 * dotProduct h.label.1 z -
          dotProduct h.label.1 h.label.2) : ℂ) *
          (ψ (h.central + 2 * dotProduct h.label.1 z - dotProduct h.label.1 h.label.2) : ℂ) = 1 := by
        rw [Complex.conj_mul', norm_character_of_hasConductorFour F ψ hψ]
        norm_num
      calc
        _ = ((starRingEnd ℂ) (ψ (h.central + 2 * dotProduct h.label.1 z -
            dotProduct h.label.1 h.label.2) : ℂ) *
            (ψ (h.central + 2 * dotProduct h.label.1 z - dotProduct h.label.1 h.label.2) : ℂ)) *
            ((starRingEnd ℂ) (f.val (z - h.label.2)) * f.val (z - h.label.2)) := by ring
        _ = _ := by rw [hm, one_mul]
    _ = _ := MeasureTheory.integral_sub_right_eq_self
      (fun z => (starRingEnd ℂ) (f.val z) * f.val z) h.label.2 («μ» := latticeFourierHaar F n)

/-- The unitary Schrödinger operator on the full L² space. -/
def localSchrodingerL2 (h : LocalHeisenberg F n) : LocalL2 F n ≃ₗᵢ[ℂ] LocalL2 F n :=
  (localSchrodinger F n ψ hψ h).extendOfIsometry
    (schwartzToL2 μ) (schwartzToL2 μ)
    (schwartzToL2_denseRange μ) (schwartzToL2_denseRange μ)
    (localSchrodinger_L2_norm F n ψ hψ h)

@[simp] theorem localSchrodingerL2_apply_test (h : LocalHeisenberg F n)
    (f : SchwartzBruhat (Fin n → F)) :
    localSchrodingerL2 F n ψ hψ h (schwartzToL2 μ f) =
      schwartzToL2 μ (localSchrodinger F n ψ hψ h f) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

@[simp] theorem localSchrodingerL2_one (u : LocalL2 F n) :
    localSchrodingerL2 F n ψ hψ 1 u = u := by
  exact congrFun (localL2_ext F n (T := localSchrodingerL2 F n ψ hψ 1) (S := id)
    (by fun_prop) (by fun_prop) (fun f => by simp)) u

theorem localSchrodingerL2_mul (g h : LocalHeisenberg F n) (u : LocalL2 F n) :
    localSchrodingerL2 F n ψ hψ (g * h) u =
      localSchrodingerL2 F n ψ hψ g (localSchrodingerL2 F n ψ hψ h u) := by
  exact congrFun (localL2_ext F n
    (T := localSchrodingerL2 F n ψ hψ (g * h))
    (S := fun u => localSchrodingerL2 F n ψ hψ g (localSchrodingerL2 F n ψ hψ h u))
    (by fun_prop) (by fun_prop) (fun f => by simp [localSchrodinger_mul])) u

/-- A homomorphism into mathlib's actual group of unitary bounded operators. -/
def localSchrodingerL2Unitary :
    LocalHeisenberg F n →* unitary (LocalL2 F n →L[ℂ] LocalL2 F n) where
  toFun h := Unitary.linearIsometryEquiv.symm (localSchrodingerL2 F n ψ hψ h)
  map_one' := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact localSchrodingerL2_one F n ψ hψ
  map_mul' g h := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact localSchrodingerL2_mul F n ψ hψ g h

/-! ## Covariance of the three existing Weil operators -/

/-- Polar map of any quadratic form, including degenerate root forms. -/
def quadraticPolarMap (Q : QuadraticForm F (Fin n → F)) :
    (Fin n → F) →ₗ[F] (Fin n → F) :=
  (coordinateDual F n).symm.toLinearMap.comp Q.associated

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  [FiniteDimensional ℚ_[2] F] in
theorem dot_quadraticPolarMap (Q : QuadraticForm F (Fin n → F)) (x y : Fin n → F) :
    dotProduct (quadraticPolarMap F n Q y) x = Q.associated y x := by
  change dotProduct ((coordinateDual F n).symm (Q.associated y)) x = _
  rw [dotProduct, ← coordinateDual_apply, LinearEquiv.apply_symm_apply]

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  [FiniteDimensional ℚ_[2] F] in
theorem quadraticForm_sub_polar (Q : QuadraticForm F (Fin n → F)) (x y : Fin n → F) :
    Q (x - y) = Q x + Q y - 2 * dotProduct (quadraticPolarMap F n Q y) x := by
  rw [dot_quadraticPolarMap, QuadraticMap.associated_isSymm F Q y x]
  have h := congrArg (fun b : LinearMap.BilinForm F (Fin n → F) => b x (-y))
    (QuadraticMap.two_nsmul_associated F Q)
  change 2 • Q.associated x (-y) = Q (x + -y) - Q x - Q (-y) at h
  simp only [map_neg, QuadraticMap.map_neg, two_smul, ← sub_eq_add_neg] at h
  linear_combination -h

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
theorem dot_linearTranspose_left (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (a b : Fin n → F) : dotProduct (linearTranspose F n e a) b = dotProduct a (e b) := by
  simpa only [dotProduct, mul_comm] using dot_linearTranspose F n e b a

/-- Weyl rotation as a center-fixing group automorphism, for the positive Fourier kernel. -/
def heisenbergWeyl : LocalHeisenberg F n ≃* LocalHeisenberg F n where
  toFun h := ⟨(h.label.2, -h.label.1), h.central⟩
  invFun h := ⟨(-h.label.2, h.label.1), h.central⟩
  left_inv h := by ext <;> simp
  right_inv h := by ext <;> simp
  map_mul' g h := by
    apply BilinearExtension.ext
    · simp [add_comm]
    · change g.central + h.central + pairing g.label h.label =
        g.central + h.central + pairing (g.label.2, -g.label.1) (h.label.2, -h.label.1)
      simp only [pairing, dotProduct_neg]
      rw [dotProduct_comm g.label.2 h.label.1, dotProduct_comm h.label.2 g.label.1]
      ring

/-- Label change for pullback by `e`: the center-fixing automorphism `(x,y,t) ↦ (eᵀx,e⁻¹y,t)`. -/
def heisenbergLinearChange (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    LocalHeisenberg F n ≃* LocalHeisenberg F n where
  toFun h := ⟨(linearTranspose F n e h.label.1, e.symm h.label.2), h.central⟩
  invFun h := ⟨((linearTranspose F n e).symm h.label.1, e h.label.2), h.central⟩
  left_inv h := by ext <;> simp
  right_inv h := by ext <;> simp
  map_mul' g h := by
    apply BilinearExtension.ext
    · simp
    · change g.central + h.central + pairing g.label h.label =
        g.central + h.central + pairing (linearTranspose F n e g.label.1, e.symm g.label.2)
          (linearTranspose F n e h.label.1, e.symm h.label.2)
      simp only [pairing, dot_linearTranspose_left, LinearEquiv.apply_symm_apply]

/-- The quadratic label shear is an automorphism even for degenerate quadratic forms. -/
def heisenbergQuadraticShear (Q : QuadraticForm F (Fin n → F)) :
    LocalHeisenberg F n ≃* LocalHeisenberg F n where
  toFun h := ⟨(h.label.1 + quadraticPolarMap F n Q h.label.2, h.label.2), h.central⟩
  invFun h := ⟨(h.label.1 - quadraticPolarMap F n Q h.label.2, h.label.2), h.central⟩
  left_inv h := by ext <;> simp
  right_inv h := by ext <;> simp
  map_mul' g h := by
    apply BilinearExtension.ext
    · simp only [BilinearExtension.mul_label, Prod.fst_add, Prod.snd_add, map_add]
      congr 1
      ext i
      simp
      ring
    · change g.central + h.central + pairing g.label h.label =
        g.central + h.central + pairing
          (g.label.1 + quadraticPolarMap F n Q g.label.2, g.label.2)
          (h.label.1 + quadraticPolarMap F n Q h.label.2, h.label.2)
      simp only [pairing, add_dotProduct, dot_quadraticPolarMap]
      rw [QuadraticMap.associated_isSymm F Q g.label.2 h.label.2]
      ring

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem heisenbergWeyl_apply (h : LocalHeisenberg F n) :
    heisenbergWeyl F n h = ⟨(h.label.2, -h.label.1), h.central⟩ := rfl

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
@[simp] theorem heisenbergLinearChange_apply (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (h : LocalHeisenberg F n) :
    heisenbergLinearChange F n e h =
      ⟨(linearTranspose F n e h.label.1, e.symm h.label.2), h.central⟩ := rfl

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  [FiniteDimensional ℚ_[2] F] in
@[simp] theorem heisenbergQuadraticShear_apply (Q : QuadraticForm F (Fin n → F))
    (h : LocalHeisenberg F n) :
    heisenbergQuadraticShear F n Q h =
      ⟨(h.label.1 + quadraticPolarMap F n Q h.label.2, h.label.2), h.central⟩ := rfl

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
theorem localSchrodinger_eq_modulate_translate (h : LocalHeisenberg F n)
    (f : SchwartzBruhat (Fin n → F)) :
    localSchrodinger F n ψ hψ h f =
      (ψ (h.central - dotProduct h.label.1 h.label.2) : ℂ) •
        schwartzModulate F n ψ hψ h.label.1 (schwartzTranslate F n (-h.label.2) f) := by
  apply Subtype.ext
  ext z
  rw [localSchrodinger_apply]
  change (ψ (h.central + 2 * dotProduct h.label.1 z - dotProduct h.label.1 h.label.2) : ℂ) *
      f.val (z - h.label.2) = (ψ (h.central - dotProduct h.label.1 h.label.2) : ℂ) *
      ((ψ (2 * dotProduct z h.label.1) : ℂ) * f.val (z + -h.label.2))
  rw [dotProduct_comm z h.label.1]
  rw [← mul_assoc, ← Units.val_mul, ← ψ.map_add_eq_mul]
  congr 3 <;> ring

/-- Fourier implements the Weyl rotation with the signs dictated by (2.1). -/
theorem localFourier_schrodinger (h : LocalHeisenberg F n)
    (f : SchwartzBruhat (Fin n → F)) :
    localFourierOperator F n ψ hψ μ (localSchrodinger F n ψ hψ h f) =
      localSchrodinger F n ψ hψ (heisenbergWeyl F n h)
        (localFourierOperator F n ψ hψ μ f) := by
  rw [localSchrodinger_eq_modulate_translate, map_smul,
    localFourierOperator_modulate, localFourierOperator_translate]
  apply Subtype.ext
  ext z
  change (ψ (h.central - dotProduct h.label.1 h.label.2) : ℂ) *
      ((ψ (2 * dotProduct (z + h.label.1) (- -h.label.2)) : ℂ) *
        (localFourierOperator F n ψ hψ μ f).val (z + h.label.1)) = _
  rw [localSchrodinger_apply, ← mul_assoc, ← Units.val_mul, ← ψ.map_add_eq_mul]
  simp only [heisenbergWeyl_apply, neg_neg, sub_neg_eq_add, add_dotProduct, dotProduct_neg]
  congr 3
  rw [dotProduct_comm z h.label.2, dotProduct_comm h.label.2 h.label.1]
  ring

/-- A linear pullback implements the inverse-transpose symplectic label change. -/
theorem linearChange_schrodinger (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (h : LocalHeisenberg F n) (f : SchwartzBruhat (Fin n → F)) :
    linearChange F n e (localSchrodinger F n ψ hψ h f) =
      localSchrodinger F n ψ hψ (heisenbergLinearChange F n e h) (linearChange F n e f) := by
  apply Subtype.ext
  ext z
  simp only [linearChange_apply, localSchrodinger_apply, heisenbergLinearChange_apply,
    map_sub, LinearEquiv.apply_symm_apply]
  rw [dot_linearTranspose_left, dot_linearTranspose_left, LinearEquiv.apply_symm_apply]
  ring

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
/-- Quadratic phases implement a shear for every quadratic form, including degenerate ones. -/
theorem quadraticPhase_schrodinger (Q : QuadraticForm F (Fin n → F))
    (h : LocalHeisenberg F n) (f : SchwartzBruhat (Fin n → F)) :
    quadraticPhase F n ψ hψ Q (localSchrodinger F n ψ hψ h f) =
      localSchrodinger F n ψ hψ (heisenbergQuadraticShear F n Q h)
        (quadraticPhase F n ψ hψ Q f) := by
  apply Subtype.ext
  ext z
  simp only [quadraticPhase_apply, localSchrodinger_apply, heisenbergQuadraticShear_apply]
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul,
    ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
  congr 3
  rw [add_dotProduct, add_dotProduct, quadraticForm_sub_polar,
    dot_quadraticPolarMap F n Q h.label.2 h.label.2,
    QuadraticMap.associated_eq_self_apply]
  ring

/-- The Fourier intertwining relation extends to every L² class. -/
theorem localFourierL2_schrodinger (h : LocalHeisenberg F n) (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (localSchrodingerL2 F n ψ hψ h u) =
      localSchrodingerL2 F n ψ hψ (heisenbergWeyl F n h) (localFourierL2 F n ψ hψ u) := by
  exact congrFun (localL2_ext F n
    (T := fun u => localFourierL2 F n ψ hψ (localSchrodingerL2 F n ψ hψ h u))
    (S := fun u => localSchrodingerL2 F n ψ hψ (heisenbergWeyl F n h) (localFourierL2 F n ψ hψ u))
    (by fun_prop) (by fun_prop) (fun f => by
    simp only [localFourierL2_apply_test, localSchrodingerL2_apply_test,
      localFourier_schrodinger])) u

/-- The normalized linear-change intertwining relation on all of L². -/
theorem linearChangeL2_schrodinger (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (h : LocalHeisenberg F n) (u : LocalL2 F n) :
    linearChangeL2 F n e (localSchrodingerL2 F n ψ hψ h u) =
      localSchrodingerL2 F n ψ hψ (heisenbergLinearChange F n e h) (linearChangeL2 F n e u) := by
  exact congrFun (localL2_ext F n
    (T := fun u => linearChangeL2 F n e (localSchrodingerL2 F n ψ hψ h u))
    (S := fun u => localSchrodingerL2 F n ψ hψ (heisenbergLinearChange F n e h) (linearChangeL2 F n e u))
    (by fun_prop) (by fun_prop) (fun f => by
    simp only [linearChangeL2_apply_test, localSchrodingerL2_apply_test,
      linearChange_schrodinger])) u

/-- The quadratic-shear intertwining relation on all of L². -/
theorem quadraticPhaseL2_schrodinger (Q : QuadraticForm F (Fin n → F))
    (h : LocalHeisenberg F n) (u : LocalL2 F n) :
    quadraticPhaseL2 F n ψ hψ Q (localSchrodingerL2 F n ψ hψ h u) =
      localSchrodingerL2 F n ψ hψ (heisenbergQuadraticShear F n Q h)
        (quadraticPhaseL2 F n ψ hψ Q u) := by
  exact congrFun (localL2_ext F n
    (T := fun u => quadraticPhaseL2 F n ψ hψ Q (localSchrodingerL2 F n ψ hψ h u))
    (S := fun u => localSchrodingerL2 F n ψ hψ (heisenbergQuadraticShear F n Q h)
      (quadraticPhaseL2 F n ψ hψ Q u))
    (by fun_prop) (by fun_prop) (fun f => by
    simp only [quadraticPhaseL2_apply_test, localSchrodingerL2_apply_test,
      quadraticPhase_schrodinger])) u

/-- On every L² input the original Schrödinger formula holds almost everywhere. -/
theorem localSchrodingerL2_coeFn (h : LocalHeisenberg F n) (u : LocalL2 F n) :
    (localSchrodingerL2 F n ψ hψ h u : (Fin n → F) → ℂ) =ᵐ[μ]
      fun z => (ψ (h.central + 2 * dotProduct h.label.1 z - dotProduct h.label.1 h.label.2) : ℂ) *
        u (z - h.label.2) := by
  let m : (Fin n → F) → ℂ := fun z =>
    (ψ (h.central + 2 * dotProduct h.label.1 z - dotProduct h.label.1 h.label.2) : ℂ)
  have hm : MeasureTheory.MemLp m ⊤ μ := MeasureTheory.memLp_top_of_bound
    (((polynomialPhase F n ψ hψ
      (fun z => h.central + 2 * dotProduct h.label.1 z - dotProduct h.label.1 h.label.2)
      (by unfold dotProduct; fun_prop)).map (fun c : ℂˣ => (c : ℂ))).continuous.aestronglyMeasurable)
    1 (Filter.Eventually.of_forall (fun z =>
      (norm_character_of_hasConductorFour F ψ hψ _).le))
  have hp := MeasureTheory.measurePreserving_sub_right μ h.label.2
  let P : LocalL2 F n →ₗᵢ[ℂ] LocalL2 F n :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (fun z => z - h.label.2) hp
  let M : LocalL2 F n →L[ℂ] LocalL2 F n :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hm.toLp m)
  let T := M.comp P.toContinuousLinearMap
  have hT (v : LocalL2 F n) : (T v : (Fin n → F) → ℂ) =ᵐ[μ]
      fun z => m z * v (z - h.label.2) := by
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp m) (P v),
      hm.coeFn_toLp, MeasureTheory.Lp.coeFn_compMeasurePreserving v hp] with z hz hmz hpz
    change (P v : (Fin n → F) → ℂ) z = v (z - h.label.2) at hpz
    exact hz.trans (by rw [hmz, hpz]; rfl)
  have heq : (localSchrodingerL2 F n ψ hψ h : LocalL2 F n → LocalL2 F n) = T := by
    apply localL2_ext F n (localSchrodingerL2 F n ψ hψ h).continuous T.continuous
    intro f
    rw [localSchrodingerL2_apply_test]
    apply MeasureTheory.Lp.ext
    filter_upwards [schwartzToL2_coeFn μ (localSchrodinger F n ψ hψ h f),
      hT (schwartzToL2 μ f), hp.quasiMeasurePreserving.ae (schwartzToL2_coeFn μ f)] with z hf ht hz
    rw [hf, ht, hz, localSchrodinger_apply]
  rw [congrFun heq u]
  exact hT u

/-- The central character is unchanged by Hilbert-space completion. -/
theorem localSchrodingerL2_center (t : F) (u : LocalL2 F n) :
    localSchrodingerL2 F n ψ hψ (BilinearExtension.ofCenter t) u = (ψ t : ℂ) • u := by
  exact congrFun (localL2_ext F n
    (T := localSchrodingerL2 F n ψ hψ (BilinearExtension.ofCenter t))
    (S := fun u => (ψ t : ℂ) • u) (by fun_prop) (by fun_prop) (fun f => by
      simp only [localSchrodingerL2_apply_test, localSchrodinger_center, map_smul])) u

end

/-! ## The local group topology and smoothness of the test-function representation -/

section
variable (F : Type*) [CommRing F] (n : ℕ)

/-- Coordinates identify the local Heisenberg group with `W×F` as a space. -/
def localHeisenbergCoordinates : LocalHeisenberg F n ≃ W F n × F where
  toFun h := (h.label, h.central)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [TopologicalSpace F]

instance : TopologicalSpace (LocalHeisenberg F n) :=
  TopologicalSpace.induced (localHeisenbergCoordinates F n) inferInstance

/-- The topology is exactly the product topology in the original coordinates. -/
def localHeisenbergHomeomorph : LocalHeisenberg F n ≃ₜ W F n × F :=
  (localHeisenbergCoordinates F n).toHomeomorphOfIsInducing ⟨rfl⟩

@[fun_prop] theorem continuous_localHeisenberg_label :
    Continuous (fun h : LocalHeisenberg F n => h.label) :=
  continuous_fst.comp (localHeisenbergHomeomorph F n).continuous

@[fun_prop] theorem continuous_localHeisenberg_central :
    Continuous (fun h : LocalHeisenberg F n => h.central) :=
  continuous_snd.comp (localHeisenbergHomeomorph F n).continuous

instance [T2Space F] : T2Space (LocalHeisenberg F n) :=
  (localHeisenbergHomeomorph F n).symm.t2Space

instance [LocallyCompactSpace F] : LocallyCompactSpace (LocalHeisenberg F n) :=
  (localHeisenbergHomeomorph F n).locallyCompactSpace_iff.mpr inferInstance

instance [TotallyDisconnectedSpace F] : TotallyDisconnectedSpace (LocalHeisenberg F n) :=
  (localHeisenbergHomeomorph F n).symm.totallyDisconnectedSpace

instance [IsTopologicalRing F] : IsTopologicalGroup (LocalHeisenberg F n) where
  continuous_mul := by
    apply (localHeisenbergHomeomorph F n).isInducing.continuous_iff.mpr
    change Continuous (fun p : LocalHeisenberg F n × LocalHeisenberg F n =>
      (p.1.label + p.2.label, p.1.central + p.2.central + pairing p.1.label p.2.label))
    unfold pairing dotProduct
    fun_prop
  continuous_inv := by
    apply (localHeisenbergHomeomorph F n).isInducing.continuous_iff.mpr
    change Continuous (fun h : LocalHeisenberg F n => (-h.label, -h.central + pairing h.label h.label))
    simp only [pairing_self, add_zero]
    fun_prop

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

set_option maxHeartbeats 800000 in
/-- Every test vector has a locally constant orbit map for the actual local group topology. -/
theorem localSchrodinger_isLocallyConstant (f : SchwartzBruhat (Fin n → F)) :
    IsLocallyConstant (fun h : LocalHeisenberg F n => localSchrodinger F n ψ hψ h f) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro h₀
  obtain ⟨U, hU, h0, hperiod⟩ := schwartz_exists_open_periods f
  let g := schwartzTranslate F n (-h₀.label.2) f
  let phase : (Fin n → F) × LocalHeisenberg F n → ℂˣ := fun p =>
    ψ (p.2.central + 2 * dotProduct p.2.label.1 p.1 - dotProduct p.2.label.1 p.2.label.2)
  have hphase : IsLocallyConstant phase :=
    (smoothCharacter_of_hasConductorFour F ψ hψ).comp_continuous (by
      unfold dotProduct
      fun_prop)
  have heq : IsLocallyConstant (fun p : (Fin n → F) × LocalHeisenberg F n =>
      phase p / phase (p.1, h₀)) := hphase.div
    (hphase.comp_continuous (by fun_prop))
  have ho : IsOpen {p : (Fin n → F) × LocalHeisenberg F n | phase p = phase (p.1, h₀)} := by
    simpa only [div_eq_one] using heq.isOpen_fiber 1
  obtain ⟨A, B, _, hB, hA, hh₀, hAB⟩ := generalized_tube_lemma g.property
    (isCompact_singleton (x := h₀)) ho (by rintro ⟨z, h⟩ ⟨_, rfl⟩; rfl)
  let V := B ∩ (fun h : LocalHeisenberg F n => h₀.label.2 - h.label.2) ⁻¹' U
  refine ⟨V, hB.inter (hU.preimage (by fun_prop)), ?_, ?_⟩
  · exact ⟨hh₀ (Set.mem_singleton _), by simpa using h0⟩
  · rintro h ⟨hh, hU'⟩
    apply Subtype.ext
    ext z
    simp only [localSchrodinger_apply]
    have htrans : f.val (z - h.label.2) = f.val (z - h₀.label.2) := by
      have hp := hperiod (h₀.label.2 - h.label.2) hU' (z - h₀.label.2)
      convert hp using 1
      congr 1
      abel
    rw [htrans]
    by_cases hz : z ∈ tsupport g.val
    · have hp := hAB (show (z, h) ∈ A ×ˢ B from ⟨hA hz, hh⟩)
      exact congrArg (fun c : ℂˣ => (c : ℂ) * f.val (z - h₀.label.2)) hp
    · have hg := image_eq_zero_of_notMem_tsupport hz
      change f.val (z + -h₀.label.2) = 0 at hg
      simp only [← sub_eq_add_neg] at hg
      rw [hg, mul_zero, mul_zero]

/-- Smoothness in the sense fixed in §1.3: every test vector has an open stabilizer. -/
theorem localSchrodingerRepresentation_smooth :
    SmoothRepresentation (localSchrodingerRepresentation F n ψ hψ) := by
  intro f
  exact (localSchrodinger_isLocallyConstant F n ψ hψ f).isOpen_fiber f

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- The completed unitary representation is strongly continuous. Smoothness is asserted
above for test vectors, not for every vector of the Hilbert completion. -/
theorem localSchrodingerL2_stronglyContinuous (u : LocalL2 F n) :
    Continuous (fun h : LocalHeisenberg F n => localSchrodingerL2 F n ψ hψ h u) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f, hf⟩ := (schwartzToL2_denseRange (latticeFourierHaar F n)).exists_dist_lt u
    (half_pos hε)
  have ho := (localSchrodinger_isLocallyConstant F n ψ hψ f).isOpen_fiber
    (localSchrodinger F n ψ hψ h f)
  filter_upwards [ho.mem_nhds rfl] with g hg
  have he : localSchrodingerL2 F n ψ hψ g (schwartzToL2 (latticeFourierHaar F n) f) =
      localSchrodingerL2 F n ψ hψ h (schwartzToL2 (latticeFourierHaar F n) f) := by
    simp only [localSchrodingerL2_apply_test, hg]
  calc
    _ ≤ dist (localSchrodingerL2 F n ψ hψ g u)
        (localSchrodingerL2 F n ψ hψ g (schwartzToL2 (latticeFourierHaar F n) f)) +
        dist (localSchrodingerL2 F n ψ hψ g (schwartzToL2 (latticeFourierHaar F n) f))
          (localSchrodingerL2 F n ψ hψ h u) := dist_triangle _ _ _
    _ = 2 * dist u (schwartzToL2 (latticeFourierHaar F n) f) := by
      rw [(localSchrodingerL2 F n ψ hψ g).dist_map, he,
        (localSchrodingerL2 F n ψ hψ h).dist_map, dist_comm]
      ring
    _ < ε := by linarith

end
end Char2Theta.Dyadic

/-!
## The full symplectic action on the local Heisenberg group (§1.3)

The existing matrix group acts by `(v,t) ↦ (gv,t)`. The three concrete label
changes above are identified with elements of this group. This does not choose
intertwiners for arbitrary symplectic elements or construct a metaplectic cover.
-/

namespace Char2Theta.Dyadic
noncomputable section

variable (O : Type*) [CommRing O] (n : ℕ)

/-- The linear equivalence associated to a symplectic matrix in the original coordinates. -/
def symplecticLinearEquiv (g : K O n) : W O n ≃ₗ[O] W O n where
  __ := symplecticAction O n g
  invFun := symplecticAction O n g⁻¹
  left_inv v := by
    have h : symplecticAction O n g⁻¹ * symplecticAction O n g = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    exact LinearMap.congr_fun h v
  right_inv v := by
    have h : symplecticAction O n g * symplecticAction O n g⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    exact LinearMap.congr_fun h v

/-- The full symplectic group acts by automorphisms fixing the central coordinate subgroup. -/
def heisenbergSymplecticAction : K O n →* MulAut (LocalHeisenberg O n) where
  toFun g :=
    { toFun := fun h ↦ ⟨symplecticLinearEquiv O n g h.label, h.central⟩
      invFun := fun h ↦ ⟨(symplecticLinearEquiv O n g).symm h.label, h.central⟩
      left_inv h := by ext <;> simp
      right_inv h := by ext <;> simp
      map_mul' a b := by
        apply BilinearExtension.ext
        · exact map_add (symplecticLinearEquiv O n g) a.label b.label
        · change a.central + b.central + pairing a.label b.label =
            a.central + b.central + pairing (symplecticAction O n g a.label)
              (symplecticAction O n g b.label)
          rw [symplecticAction_preserves_pairing] }
  map_one' := by
    apply MulEquiv.ext
    intro h
    apply BilinearExtension.ext
    · exact LinearMap.congr_fun (map_one (symplecticAction O n)) h.label
    · rfl
  map_mul' g k := by
    apply MulEquiv.ext
    intro h
    apply BilinearExtension.ext
    · exact LinearMap.congr_fun (map_mul (symplecticAction O n) g k) h.label
    · rfl

@[simp] theorem heisenbergSymplecticAction_apply (g : K O n) (h : LocalHeisenberg O n) :
    heisenbergSymplecticAction O n g h = ⟨symplecticAction O n g h.label, h.central⟩ := by
  rfl

@[simp] theorem heisenbergSymplecticAction_center (g : K O n) (t : O) :
    heisenbergSymplecticAction O n g (BilinearExtension.ofCenter t) =
      BilinearExtension.ofCenter t := by
  simp [heisenbergSymplecticAction_apply, BilinearExtension.ofCenter]

/-- When `2` is nonzero and there are no zero divisors, the center has zero label. -/
theorem localHeisenberg_mem_center_iff [NoZeroDivisors O] [NeZero (2 : O)]
    (h : LocalHeisenberg O n) :
    h ∈ Subgroup.center (LocalHeisenberg O n) ↔ h.label = 0 := by
  constructor
  · intro hc
    have hp (v : W O n) : pairing h.label v = 0 := by
      have hh : Commute h (⟨v, 0⟩ : LocalHeisenberg O n) :=
        (Subgroup.mem_center_iff.mp hc _).symm
      have he : pairing h.label v = pairing v h.label :=
        (BilinearExtension.commute_iff _ _).mp hh
      rw [pairing_skew v h.label] at he
      have hm : (2 : O) * pairing h.label v = 0 := by
        calc
          _ = pairing h.label v - (-pairing h.label v) := by ring
          _ = 0 := sub_eq_zero.mpr he
      exact (mul_eq_zero.mp hm).resolve_left (NeZero.ne (2 : O))
    apply Prod.ext
    · apply dotProduct_eq_zero
      intro w
      simpa [pairing] using hp (0, w)
    · apply dotProduct_eq_zero
      intro w
      simpa [pairing, dotProduct_comm] using hp (w, 0)
  · intro hh
    have he : h = BilinearExtension.ofCenter h.central := by
      apply BilinearExtension.ext
      · exact hh
      · rfl
    rw [he, Subgroup.mem_center_iff]
    intro g
    exact (BilinearExtension.ofCenter_commute _ _).eq.symm

/-- Under the same hypotheses (in particular over the local field), the whole center is fixed. -/
theorem heisenbergSymplecticAction_fix_center [NoZeroDivisors O] [NeZero (2 : O)]
    (g : K O n) (h : LocalHeisenberg O n)
    (hh : h ∈ Subgroup.center (LocalHeisenberg O n)) :
    heisenbergSymplecticAction O n g h = h := by
  have hz := (localHeisenberg_mem_center_iff O n h).mp hh
  apply BilinearExtension.ext
  · simp only [heisenbergSymplecticAction_apply, hz, map_zero]
  · rfl

/-- No nonidentity symplectic matrix acts trivially on the local Heisenberg group. -/
theorem heisenbergSymplecticAction_injective :
    Function.Injective (heisenbergSymplecticAction O n) := by
  intro g k h
  have hl : symplecticAction O n g = symplecticAction O n k := by
    apply LinearMap.ext
    intro v
    exact congrArg (fun a : MulAut (LocalHeisenberg O n) ↦ (a ⟨v, 0⟩).label) h
  apply Subtype.ext
  simpa only [symplecticAction_matrix] using
    congrArg (LinearMap.toMatrix (symplecticBasis O n) (symplecticBasis O n)) hl

/-- Convert a pairing-preserving linear map to the existing matrix group. -/
def symplecticOfLinear (l : Module.End O (W O n))
    (hl : ∀ v w, pairing (l v) (l w) = pairing v w) : K O n :=
  ⟨LinearMap.toMatrix (symplecticBasis O n) (symplecticBasis O n) l,
    (preserves_pairing_iff_matrix l).mp hl⟩

@[simp] theorem symplecticAction_ofLinear (l : Module.End O (W O n))
    (hl : ∀ v w, pairing (l v) (l w) = pairing v w) :
    symplecticAction O n (symplecticOfLinear O n l hl) = l := by
  exact (LinearMap.toMatrixAlgEquiv (symplecticBasis O n)).symm_apply_apply l

/-- The Weyl matrix for the positive Fourier kernel: `(x,y) ↦ (y,-x)`. -/
def symplecticWeyl : K O n :=
  symplecticOfLinear O n
    { toFun := fun v ↦ (v.2, -v.1)
      map_add' := by intros; ext <;> simp [add_comm]
      map_smul' := by intros; ext <;> simp }
    (by
      intro v w
      change pairing (v.2, -v.1) (w.2, -w.1) = pairing v w
      simp only [pairing, dotProduct_neg]
      rw [dotProduct_comm v.2 w.1, dotProduct_comm w.2 v.1]
      ring)

@[simp] theorem symplecticWeyl_action (v : W O n) :
    symplecticAction O n (symplecticWeyl O n) v = (v.2, -v.1) := by
  simp [symplecticWeyl]

end

section
variable (F : Type*) [NormedField F] (n : ℕ)

/-- The whole action is jointly continuous for the matrix and coordinate topologies. -/
theorem continuous_heisenbergSymplecticAction :
    Continuous (fun p : K F n × LocalHeisenberg F n ↦
      heisenbergSymplecticAction F n p.1 p.2) := by
  classical
  apply (localHeisenbergHomeomorph F n).isInducing.continuous_iff.mpr
  change Continuous (fun p : K F n × LocalHeisenberg F n ↦
    (symplecticAction F n p.1 p.2.label, p.2.central))
  refine Continuous.prodMk ?_ ((continuous_localHeisenberg_central F n).comp continuous_snd)
  change Continuous (fun p : K F n × LocalHeisenberg F n ↦
    Matrix.toLinAlgEquiv (symplecticBasis F n) p.1.val p.2.label)
  simp_rw [Matrix.toLinAlgEquiv_apply, Matrix.mulVec, dotProduct]
  have hb (i : Fin n ⊕ Fin n) :
      Continuous (fun v : W F n ↦ (symplecticBasis F n).repr v i) := by
    cases i with
    | inl i =>
      change Continuous (fun v : W F n ↦ v.1 i)
      fun_prop
    | inr i =>
      change Continuous (fun v : W F n ↦ v.2 i)
      fun_prop
  apply continuous_finsetSum
  intro i _
  apply Continuous.fun_smul _ continuous_const
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst))).fun_mul
      ((hb j).comp ((continuous_localHeisenberg_label F n).comp continuous_snd))

/-- The general symplectic action recovers the previously constructed Weyl automorphism. -/
theorem heisenbergSymplecticAction_weyl :
    heisenbergSymplecticAction F n (symplecticWeyl F n) = heisenbergWeyl F n := by
  ext h : 1
  simp [heisenbergSymplecticAction_apply]

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] (n : ℕ)

/-- The symplectic matrix attached to normalized linear pullback. -/
def symplecticLinearChange (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) : K F n :=
  symplecticOfLinear F n
    ((linearTranspose F n e).toLinearMap.prodMap e.symm.toLinearMap)
    (by
      intro v w
      simp only [LinearMap.prodMap_apply, pairing, dot_linearTranspose_left,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])

/-- The upper symplectic shear attached to any quadratic form, including degenerate forms. -/
def symplecticQuadraticShear (Q : QuadraticForm F (Fin n → F)) : K F n :=
  symplecticOfLinear F n
    { toFun := fun v ↦ (v.1 + quadraticPolarMap F n Q v.2, v.2)
      map_add' := by intros; ext <;> simp; ring
      map_smul' := by intros; ext <;> simp [smul_add] }
    (by
      intro v w
      change pairing (v.1 + quadraticPolarMap F n Q v.2, v.2)
        (w.1 + quadraticPolarMap F n Q w.2, w.2) = pairing v w
      simp only [pairing, add_dotProduct, dot_quadraticPolarMap]
      rw [QuadraticMap.associated_isSymm F Q v.2 w.2]
      ring)

omit [NormedAlgebra ℚ_[2] F] in
@[simp] theorem symplecticLinearChange_action
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (v : W F n) :
    symplecticAction F n (symplecticLinearChange F n e) v =
      (linearTranspose F n e v.1, e.symm v.2) := by
  simp [symplecticLinearChange]

@[simp] theorem symplecticQuadraticShear_action (Q : QuadraticForm F (Fin n → F))
    (v : W F n) :
    symplecticAction F n (symplecticQuadraticShear F n Q) v =
      (v.1 + quadraticPolarMap F n Q v.2, v.2) := by
  simp [symplecticQuadraticShear]

omit [NormedAlgebra ℚ_[2] F] in
/-- The general action recovers the linear-change Heisenberg automorphism. -/
theorem heisenbergSymplecticAction_linearChange
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    heisenbergSymplecticAction F n (symplecticLinearChange F n e) =
      heisenbergLinearChange F n e := by
  ext h : 1
  simp [heisenbergSymplecticAction_apply]

/-- The general action recovers the quadratic-shear Heisenberg automorphism. -/
theorem heisenbergSymplecticAction_quadraticShear (Q : QuadraticForm F (Fin n → F)) :
    heisenbergSymplecticAction F n (symplecticQuadraticShear F n Q) =
      heisenbergQuadraticShear F n Q := by
  ext h : 1
  simp [heisenbergSymplecticAction_apply]

omit [NormedAlgebra ℚ_[2] F] in
/-- Pullbacks reverse composition, and so do their symplectic matrices. -/
theorem symplecticLinearChange_trans (e a : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    symplecticLinearChange F n (e.trans a) =
      symplecticLinearChange F n e * symplecticLinearChange F n a := by
  apply heisenbergSymplecticAction_injective F n
  ext h : 1
  simp only [map_mul, MulAut.mul_apply, heisenbergSymplecticAction_apply,
    symplecticLinearChange_action]
  apply BilinearExtension.ext
  · apply Prod.ext
    · apply dotProduct_eq
      intro z
      simp only [dot_linearTranspose_left, LinearEquiv.trans_apply]
    · rfl
  · rfl

/-- Addition of quadratic forms gives multiplication of the corresponding symplectic shears. -/
theorem symplecticQuadraticShear_add (Q Q' : QuadraticForm F (Fin n → F)) :
    symplecticQuadraticShear F n (Q + Q') =
      symplecticQuadraticShear F n Q * symplecticQuadraticShear F n Q' := by
  apply heisenbergSymplecticAction_injective F n
  ext h : 1
  simp only [map_mul, MulAut.mul_apply, heisenbergSymplecticAction_apply,
    symplecticQuadraticShear_action]
  apply BilinearExtension.ext
  · apply Prod.ext
    · simp [quadraticPolarMap]
      abel
    · rfl
  · rfl

variable [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Fourier covariance now uses the single full symplectic action. -/
theorem localFourierL2_symplectic_covariance (h : LocalHeisenberg F n) (u : LocalL2 F n) :
    localFourierL2 F n ψ hψ (localSchrodingerL2 F n ψ hψ h u) =
      localSchrodingerL2 F n ψ hψ
        (heisenbergSymplecticAction F n (symplecticWeyl F n) h)
        (localFourierL2 F n ψ hψ u) := by
  simpa only [heisenbergSymplecticAction_weyl] using
    localFourierL2_schrodinger F n ψ hψ h u

/-- Normalized pullback covariance under its actual symplectic matrix. -/
theorem linearChangeL2_symplectic_covariance (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (h : LocalHeisenberg F n) (u : LocalL2 F n) :
    linearChangeL2 F n e (localSchrodingerL2 F n ψ hψ h u) =
      localSchrodingerL2 F n ψ hψ
        (heisenbergSymplecticAction F n (symplecticLinearChange F n e) h)
        (linearChangeL2 F n e u) := by
  simpa only [heisenbergSymplecticAction_linearChange] using
    linearChangeL2_schrodinger F n ψ hψ e h u

/-- Quadratic phase covariance under its actual symplectic matrix. -/
theorem quadraticPhaseL2_symplectic_covariance (Q : QuadraticForm F (Fin n → F))
    (h : LocalHeisenberg F n) (u : LocalL2 F n) :
    quadraticPhaseL2 F n ψ hψ Q (localSchrodingerL2 F n ψ hψ h u) =
      localSchrodingerL2 F n ψ hψ
        (heisenbergSymplecticAction F n (symplecticQuadraticShear F n Q) h)
        (quadraticPhaseL2 F n ψ hψ Q u) := by
  simpa only [heisenbergSymplecticAction_quadraticShear] using
    quadraticPhaseL2_schrodinger F n ψ hψ Q h u

end
end Char2Theta.Dyadic

/-!
## Intertwining pairs and root words toward the metaplectic cover

Pairs consist of an actual symplectic matrix and a unitary Schrödinger intertwiner.
Their derived subgroup is the candidate in the derived-group construction of the
metaplectic group. No assertion here identifies its kernel with `{±1}` or proves
surjectivity onto the whole symplectic group. Upper and lower quadratic lifts are
constructed inside this derived subgroup, and the standard Weyl root word has its
Gaussian scalar determined without choosing a square root or discarding a phase.
-/

namespace Char2Theta.Dyadic
noncomputable section
open scoped commutatorElement

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

local notation "U" => unitary (LocalL2 F n →L[ℂ] LocalL2 F n)
local notation "ρ" => localSchrodingerL2Unitary F n ψ hψ
local notation "α" => heisenbergSymplecticAction F n

/-- Concrete covariant pairs; the scalar kernel has not yet been reduced to two elements. -/
def localIntertwinerGroup : Subgroup (K F n × U) where
  carrier := {a | ∀ h, a.2 * ρ h = ρ (α a.1 h) * a.2}
  one_mem' := by intro h; simp
  mul_mem' := by
    intro a b ha hb h
    change (a.2 * b.2) * ρ h = ρ (α (a.1 * b.1) h) * (a.2 * b.2)
    rw [mul_assoc, hb, ← mul_assoc, ha]
    simp [mul_assoc]
  inv_mem' := by
    intro a ha h
    have he := ha (α a.1⁻¹ h)
    simp only [map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply] at he
    change a.2⁻¹ * ρ h = ρ (α a.1⁻¹ h) * a.2⁻¹
    have := congrArg (fun u : U ↦ a.2⁻¹ * u * a.2⁻¹) he
    simpa [mul_assoc] using this.symm

/-- The actual group of unitary intertwining pairs. -/
abbrev LocalIntertwiner := localIntertwinerGroup F n ψ hψ

/-- Projection to the original symplectic matrix group; no surjectivity is assumed. -/
def localIntertwinerProjection : LocalIntertwiner F n ψ hψ →* K F n :=
  (MonoidHom.fst _ _).comp (localIntertwinerGroup F n ψ hψ).subtype

/-- The operator representation is the second projection into mathlib's unitary group. -/
def localIntertwinerOperator : LocalIntertwiner F n ψ hψ →* U :=
  (MonoidHom.snd _ _).comp (localIntertwinerGroup F n ψ hψ).subtype

/-- The covariance equation holds for every element of the group and every L² vector. -/
theorem localIntertwiner_covariance (a : LocalIntertwiner F n ψ hψ)
    (h : LocalHeisenberg F n) (u : LocalL2 F n) :
    (localIntertwinerOperator F n ψ hψ a : LocalL2 F n →L[ℂ] LocalL2 F n)
        (localSchrodingerL2 F n ψ hψ h u) =
      localSchrodingerL2 F n ψ hψ (α (localIntertwinerProjection F n ψ hψ a) h)
        ((localIntertwinerOperator F n ψ hψ a : LocalL2 F n →L[ℂ] LocalL2 F n) u) := by
  exact congrArg (fun b : U ↦ (b : LocalL2 F n →L[ℂ] LocalL2 F n) u) (a.property h)

/-- Fourier itself gives an intertwining pair, before normalization by the root word. -/
def localIntertwinerFourier : LocalIntertwiner F n ψ hψ :=
  ⟨(symplecticWeyl F n, localFourierL2Unitary F n ψ hψ), by
    intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact localFourierL2_symplectic_covariance F n ψ hψ h⟩

/-- A normalized linear pullback gives an intertwining pair; it is not a chosen torus lift. -/
def localIntertwinerLinearChange (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    LocalIntertwiner F n ψ hψ :=
  ⟨(symplecticLinearChange F n e, linearChangeL2Unitary F n e), by
    intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact linearChangeL2_symplectic_covariance F n ψ hψ e h⟩

/-- The unipotent lift with exactly the phase `ψ(Q(x))`, for arbitrary quadratic forms. -/
def localIntertwinerUpper (Q : QuadraticForm F (Fin n → F)) : LocalIntertwiner F n ψ hψ :=
  ⟨(symplecticQuadraticShear F n Q, quadraticPhaseL2Unitary F n ψ hψ Q), by
    intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact quadraticPhaseL2_symplectic_covariance F n ψ hψ Q h⟩

@[simp] theorem localIntertwinerUpper_zero : localIntertwinerUpper F n ψ hψ 0 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply heisenbergSymplecticAction_injective F n
    ext h : 1
    simp [localIntertwinerUpper, quadraticPolarMap]
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact quadraticPhaseL2_zero F n ψ hψ

theorem localIntertwinerUpper_add (Q R : QuadraticForm F (Fin n → F)) :
    localIntertwinerUpper F n ψ hψ (Q + R) =
      localIntertwinerUpper F n ψ hψ Q * localIntertwinerUpper F n ψ hψ R := by
  apply Subtype.ext
  apply Prod.ext
  · exact symplecticQuadraticShear_add F n Q R
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact quadraticPhaseL2_add F n ψ hψ Q R

@[simp] theorem localIntertwinerUpper_neg (Q : QuadraticForm F (Fin n → F)) :
    localIntertwinerUpper F n ψ hψ (-Q) = (localIntertwinerUpper F n ψ hψ Q)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← localIntertwinerUpper_add, neg_add_cancel, localIntertwinerUpper_zero]

/-- Negative-root convention: the projection acts by `(x,y) ↦ (x,y-B_Q x)`. -/
def localIntertwinerLower (Q : QuadraticForm F (Fin n → F)) : LocalIntertwiner F n ψ hψ :=
  (localIntertwinerFourier F n ψ hψ)⁻¹ * localIntertwinerUpper F n ψ hψ Q *
    localIntertwinerFourier F n ψ hψ

theorem localIntertwinerLower_add (Q R : QuadraticForm F (Fin n → F)) :
    localIntertwinerLower F n ψ hψ (Q + R) =
      localIntertwinerLower F n ψ hψ Q * localIntertwinerLower F n ψ hψ R := by
  simp only [localIntertwinerLower, localIntertwinerUpper_add]
  group

/-- All unit-modulus scalars occur in the ambient intertwining group. -/
def localIntertwinerScalar : unitary ℂ →* LocalIntertwiner F n ψ hψ where
  toFun c := ⟨(1, Unitary.linearIsometryEquiv.symm
    (c • LinearIsometryEquiv.refl ℂ (LocalL2 F n))), by
    intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    change (c : ℂ) • localSchrodingerL2 F n ψ hψ h u =
      localSchrodingerL2 F n ψ hψ (α 1 h) ((c : ℂ) • u)
    simp⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro u
      change (1 : ℂ) • u = u
      exact one_smul _ _
  map_mul' c d := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro u
      change ((c : ℂ) * (d : ℂ)) • u = (c : ℂ) • ((d : ℂ) • u)
      exact mul_smul _ _ _

@[simp] theorem localIntertwinerScalar_projection (c : unitary ℂ) :
    localIntertwinerProjection F n ψ hψ (localIntertwinerScalar F n ψ hψ c) = 1 := by
  rfl

theorem localIntertwinerScalar_injective : Function.Injective (localIntertwinerScalar F n ψ hψ) := by
  intro c d hd
  apply Subtype.ext
  apply smul_left_injective ℂ (schwartzToL2_delta_ne_zero F n)
  exact congrArg (fun a : LocalIntertwiner F n ψ hψ ↦
    (localIntertwinerOperator F n ψ hψ a : LocalL2 F n →L[ℂ] LocalL2 F n)
      (schwartzToL2 (latticeFourierHaar F n) (latticeDelta F n 0).val)) hd

theorem localIntertwinerScalar_central (c : unitary ℂ) (a : LocalIntertwiner F n ψ hψ) :
    Commute (localIntertwinerScalar F n ψ hψ c) a := by
  show localIntertwinerScalar F n ψ hψ c * a = a * localIntertwinerScalar F n ψ hψ c
  apply Subtype.ext
  apply Prod.ext
  · simp [localIntertwinerScalar]
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    change (c : ℂ) • (a.val.2 : LocalL2 F n →L[ℂ] LocalL2 F n) u =
      (a.val.2 : LocalL2 F n →L[ℂ] LocalL2 F n) ((c : ℂ) • u)
    exact (map_smul _ _ _).symm

/-- The concrete derived subgroup, pending the twofold-kernel and surjectivity theorems. -/
abbrev localIntertwinerDerived : Subgroup (LocalIntertwiner F n ψ hψ) :=
  commutator (LocalIntertwiner F n ψ hψ)

/-- The candidate covering projection, obtained by restriction to the derived subgroup. -/
def derivedIntertwinerProjection : localIntertwinerDerived F n ψ hψ →* K F n :=
  (localIntertwinerProjection F n ψ hψ).comp (localIntertwinerDerived F n ψ hψ).subtype

/-- Its concrete unitary action on the same full L² space. -/
def derivedIntertwinerOperator : localIntertwinerDerived F n ψ hψ →* U :=
  (localIntertwinerOperator F n ψ hψ).comp (localIntertwinerDerived F n ψ hψ).subtype

/-- Dilation gives the exact conjugation relation needed to exhibit upper lifts as commutators. -/
theorem localIntertwinerLinearChange_smul_upper (a : Fˣ) (Q : QuadraticForm F (Fin n → F)) :
    localIntertwinerLinearChange F n ψ hψ (LinearEquiv.smulOfUnit a) *
        localIntertwinerUpper F n ψ hψ Q =
      localIntertwinerUpper F n ψ hψ (((a : F) * (a : F)) • Q) *
        localIntertwinerLinearChange F n ψ hψ (LinearEquiv.smulOfUnit a) := by
  have ht (x : Fin n → F) :
      linearTranspose F n (LinearEquiv.smulOfUnit a) x = (a : F) • x := by
    apply dotProduct_eq
    intro y
    rw [dot_linearTranspose_left]
    change dotProduct x ((a : F) • y) = dotProduct ((a : F) • x) y
    rw [dotProduct_smul, smul_dotProduct]
  have hb (b : F) (y : Fin n → F) :
      quadraticPolarMap F n (b • Q) y = b • quadraticPolarMap F n Q y := by
    simp [quadraticPolarMap]
  apply Subtype.ext
  apply Prod.ext
  · change symplecticLinearChange F n (LinearEquiv.smulOfUnit a) * symplecticQuadraticShear F n Q =
      symplecticQuadraticShear F n (((a : F) * (a : F)) • Q) *
        symplecticLinearChange F n (LinearEquiv.smulOfUnit a)
    apply heisenbergSymplecticAction_injective F n
    ext h : 1
    simp only [map_mul, MulAut.mul_apply, heisenbergSymplecticAction_apply,
      symplecticLinearChange_action, symplecticQuadraticShear_action]
    apply BilinearExtension.ext
    · apply Prod.ext
      · simp only [ht, smul_add]
        change (a : F) • h.label.1 + (a : F) • quadraticPolarMap F n Q h.label.2 =
          (a : F) • h.label.1 + quadraticPolarMap F n (((a : F) * (a : F)) • Q)
            ((↑a⁻¹ : F) • h.label.2)
        rw [hb, map_smul, smul_smul]
        simp
      · rfl
    · rfl
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    change linearChangeL2 F n (LinearEquiv.smulOfUnit a) (quadraticPhaseL2 F n ψ hψ Q u) =
      quadraticPhaseL2 F n ψ hψ (((a : F) * (a : F)) • Q)
        (linearChangeL2 F n (LinearEquiv.smulOfUnit a) u)
    rw [linearChangeL2_quadraticPhase]
    have he : Q.comp (LinearEquiv.smulOfUnit a).toLinearMap = ((a : F) * (a : F)) • Q := by
      ext x
      exact Q.map_smul (a : F) x
    rw [he]

/-- Every upper lift lies in the derived subgroup, including each degenerate root form. -/
theorem localIntertwinerUpper_mem_derived (Q : QuadraticForm F (Fin n → F)) :
    localIntertwinerUpper F n ψ hψ Q ∈ localIntertwinerDerived F n ψ hψ := by
  let d := localIntertwinerLinearChange F n ψ hψ
    (LinearEquiv.smulOfUnit (Units.mk0 (2 : F) (by norm_num)))
  let v := localIntertwinerUpper F n ψ hψ ((3 : F)⁻¹ • Q)
  have he : d * v = localIntertwinerUpper F n ψ hψ ((4 : F) • ((3 : F)⁻¹ • Q)) * d := by
    have hh := localIntertwinerLinearChange_smul_upper F n ψ hψ
      (Units.mk0 (2 : F) (by norm_num)) ((3 : F)⁻¹ • Q)
    norm_num at hh
    simpa only [one_div] using hh
  have hc : ⁅d, v⁆ = localIntertwinerUpper F n ψ hψ Q := by
    change d * v * d⁻¹ * v⁻¹ = _
    rw [he]
    simp only [mul_assoc, mul_inv_cancel_left]
    change localIntertwinerUpper F n ψ hψ ((4 : F) • ((3 : F)⁻¹ • Q)) *
      (localIntertwinerUpper F n ψ hψ ((3 : F)⁻¹ • Q))⁻¹ = _
    rw [← localIntertwinerUpper_neg, ← localIntertwinerUpper_add]
    congr 1
    calc
      _ = ((4 : F) * (3 : F)⁻¹ - (3 : F)⁻¹) • Q := by module
      _ = Q := by norm_num
  rw [← hc]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top d) (Subgroup.mem_top v)

/-- Lower lifts lie in the same derived subgroup by normality. -/
theorem localIntertwinerLower_mem_derived (Q : QuadraticForm F (Fin n → F)) :
    localIntertwinerLower F n ψ hψ Q ∈ localIntertwinerDerived F n ψ hψ := by
  simpa only [localIntertwinerLower, inv_inv] using
    (inferInstance : (localIntertwinerDerived F n ψ hψ).Normal).conj_mem
      (localIntertwinerUpper F n ψ hψ Q) (localIntertwinerUpper_mem_derived F n ψ hψ Q)
      (localIntertwinerFourier F n ψ hψ)⁻¹

/-- Upper quadratic root lifts, now valued in the concrete derived subgroup. -/
def derivedIntertwinerUpper : Multiplicative (QuadraticForm F (Fin n → F)) →*
    localIntertwinerDerived F n ψ hψ where
  toFun Q := ⟨localIntertwinerUpper F n ψ hψ Q.toAdd,
    localIntertwinerUpper_mem_derived F n ψ hψ Q.toAdd⟩
  map_one' := Subtype.ext (localIntertwinerUpper_zero F n ψ hψ)
  map_mul' Q R := Subtype.ext (localIntertwinerUpper_add F n ψ hψ Q.toAdd R.toAdd)

/-- The derived upper lift retains the original test-function phase exactly. -/
theorem derivedIntertwinerUpper_apply_test (Q : QuadraticForm F (Fin n → F))
    (f : SchwartzBruhat (Fin n → F)) :
    (derivedIntertwinerOperator F n ψ hψ (derivedIntertwinerUpper F n ψ hψ
        (Multiplicative.ofAdd Q)) : LocalL2 F n →L[ℂ] LocalL2 F n)
        (schwartzToL2 (latticeFourierHaar F n) f) =
      schwartzToL2 (latticeFourierHaar F n) (quadraticPhase F n ψ hψ Q f) := by
  exact quadraticPhaseL2_apply_test F n ψ hψ Q f

/-- The standard Weyl root word `x(1) x₋(-1) x(1)` (all diagonal roots simultaneously). -/
def derivedIntertwinerWeyl : localIntertwinerDerived F n ψ hψ :=
  ⟨localIntertwinerUpper F n ψ hψ (standardLocalQuadraticForm F n) *
      localIntertwinerLower F n ψ hψ (standardLocalQuadraticForm F n) *
      localIntertwinerUpper F n ψ hψ (standardLocalQuadraticForm F n),
    (localIntertwinerDerived F n ψ hψ).mul_mem
      ((localIntertwinerDerived F n ψ hψ).mul_mem
        (localIntertwinerUpper_mem_derived F n ψ hψ _)
        (localIntertwinerLower_mem_derived F n ψ hψ _))
      (localIntertwinerUpper_mem_derived F n ψ hψ _)⟩

/-- The root word projects to the previously fixed Weyl matrix `(x,y) ↦ (y,-x)`. -/
theorem derivedIntertwinerWeyl_projection :
    derivedIntertwinerProjection F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ) =
      symplecticWeyl F n := by
  have hb (x : Fin n → F) : quadraticPolarMap F n (standardLocalQuadraticForm F n) x = x := by
    apply dotProduct_eq
    intro y
    rw [dot_quadraticPolarMap]
    have h := congrArg (fun b : LinearMap.BilinForm F (Fin n → F) ↦ b x y)
      (QuadraticMap.two_nsmul_associated F (standardLocalQuadraticForm F n))
    have hq := (standardQuadraticDatum F n).map_add x y
    change standardLocalQuadraticForm F n (x + y) = standardLocalQuadraticForm F n x +
      standardLocalQuadraticForm F n y + 2 * dotProduct x y at hq
    change 2 • (standardLocalQuadraticForm F n).associated x y =
      standardLocalQuadraticForm F n (x + y) - standardLocalQuadraticForm F n x -
        standardLocalQuadraticForm F n y at h
    apply mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
    simp only [two_smul] at h
    linear_combination h + hq
  change symplecticQuadraticShear F n (standardLocalQuadraticForm F n) *
    ((symplecticWeyl F n)⁻¹ * symplecticQuadraticShear F n (standardLocalQuadraticForm F n) *
      symplecticWeyl F n) * symplecticQuadraticShear F n (standardLocalQuadraticForm F n) = _
  apply heisenbergSymplecticAction_injective F n
  ext h : 1
  simp only [map_mul, map_inv, heisenbergSymplecticAction_weyl, MulAut.mul_apply,
    MulAut.inv_apply, heisenbergSymplecticAction_apply, symplecticQuadraticShear_action]
  apply BilinearExtension.ext
  · simp [heisenbergWeyl, hb]
  · rfl

/-- The root word determines the Fourier prefactor to be `γ(∑xᵢ²)` with these conventions. -/
theorem derivedIntertwinerWeyl_operator :
    derivedIntertwinerOperator F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ) =
      localWeilScalarL2 F n ψ hψ (standardQuadraticDatum F n) *
        localFourierL2Unitary F n ψ hψ := by
  let w := localFourierL2Unitary F n ψ hψ
  let m := quadraticPhaseL2Unitary F n ψ hψ (standardLocalQuadraticForm F n)
  let c := localWeilScalarL2 F n ψ hψ (standardQuadraticDatum F n)
  have hi : w⁻¹ = w ^ 3 := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [← pow_succ'] using localFourierL2Unitary_pow_four F n ψ hψ
  have hp : w ^ 2 * m = m * w ^ 2 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact localFourierL2_sq_quadraticPhase F n ψ hψ (standardLocalQuadraticForm F n)
  have hc : (w * m) ^ 3 = c := localFourierL2Unitary_standard_cubic F n ψ hψ
  have hs : w⁻¹ * c = c * w⁻¹ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    change ((w⁻¹ : U) : LocalL2 F n →L[ℂ] LocalL2 F n)
        (localWeilIndex F n ψ hψ (standardQuadraticDatum F n) • u) =
      localWeilIndex F n ψ hψ (standardQuadraticDatum F n) •
        ((w⁻¹ : U) : LocalL2 F n →L[ℂ] LocalL2 F n) u
    exact map_smul _ _ _
  change m * (w⁻¹ * m * w) * m = c * w
  calc
    _ = m * w * (w ^ 2 * m) * w * m := by rw [hi]; group
    _ = m * w * (m * w ^ 2) * w * m := by rw [hp]
    _ = m * w * m * w * (w ^ 2 * m) := by group
    _ = m * w * m * w * (m * w ^ 2) := by rw [hp]
    _ = w⁻¹ * (w * m) ^ 3 * w ^ 2 := by
      simp only [pow_succ, pow_zero]
      group
    _ = w⁻¹ * c * w ^ 2 := by rw [hc]
    _ = c * w := by rw [hs]; group

/-- Compatibility of this normalized Weyl lift with the original Schwartz–Bruhat space. -/
theorem derivedIntertwinerWeyl_apply_test (f : SchwartzBruhat (Fin n → F)) :
    (derivedIntertwinerOperator F n ψ hψ (derivedIntertwinerWeyl F n ψ hψ) :
        LocalL2 F n →L[ℂ] LocalL2 F n) (schwartzToL2 (latticeFourierHaar F n) f) =
      schwartzToL2 (latticeFourierHaar F n)
        (localWeilIndex F n ψ hψ (standardQuadraticDatum F n) •
          localFourierEquiv F n ψ hψ f) := by
  rw [derivedIntertwinerWeyl_operator]
  change localWeilIndex F n ψ hψ (standardQuadraticDatum F n) •
    localFourierL2 F n ψ hψ (schwartzToL2 (latticeFourierHaar F n) f) = _
  rw [localFourierL2_apply_test, map_smul]
  rfl

end
end Char2Theta.Dyadic

/-!
## Surjectivity of the derived intertwiner projection

Symmetric upper and lower shears generate the full symplectic matrix group over a field.
The proof uses a symmetric pivot, Schur decomposition, and mathlib's diagonal/transvection
induction. Applying this algebraic generation result to the actual intertwiner projection
proves surjectivity without assuming a Stone–von Neumann theorem or replacing the codomain.
-/

namespace Char2Theta.Dyadic
noncomputable section
open Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- A symmetric shear makes a transverse isotropic block pair invertible.
The proof adapts mathlib's private symmetric-pivot lemma using its public rank normal form. -/
theorem exists_symmetric_pivot {A C : Matrix (Fin n) (Fin n) F}
    (hker : ∀ x : Fin n → F, A • x = 0 → C • x = 0 → x = 0)
    (hsymm : Aᵀ * C = Cᵀ * A) :
    ∃ X : Matrix (Fin n) (Fin n) F, X.IsSymm ∧ IsUnit (A + X * C) := by
  -- Adapted from the private pivot proof in Mathlib.LinearAlgebra.SymplecticGroup
  -- (Matej Penciak, Moritz Doll, Fabien Clery, Seed Prover, Huanyu Zheng; Apache 2.0).
  -- `C` is transformed into `P = fromBlocks 1 0 0 0` by invertible matrices `V` and `U`.
  rcases exists_rank_normal_form C with ⟨V, U, s, hV, hU, heq⟩
  set P := V * C * U with P_def; set Q := Vᵀ⁻¹ * A * U with Q_def
  set f := fun (x : Matrix (Fin n) (Fin n) F) ↦ x.submatrix s.symm s.symm
  have hf (x) : f x = x.submatrix s.symm s.symm := rfl
  have f_unit {x} : IsUnit x → IsUnit (f x) := (isUnit_submatrix_equiv ..).2
  have f_mul (x y) : f (x * y) = f x * f y := submatrix_mul _ _ _ _ _ s.symm.bijective
  have _ : Invertible V := hV.invertible
  have _ : Invertible U := hU.invertible
  have _ : Invertible (f Vᵀ) := (f_unit (V.isUnit_transpose.2 hV)).invertible
  -- The hypothesis that the only vector annihilated by both matrices is 0, holds for `P` and `Q`.
  have con1 (x : Fin C.rank ⊕ Fin (Fintype.card (Fin n) - C.rank) → F)
      (heq1 : (f Q) • x = 0) (heq2 : (f P) • x = 0) : x = 0 := by
    refine (f_unit hU).smul_left_cancel.1 ?_
    rw [f_mul, f_mul, mul_assoc, mul_smul, IsUnit.smul_eq_zero, mul_smul, hf,
      smul_eq_mulVec, submatrix_mulVec_equiv, Equiv.symm_symm] at heq1 heq2
    · rw [Equiv.comp_symm_eq, Pi.zero_comp] at heq1 heq2
      exact s.surjective.injective_comp_right <| by simpa using hker _ heq1 heq2
    · exact f_unit hV
    · exact f_unit <| isUnit_nonsing_inv_iff.2 <| V.isUnit_transpose.2 hV
  -- The symmetry relation also holds for `P` and `Q`.
  have con2 : Qᵀ * P = Pᵀ * Q := by
    simp only [P_def, mul_assoc, transpose_mul, transpose_nonsing_inv, transpose_transpose, Q_def,
      inv_mul_cancel_left_of_invertible, mul_inv_cancel_left_of_invertible]
    rw [← mul_assoc Aᵀ, hsymm, mul_assoc]
  replace con2 : (f Q).toBlocks₁₁ᵀ = (f Q).toBlocks₁₁ ∧ (f Q).toBlocks₁₂ = 0 := by
    apply_fun reindex s s at con2
    rw [reindex_apply, reindex_apply, ← hf, ← hf, f_mul, f_mul Pᵀ, heq, hf,
      ← transpose_submatrix, ← hf Q, ← (f Q).fromBlocks_toBlocks, hf (_)ᵀ, hf
      ((fromBlocks 1 0 0 0).submatrix _ _)] at con2
    simp [fromBlocks_transpose, fromBlocks_multiply] at con2; tauto
  -- The lower-right block of `Q` is invertible.
  have con3 : IsUnit (f Q).toBlocks₂₂ := by
    refine mulVec_injective_iff_isUnit.1 ?_
    rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot]
    refine ker_mulVecLin_eq_bot_iff.2 fun x hx ↦ Sum.elim_injective' <|
      (con1 _ ?_ ?_).trans Sum.elim_zero_zero.symm
    · rw [← (f Q).fromBlocks_toBlocks]; simp [hx, con2.2, fromBlocks_mulVec]
    · simp [hf, heq, fromBlocks_mulVec]
  set Y : Matrix (Fin C.rank ⊕ Fin (Fintype.card (Fin n) - C.rank)) (Fin C.rank ⊕
    Fin (Fintype.card (Fin n) - C.rank)) F := fromBlocks (1 - (f Q).toBlocks₁₁) 0 0 0 with Y_def
  have hY_symm : Y.IsSymm := by
    rw [Y_def, isSymm_fromBlocks_iff]
    exact ⟨IsSymm.sub isSymm_one con2.1, by simp⟩
  -- We now take `X = Vᵀ * Y * V` and this gives the desired matrix `X.submatrix s s`.
  set X := (f Vᵀ) * Y * (f V) with X_def
  refine ⟨X.submatrix s s, IsSymm.submatrix ?_ s, (isUnit_submatrix_equiv s.symm s.symm).1 ?_⟩
  · simp_rw [X_def, Matrix.IsSymm, transpose_mul, hY_symm.eq, hf, transpose_submatrix,
      transpose_transpose, mul_assoc]
  · have heq' : f (A + X.submatrix s s * C) = (f Vᵀ) * (f Q + Y * (f P)) * f (U⁻¹) := by
      simp_rw [hf, submatrix_add, Pi.add_apply, Q_def, P_def, ← hf, f_mul, hf, mul_add, ← mul_assoc,
        ← inv_submatrix_equiv, add_mul, mul_assoc _ (U.submatrix _ _), mul_inv_of_invertible]
      simp [X_def]; rfl
    rw [← hf, heq', IsUnit.mul_iff, IsUnit.mul_iff]
    refine ⟨⟨isUnit_of_invertible _, ?_⟩, ?_⟩
    · nth_rw 1 [Y_def, heq, ← (f Q).fromBlocks_toBlocks, con2.2]
      simpa [hf, fromBlocks_multiply, fromBlocks_add]
    · exact f_unit <| isUnit_nonsing_inv_iff.2 hU

/-- The full symplectic condition supplies the transverse block pair. -/
theorem symplectic_exists_symmetric_pivot (g : K F n) :
    ∃ X : Matrix (Fin n) (Fin n) F, X.IsSymm ∧
      IsUnit (g.val.toBlocks₁₁ + X * g.val.toBlocks₂₁) := by
  have hu : IsUnit g.val := g.val.isUnit_iff_isUnit_det.mpr
    (SymplecticGroup.symplectic_det g.property)
  have hg : fromBlocks g.val.toBlocks₁₁ g.val.toBlocks₁₂
      g.val.toBlocks₂₁ g.val.toBlocks₂₂ ∈ K F n := by
    simpa only [Matrix.fromBlocks_toBlocks] using g.property
  apply exists_symmetric_pivot _ (SymplecticGroup.fromBlocks_mem_iff.mp hg).1
  intro x ha hc
  change g.val.toBlocks₁₁ *ᵥ x = 0 at ha
  change g.val.toBlocks₂₁ *ᵥ x = 0 at hc
  have hzero : g.val *ᵥ Sum.elim x 0 = 0 := by
    rw [← g.val.fromBlocks_toBlocks]
    simp [fromBlocks_mulVec, ha, hc]
  have hz := Matrix.mulVec_injective_iff_isUnit.mpr hu
    (hzero.trans (Matrix.mulVec_zero g.val).symm)
  funext i
  exact congrFun hz (Sum.inl i)

/-- Multiplication of symplectic diagonal blocks agrees with matrix multiplication. -/
theorem symplectic_diagonal_mul (A B : Matrix (Fin n) (Fin n) F) :
    fromBlocks (A * B) 0 0 ((A * B)⁻¹)ᵀ =
      fromBlocks A 0 0 (A⁻¹)ᵀ * fromBlocks B 0 0 (B⁻¹)ᵀ := by
  simp [fromBlocks_multiply, Matrix.mul_inv_rev, transpose_mul]

variable (H : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F))
  (hupper : ∀ S : Matrix (Fin n) (Fin n) F, S.IsSymm → fromBlocks 1 S 0 1 ∈ H)
  (hlower : ∀ S : Matrix (Fin n) (Fin n) F, S.IsSymm → fromBlocks 1 0 S 1 ∈ H)

include hupper hlower in
/-- An invertible symmetric diagonal block is a word in symmetric shears. -/
theorem symplectic_diagonal_mem_of_isSymm (S : Matrix (Fin n) (Fin n) F)
    (hS : S.IsSymm) (hu : IsUnit S) : fromBlocks S 0 0 (S⁻¹)ᵀ ∈ H := by
  have : Invertible S := hu.invertible
  have hi : S⁻¹.IsSymm := by
    change (S⁻¹)ᵀ = S⁻¹
    rw [transpose_nonsing_inv, hS.eq]
  have hw := H.mul_mem (H.mul_mem (hupper S hS) (hlower (-S⁻¹) hi.neg))
    (hupper S hS)
  have hw' := H.mul_mem (H.mul_mem (hupper (-1) isSymm_one.neg)
    (hlower 1 isSymm_one)) (hupper (-1) isSymm_one.neg)
  have hm := H.mul_mem hw hw'
  simpa [fromBlocks_multiply, Matrix.mul_assoc, transpose_nonsing_inv, hS.eq] using hm

/-- A transvection times its coordinate swap is symmetric. -/
theorem transvection_mul_swap_isSymm (t : TransvectionStruct (Fin n) F) :
    (t.toMatrix * (Equiv.swap t.i t.j).permMatrix F).IsSymm := by
  change (t.toMatrix * (Equiv.swap t.i t.j).toPEquiv.toMatrix).IsSymm
  rw [PEquiv.mul_toMatrix_toPEquiv]
  change (t.toMatrix.submatrix id (Equiv.swap t.i t.j).symm)ᵀ = _
  ext a b
  by_cases ha : a = t.i <;> by_cases haj : a = t.j <;>
    by_cases hb : b = t.i <;> by_cases hbj : b = t.j <;>
    simp_all [TransvectionStruct.toMatrix, transvection, Matrix.single, Matrix.one_apply,
      submatrix_apply, transpose_apply, Equiv.swap_apply_def, eq_comm]

include hupper hlower in
/-- Every invertible diagonal block lies in the monoid generated by symmetric shears. -/
theorem symplectic_diagonal_mem (A : Matrix (Fin n) (Fin n) F) (hu : IsUnit A) :
    fromBlocks A 0 0 (A⁻¹)ᵀ ∈ H := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A ↦ fromBlocks A 0 0 (A⁻¹)ᵀ ∈ H) A
    (A.isUnit_iff_isUnit_det.mp hu).ne_zero
  · intro D hd
    exact symplectic_diagonal_mem_of_isSymm H hupper hlower _ (by simp [Matrix.IsSymm])
      ((Matrix.diagonal D).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  · intro t
    let P := (Equiv.swap t.i t.j).permMatrix F
    have hp : P.IsSymm := by simp [P, Matrix.IsSymm, Matrix.transpose_permMatrix]
    have hpp : P * P = 1 := by simp [P, ← Matrix.permMatrix_mul]
    have hup : IsUnit P := isUnit_iff_exists_inv.mpr ⟨P, hpp⟩
    have hut : IsUnit t.toMatrix := t.toMatrix.isUnit_iff_isUnit_det.mpr (by simp)
    have he : t.toMatrix * P * P = t.toMatrix := by rw [mul_assoc, hpp, mul_one]
    have hm := H.mul_mem
      (symplectic_diagonal_mem_of_isSymm H hupper hlower (t.toMatrix * P)
        (transvection_mul_swap_isSymm t) (hut.mul hup))
      (symplectic_diagonal_mem_of_isSymm H hupper hlower P hp hup)
    rwa [← symplectic_diagonal_mul, he] at hm
  · intro A B _ _ ha hb
    rw [symplectic_diagonal_mul]
    exact H.mul_mem ha hb

include hupper hlower in
/-- Schur decomposition of a symplectic matrix with invertible upper-left block. -/
theorem symplectic_mem_of_upper_left_isUnit (A B C D : Matrix (Fin n) (Fin n) F)
    (hg : fromBlocks A B C D ∈ K F n) (hu : IsUnit A) :
    fromBlocks A B C D ∈ H := by
  have : Invertible A := hu.invertible
  have hc := SymplecticGroup.fromBlocks_mem_iff.mp hg
  have hr : A * Bᵀ = B * Aᵀ := by
    have ht : fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ ∈ K F n := by
      simpa only [fromBlocks_transpose] using SymplecticGroup.transpose_mem hg
    simpa only [transpose_transpose] using (SymplecticGroup.fromBlocks_mem_iff.mp ht).1
  have hCeq : (Aᵀ)⁻¹ * Cᵀ = C * A⁻¹ := by
    have hh := congrArg (fun M ↦ (Aᵀ)⁻¹ * M * A⁻¹) hc.1
    simpa [Matrix.mul_assoc] using hh.symm
  have hC : (C * A⁻¹).IsSymm := by
    simpa only [Matrix.IsSymm, transpose_mul, transpose_nonsing_inv] using hCeq
  have hB : (A⁻¹ * B).IsSymm := by
    have hh := congrArg (fun M ↦ A⁻¹ * M * (Aᵀ)⁻¹) hr
    simpa [Matrix.IsSymm, transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc] using hh
  have hD : D - C * A⁻¹ * B = (A⁻¹)ᵀ := by
    calc
      D - C * A⁻¹ * B = (Aᵀ)⁻¹ * (Aᵀ * D - Cᵀ * B) := by
        rw [mul_sub, inv_mul_cancel_left_of_invertible, ← mul_assoc, hCeq]
      _ = (Aᵀ)⁻¹ := by rw [hc.2.2, mul_one]
      _ = (A⁻¹)ᵀ := (transpose_nonsing_inv A).symm
  rw [fromBlocks_eq_of_invertible₁₁, invOf_eq_nonsing_inv, hD]
  exact H.mul_mem (H.mul_mem (hlower _ hC)
    (symplectic_diagonal_mem H hupper hlower A hu)) (hupper _ hB)

include hupper hlower in
/-- Symmetric upper and lower shears generate the entire symplectic matrix group. -/
theorem symplectic_mem_of_upper_lower (g : K F n) : g.val ∈ H := by
  obtain ⟨X, hX, hu⟩ := symplectic_exists_symmetric_pivot g
  have hx : fromBlocks 1 X 0 1 ∈ K F n := by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [hX.eq]
  have hm : fromBlocks 1 X 0 1 * g.val =
      fromBlocks (g.val.toBlocks₁₁ + X * g.val.toBlocks₂₁)
        (g.val.toBlocks₁₂ + X * g.val.toBlocks₂₂) g.val.toBlocks₂₁ g.val.toBlocks₂₂ := by
    nth_rw 1 [← g.val.fromBlocks_toBlocks]
    simp [fromBlocks_multiply]
  have hh : fromBlocks 1 X 0 1 * g.val ∈ H := by
    rw [hm]
    apply symplectic_mem_of_upper_left_isUnit H hupper hlower _ _ _ _ _ hu
    rw [← hm]
    exact (K F n).mul_mem hx g.property
  have hc := H.mul_mem (hupper (-X) hX.neg) hh
  simpa [← Matrix.mul_assoc, fromBlocks_multiply, fromBlocks_one] using hc

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] (n : ℕ)

/-- The quadratic form of a symmetric matrix has precisely that matrix as its polar map. -/
theorem quadraticPolarMap_matrix (S : Matrix (Fin n) (Fin n) F) (hS : S.IsSymm) :
    quadraticPolarMap F n S.toBilin'.toQuadraticMap = Matrix.mulVecLin S := by
  have hb : S.toBilin'.toQuadraticMap.associated = S.toBilin' :=
    QuadraticMap.associated_left_inverse F
      (fun x y ↦ (Matrix.isSymm_toBilin'_iff_isSymm.mpr hS).eq x y)
  apply LinearMap.ext
  intro y
  apply dotProduct_eq
  intro x
  rw [dot_quadraticPolarMap, hb, Matrix.toBilin'_apply']
  change dotProduct y (Matrix.mulVec S x) = dotProduct (Matrix.mulVec S y) x
  rw [Matrix.dotProduct_mulVec, ← hS.eq, Matrix.vecMul_transpose, hS.eq]

/-- The shear associated to a symmetric-matrix quadratic form is the expected block matrix. -/
theorem symplecticQuadraticShear_matrix (S : Matrix (Fin n) (Fin n) F) (hS : S.IsSymm) :
    (symplecticQuadraticShear F n S.toBilin'.toQuadraticMap).val =
      Matrix.fromBlocks 1 S 0 1 := by
  classical
  ext i j
  cases i <;> cases j <;>
    simp [symplecticQuadraticShear, symplecticOfLinear, LinearMap.toMatrix_apply,
      symplecticBasis, quadraticPolarMap_matrix F n S hS, Matrix.fromBlocks,
      Matrix.one_apply, Pi.single_apply]

omit [NormedAlgebra ℚ_[2] F] in
/-- The positive-kernel Fourier matrix in the original ordered basis. -/
theorem symplecticWeyl_matrix :
    (symplecticWeyl F n).val = Matrix.fromBlocks 0 1 (-1) 0 := by
  classical
  ext i j
  cases i <;> cases j <;>
    simp [symplecticWeyl, symplecticOfLinear, LinearMap.toMatrix_apply,
      symplecticBasis, Matrix.fromBlocks, Matrix.one_apply, Pi.single_apply]

variable [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The negative lower-root convention produces the positive lower block for the negated form. -/
theorem localIntertwinerLower_projection_matrix (S : Matrix (Fin n) (Fin n) F)
    (hS : S.IsSymm) :
    (localIntertwinerProjection F n ψ hψ
      (localIntertwinerLower F n ψ hψ (-S.toBilin'.toQuadraticMap))).val =
        Matrix.fromBlocks 1 0 S 1 := by
  have hneg : -S.toBilin'.toQuadraticMap = (-S).toBilin'.toQuadraticMap := by simp
  change (((symplecticWeyl F n)⁻¹ *
    symplecticQuadraticShear F n (-S.toBilin'.toQuadraticMap) * symplecticWeyl F n).val) = _
  rw [hneg]
  simp only [Submonoid.coe_mul, SymplecticGroup.coe_inv, symplecticWeyl_matrix,
    symplecticQuadraticShear_matrix F n (-S) hS.neg]
  simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg]

/-- The actual derived intertwiner group maps onto the full original symplectic group. -/
theorem derivedIntertwinerProjection_surjective :
    Function.Surjective (derivedIntertwinerProjection F n ψ hψ) := by
  let f := (K F n).subtype.comp (derivedIntertwinerProjection F n ψ hψ)
  have hu (S : Matrix (Fin n) (Fin n) F) (hS : S.IsSymm) :
      Matrix.fromBlocks 1 S 0 1 ∈ (MonoidHom.mrange f) := by
    refine MonoidHom.mem_mrange.mpr ⟨derivedIntertwinerUpper F n ψ hψ
      (Multiplicative.ofAdd S.toBilin'.toQuadraticMap), ?_⟩
    change (symplecticQuadraticShear F n S.toBilin'.toQuadraticMap).val = _
    exact symplecticQuadraticShear_matrix F n S hS
  have hl (S : Matrix (Fin n) (Fin n) F) (hS : S.IsSymm) :
      Matrix.fromBlocks 1 0 S 1 ∈ (MonoidHom.mrange f) := by
    refine MonoidHom.mem_mrange.mpr ⟨⟨localIntertwinerLower F n ψ hψ
      (-S.toBilin'.toQuadraticMap), localIntertwinerLower_mem_derived F n ψ hψ _⟩, ?_⟩
    change (localIntertwinerProjection F n ψ hψ
      (localIntertwinerLower F n ψ hψ (-S.toBilin'.toQuadraticMap))).val = _
    exact localIntertwinerLower_projection_matrix F n ψ hψ S hS
  intro g
  have hg := symplectic_mem_of_upper_lower (F := F) (n := n) (MonoidHom.mrange f) hu hl g
  change ∃ a, f a = g.val at hg
  obtain ⟨a, ha⟩ := hg
  refine ⟨a, ?_⟩
  apply Subtype.ext
  exact ha

/-- Consequently the ambient unitary intertwiner projection is also surjective. -/
theorem localIntertwinerProjection_surjective :
    Function.Surjective (localIntertwinerProjection F n ψ hψ) := by
  intro g
  obtain ⟨a, ha⟩ := derivedIntertwinerProjection_surjective F n ψ hψ g
  exact ⟨a.val, ha⟩

end
end Char2Theta.Dyadic

/-!
## The kernel and the unitary commutant

The Schrödinger kernel consists exactly of central elements killed by the chosen character.
Consequently an intertwining operator determines its symplectic matrix uniquely. The ambient
projection kernel is the full unitary commutant, while the derived kernel is its intersection
with the derived operator image. These are exact reductions, not a scalar or two-element-kernel
assertion. Surjectivity identifies the quotient by the actual kernel with the full symplectic group.
-/

namespace Char2Theta.Dyadic
noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

include hψ in
/-- The conductor condition forces the local additive character to be nontrivial. -/
theorem conductor_four_ne_one : ψ ≠ 1 := by
  intro htriv
  apply (conductorCharacter_isPrimitive F ψ hψ) (a := 1) one_ne_zero
  ext a : 1
  change conductorCharacter F ψ hψ (1 * a) = 1
  rw [one_mul]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [conductorCharacter_mk, htriv]
  rfl

variable (n : ℕ)

include hψ in
/-- The commutator character separates every nonzero label in the full local symplectic space. -/
theorem character_pairing_separates (v : W F n)
    (hv : ∀ w : W F n, ψ (2 * pairing v w) = 1) : v = 0 := by
  have hp : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one (conductor_four_ne_one F ψ hψ)
  have ha (a : F) (h : ∀ t : F, ψ (a * t) = 1) : a = 0 := by
    by_contra hh
    apply hp hh
    ext t : 1
    exact h t
  have hw (w : W F n) : pairing v w = 0 := by
    have hh : 2 * pairing v w = 0 := ha _ (fun t ↦ by
      have he : 2 * pairing v (t • w) = (2 * pairing v w) * t := by
        simp only [pairing, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
          smul_dotProduct, smul_eq_mul]
        ring
      simpa only [he] using hv (t • w))
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  apply Prod.ext
  · apply dotProduct_eq_zero
    intro w
    simpa [pairing] using hw (0, w)
  · apply dotProduct_eq_zero
    intro w
    simpa [pairing, dotProduct_comm] using hw (w, 0)

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
local notation "U" => unitary (LocalL2 F n →L[ℂ] LocalL2 F n)
local notation "ρ" => localSchrodingerL2Unitary F n ψ hψ

/-- A central Schrödinger operator is the identity exactly when its character value is one. -/
theorem localSchrodingerL2Unitary_center_eq_one_iff (t : F) :
    ρ (BilinearExtension.ofCenter t) = 1 ↔ ψ t = 1 := by
  constructor
  · intro h
    apply Units.ext
    apply smul_left_injective ℂ (schwartzToL2_delta_ne_zero F n)
    have he := congrArg (fun T : U ↦ (T : LocalL2 F n →L[ℂ] LocalL2 F n)
      (schwartzToL2 (latticeFourierHaar F n) (latticeDelta F n 0).val)) h
    change localSchrodingerL2 F n ψ hψ (BilinearExtension.ofCenter t)
      (schwartzToL2 (latticeFourierHaar F n) (latticeDelta F n 0).val) = _ at he
    rw [localSchrodingerL2_center] at he
    simpa using he
  · intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    change localSchrodingerL2 F n ψ hψ (BilinearExtension.ofCenter t) u = u
    simp [localSchrodingerL2_center, h]

/-- The actual Schrödinger kernel: zero label and central character one, without a pointwise
identification of the additive-character kernel with `4𝒪`. -/
theorem localSchrodingerL2Unitary_eq_one_iff (h : LocalHeisenberg F n) :
    ρ h = 1 ↔ h.label = 0 ∧ ψ h.central = 1 := by
  have hcenter (hz : h.label = 0) : h = BilinearExtension.ofCenter h.central := by
    apply BilinearExtension.ext
    · exact hz
    · rfl
  constructor
  · intro hh
    have hz : h.label = 0 := character_pairing_separates F ψ hψ n h.label (by
      intro w
      apply (localSchrodingerL2Unitary_center_eq_one_iff F ψ hψ n _).mp
      let k : LocalHeisenberg F n := ⟨w, 0⟩
      have he : h * k * h⁻¹ * k⁻¹ =
          BilinearExtension.ofCenter (2 * pairing h.label w) := by
        rw [BilinearExtension.commutator]
        congr 1
        change pairing h.label w - pairing w h.label = 2 * pairing h.label w
        rw [pairing_skew]
        ring
      rw [← he]
      simp [map_mul, map_inv, hh])
    refine ⟨hz, ?_⟩
    apply (localSchrodingerL2Unitary_center_eq_one_iff F ψ hψ n _).mp
    rwa [← hcenter hz]
  · rintro ⟨hz, hc⟩
    rw [hcenter hz]
    exact (localSchrodingerL2Unitary_center_eq_one_iff F ψ hψ n _).mpr hc

/-- Equal Schrödinger operators always have equal phase-space labels. -/
theorem localSchrodingerL2Unitary_label_eq_of_eq (h k : LocalHeisenberg F n)
    (he : ρ h = ρ k) : h.label = k.label := by
  have hz : ρ (h * k⁻¹) = 1 := by simp [map_mul, map_inv, he]
  have hl := ((localSchrodingerL2Unitary_eq_one_iff F ψ hψ n _).mp hz).1
  change h.label + -k.label = 0 at hl
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hl)

/-- The concrete unitary operator determines the entire intertwining pair. -/
theorem localIntertwinerOperator_injective :
    Function.Injective (localIntertwinerOperator F n ψ hψ) := by
  intro a b hab
  change a.val.2 = b.val.2 at hab
  have hg : a.val.1 = b.val.1 := by
    apply heisenbergSymplecticAction_injective F n
    ext h : 1
    apply BilinearExtension.ext
    · have he : ρ (heisenbergSymplecticAction F n a.val.1 h) =
          ρ (heisenbergSymplecticAction F n b.val.1 h) := by
        have ha := a.property h
        have hb := b.property h
        rw [hab] at ha
        exact mul_right_cancel (ha.symm.trans hb)
      exact localSchrodingerL2Unitary_label_eq_of_eq F ψ hψ n _ _ he
    · rfl
  apply Subtype.ext
  exact Prod.ext hg hab

/-- The subgroup of actual unitaries commuting with all Schrödinger operators. -/
abbrev localSchrodingerCommutant : Subgroup U := Subgroup.centralizer (Set.range ρ)

/-- A covariant pair has trivial symplectic projection exactly when its operator is in the commutant. -/
theorem localIntertwinerProjection_eq_one_iff (a : LocalIntertwiner F n ψ hψ) :
    localIntertwinerProjection F n ψ hψ a = 1 ↔
      localIntertwinerOperator F n ψ hψ a ∈ localSchrodingerCommutant F ψ hψ n := by
  constructor
  · intro ha
    rintro _ ⟨h, rfl⟩
    have he := a.property h
    change a.val.1 = 1 at ha
    rw [ha] at he
    change ρ h * a.val.2 = a.val.2 * ρ h
    simpa using he.symm
  · intro hc
    let b : LocalIntertwiner F n ψ hψ := ⟨(1, localIntertwinerOperator F n ψ hψ a), by
      intro h
      simpa using (hc (ρ h) ⟨h, rfl⟩).symm⟩
    have hab : a = b := localIntertwinerOperator_injective F ψ hψ n rfl
    exact congrArg (localIntertwinerProjection F n ψ hψ) hab

/-- The ambient projection kernel is exactly the full unitary commutant. -/
def localIntertwinerKernelEquivCommutant :
    (localIntertwinerProjection F n ψ hψ).ker ≃* localSchrodingerCommutant F ψ hψ n where
  toFun a := ⟨localIntertwinerOperator F n ψ hψ a.val,
    (localIntertwinerProjection_eq_one_iff F ψ hψ n a.val).mp a.property⟩
  invFun u := ⟨⟨(1, u.val), by
    intro h
    simpa using (u.property (ρ h) ⟨h, rfl⟩).symm⟩, rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact a.property.symm
    · rfl
  right_inv u := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The derived kernel embeds in the same commutant by its actual unitary action. -/
def derivedIntertwinerKernelOperator :
    (derivedIntertwinerProjection F n ψ hψ).ker →* localSchrodingerCommutant F ψ hψ n where
  toFun a := ⟨derivedIntertwinerOperator F n ψ hψ a.val,
    (localIntertwinerProjection_eq_one_iff F ψ hψ n a.val.val).mp a.property⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- No element of the derived kernel is lost when passing to its operator. -/
theorem derivedIntertwinerKernelOperator_injective :
    Function.Injective (derivedIntertwinerKernelOperator F ψ hψ n) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  apply localIntertwinerOperator_injective F ψ hψ n
  exact congrArg Subtype.val h

/-- Exact remaining kernel problem: intersect the commutant with the derived operator image. -/
theorem derivedIntertwinerKernelOperator_range :
    (derivedIntertwinerKernelOperator F ψ hψ n).range =
      (derivedIntertwinerOperator F n ψ hψ).range.subgroupOf
        (localSchrodingerCommutant F ψ hψ n) := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, rfl⟩
  · intro hu
    change ∃ a, derivedIntertwinerOperator F n ψ hψ a = u.val at hu
    obtain ⟨a, ha⟩ := hu
    have hp : derivedIntertwinerProjection F n ψ hψ a = 1 := by
      apply (localIntertwinerProjection_eq_one_iff F ψ hψ n a.val).mpr
      change derivedIntertwinerOperator F n ψ hψ a ∈ localSchrodingerCommutant F ψ hψ n
      rw [ha]
      exact u.property
    refine ⟨⟨a, hp⟩, ?_⟩
    apply Subtype.ext
    exact ha

/-- The concrete representation of the derived intertwiner group is faithful. -/
theorem derivedIntertwinerOperator_injective :
    Function.Injective (derivedIntertwinerOperator F n ψ hψ) := by
  intro a b h
  apply Subtype.ext
  exact localIntertwinerOperator_injective F ψ hψ n h

/-- The quotient by the actual kernel is the full symplectic group, by the first isomorphism theorem. -/
def derivedIntertwinerQuotientEquiv :
    localIntertwinerDerived F n ψ hψ ⧸ (derivedIntertwinerProjection F n ψ hψ).ker ≃* K F n :=
  QuotientGroup.quotientKerEquivOfSurjective (derivedIntertwinerProjection F n ψ hψ)
    (derivedIntertwinerProjection_surjective F n ψ hψ)

/-- The quotient identification recovers the original projection on every representative. -/
theorem derivedIntertwinerQuotientEquiv_mk (a : localIntertwinerDerived F n ψ hψ) :
    derivedIntertwinerQuotientEquiv F ψ hψ n (QuotientGroup.mk a) =
      derivedIntertwinerProjection F n ψ hψ a := by
  rfl

end
end Char2Theta.Dyadic

/-!
## Scalarity of the Schrödinger commutant

Compactly weighted integrals of the strongly continuous Schrödinger action give bounded
operators. Fourier inversion identifies the modulation integral with multiplication by a
test function. Multiplication and translation integrals then produce every test-function
rank-one operator. Density forces any bounded intertwiner to be scalar on the full L² space.
-/

namespace Char2Theta.Dyadic
noncomputable section
open MeasureTheory

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "X" => Fin n → F
local notation "μ" => latticeFourierHaar F n
local notation "ι" => schwartzToL2 μ
local notation "ρ" => localSchrodingerL2 F n ψ hψ

/-- Compact weights make every strongly continuous Schrödinger orbit Bochner integrable. -/
theorem integratedSchrodinger_integrable (e : X → LocalHeisenberg F n) (he : Continuous e)
    (f : SchwartzBruhat X) (u : LocalL2 F n) :
    Integrable (fun x ↦ f.val x • ρ (e x) u) μ := by
  have hc : Continuous (fun x : X ↦ f.val x • ρ (e x) u) :=
    f.val.continuous.smul ((localSchrodingerL2_stronglyContinuous F n ψ hψ u).comp he)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact f.property
  intro x hx
  apply subset_tsupport f.val
  intro hz
  exact hx (by simp [hz])

/-- Addition under the compactly weighted orbit integral. -/
theorem integratedSchrodinger_add (e : X → LocalHeisenberg F n) (he : Continuous e)
    (f : SchwartzBruhat X) (u v : LocalL2 F n) :
    (∫ x, f.val x • ρ (e x) (u + v) ∂μ) =
      (∫ x, f.val x • ρ (e x) u ∂μ) + ∫ x, f.val x • ρ (e x) v ∂μ := by
  simp_rw [map_add, smul_add]
  exact integral_add (integratedSchrodinger_integrable F n ψ hψ e he f u)
    (integratedSchrodinger_integrable F n ψ hψ e he f v)

/-- Complex linearity under the compactly weighted orbit integral. -/
theorem integratedSchrodinger_smul (e : X → LocalHeisenberg F n) (_he : Continuous e)
    (f : SchwartzBruhat X) (c : ℂ) (u : LocalL2 F n) :
    (∫ x, f.val x • ρ (e x) (c • u) ∂μ) =
      c • ∫ x, f.val x • ρ (e x) u ∂μ := by
  simp_rw [map_smul, smul_comm (f.val _) c]
  exact integral_smul c _

/-- The integrated operator is bounded by the L¹ norm of its compact weight. -/
theorem integratedSchrodinger_norm_le (e : X → LocalHeisenberg F n) (_he : Continuous e)
    (f : SchwartzBruhat X) (u : LocalL2 F n) :
    ‖∫ x, f.val x • ρ (e x) u ∂μ‖ ≤ (∫ x, ‖f.val x‖ ∂μ) * ‖u‖ := by
  calc
    _ ≤ ∫ x, ‖f.val x • ρ (e x) u‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫ x, ‖f.val x‖ ∂μ) * ‖u‖ := by
      simp only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const]

/-- A bounded operator obtained by integrating the actual Schrödinger action. -/
def integratedSchrodinger (e : X → LocalHeisenberg F n) (he : Continuous e)
    (f : SchwartzBruhat X) : LocalL2 F n →L[ℂ] LocalL2 F n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, f.val x • ρ (e x) u ∂μ
      map_add' := integratedSchrodinger_add F n ψ hψ e he f
      map_smul' := integratedSchrodinger_smul F n ψ hψ e he f }
    (∫ x, ‖f.val x‖ ∂μ) (integratedSchrodinger_norm_le F n ψ hψ e he f)

/-- Bounded intertwiners commute with every compactly integrated orbit operator. -/
theorem integratedSchrodinger_commute (T : LocalL2 F n →L[ℂ] LocalL2 F n)
    (hT : ∀ (h : LocalHeisenberg F n) (u : LocalL2 F n), T (ρ h u) = ρ h (T u))
    (e : X → LocalHeisenberg F n) (he : Continuous e) (f : SchwartzBruhat X)
    (u : LocalL2 F n) :
    T (integratedSchrodinger F n ψ hψ e he f u) =
      integratedSchrodinger F n ψ hψ e he f (T u) := by
  change T (∫ x, f.val x • ρ (e x) u ∂μ) = ∫ x, f.val x • ρ (e x) (T u) ∂μ
  rw [← T.integral_comp_comm (integratedSchrodinger_integrable F n ψ hψ e he f u)]
  simp only [map_smul, hT]

/-- Weak matrix coefficients of the integrated operator on the original test space. -/
theorem integratedSchrodinger_inner_test (e : X → LocalHeisenberg F n) (he : Continuous e)
    (f g k : SchwartzBruhat X) :
    inner ℂ (ι k) (integratedSchrodinger F n ψ hψ e he f (ι g)) =
      ∫ x, f.val x * ∫ z, (starRingEnd ℂ) (k.val z) *
        (localSchrodinger F n ψ hψ (e x) g).val z ∂μ ∂μ := by
  change inner ℂ (ι k) (∫ x, f.val x • ρ (e x) (ι g) ∂μ) = _
  rw [← integral_inner (integratedSchrodinger_integrable F n ψ hψ e he f (ι g))]
  simp only [inner_smul_right, localSchrodingerL2_apply_test, schwartzToL2_inner]

/-- The negative frequency used in the inverse positive-kernel Fourier formula. -/
def localInverseModulationParameter (x : X) : LocalHeisenberg F n := ⟨(-x, 0), 0⟩

/-- The translation parameter acts on functions by `z ↦ z-x`. -/
def localTranslationParameter (x : X) : LocalHeisenberg F n := ⟨(0, x), 0⟩

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
/-- The inverse-modulation parameters vary continuously in the actual Heisenberg topology. -/
theorem localInverseModulationParameter_continuous :
    Continuous (localInverseModulationParameter F n) := by
  apply (localHeisenbergHomeomorph F n).isInducing.continuous_iff.mpr
  change Continuous (fun x : X ↦ ((-x, 0), 0))
  fun_prop

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
/-- The translation parameters vary continuously in the actual Heisenberg topology. -/
theorem localTranslationParameter_continuous : Continuous (localTranslationParameter F n) := by
  apply (localHeisenbergHomeomorph F n).isInducing.continuous_iff.mpr
  change Continuous (fun x : X ↦ ((0, x), 0))
  fun_prop

/-- Multiplication by a test function, realized through Fourier inversion on full L². -/
def schwartzMultiplicationL2 (f : SchwartzBruhat X) : LocalL2 F n →L[ℂ] LocalL2 F n :=
  integratedSchrodinger F n ψ hψ (localInverseModulationParameter F n)
    (localInverseModulationParameter_continuous F n) (localFourierOperator F n ψ hψ μ f)

set_option maxHeartbeats 800000 in
/-- This operator is actual pointwise multiplication on the original dense test space. -/
theorem schwartzMultiplicationL2_apply_test (f g : SchwartzBruhat X) :
    schwartzMultiplicationL2 F n ψ hψ f (ι g) = ι (schwartzMul f.val g) := by
  apply (schwartzToL2_denseRange μ).eq_of_inner_right ℂ
  intro k
  rw [schwartzMultiplicationL2, integratedSchrodinger_inner_test, schwartzToL2_inner]
  let f' := localFourierOperator F n ψ hψ μ f
  have hp (a z : X) :
      (localSchrodinger F n ψ hψ (localInverseModulationParameter F n a) g).val z =
        localFourierKernel F n ψ hψ (-z) a * g.val z := by
    simp only [localSchrodinger_apply, localInverseModulationParameter,
      zero_add, sub_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, localFourierKernel_apply,
      dotProduct, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
  simp_rw [hp]
  have hc : Continuous (fun p : X × X ↦ f'.val p.1 *
      ((starRingEnd ℂ) (k.val p.2) *
        (localFourierKernel F n ψ hψ (-p.2) p.1 * g.val p.2))) := by
    have hk : Continuous (fun p : X × X ↦ localFourierKernel F n ψ hψ (-p.2) p.1) :=
      Units.continuous_val.comp ((smoothCharacter_of_hasConductorFour F ψ hψ).continuous.comp
        (show Continuous (fun p : X × X ↦ 2 * ∑ i, p.1 i * (-p.2) i) from by fun_prop))
    exact (f'.val.continuous.comp continuous_fst).mul
      (((Complex.continuous_conj.comp k.val.continuous).comp continuous_snd).mul
        (hk.mul (g.val.continuous.comp continuous_snd)))
  have hs : HasCompactSupport (fun p : X × X ↦ f'.val p.1 *
      ((starRingEnd ℂ) (k.val p.2) *
        (localFourierKernel F n ψ hψ (-p.2) p.1 * g.val p.2))) := by
    apply HasCompactSupport.of_support_subset_isCompact (f'.property.prod k.property)
    intro p hp
    exact ⟨subset_tsupport _ (fun hz ↦ hp (by simp [hz])),
      subset_tsupport _ (fun hz ↦ hp (by simp [hz]))⟩
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  apply integral_congr_ae
  filter_upwards [] with z
  calc
    _ = (starRingEnd ℂ) (k.val z) *
        ((∫ a, localFourierKernel F n ψ hψ (-z) a * f'.val a ∂μ) * g.val z) := by
      simp_rw [← integral_mul_const, ← integral_const_mul]
      congr 1
      funext a
      ring
    _ = (starRingEnd ℂ) (k.val z) * (f.val z * g.val z) := by
      have hi := localFourierOperator_sq F n ψ hψ f (-z)
      simpa only [localFourierOperator_apply, localFourierIntegral, neg_neg, f'] using congrArg (fun c : ℂ ↦
        (starRingEnd ℂ) (k.val z) * (c * g.val z)) hi
    _ = _ := rfl

/-- Compact translation averaging, with the same self-dual Haar measure. -/
def schwartzConvolutionL2 (f : SchwartzBruhat X) : LocalL2 F n →L[ℂ] LocalL2 F n :=
  integratedSchrodinger F n ψ hψ (localTranslationParameter F n)
    (localTranslationParameter_continuous F n) f

omit [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] in
/-- A compact open cutoff can equal one on all relevant differences of two test supports. -/
theorem exists_schwartz_difference_cutoff (f g : SchwartzBruhat X) :
    ∃ h : SchwartzBruhat X, ∀ x y, f.val x ≠ 0 → g.val y ≠ 0 → h.val (x - y) = 1 := by
  have hc := (f.property.prod g.property).image
    (continuous_fst.sub continuous_snd : Continuous (fun p : X × X ↦ p.1 - p.2))
  obtain ⟨r, hr, hb⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨gaussianCutoff F n r hr, ?_⟩
  intro x y hx hy
  rw [gaussianCutoff_apply, if_pos]
  exact hb _ ⟨(x, y), ⟨subset_tsupport f.val hx, subset_tsupport g.val hy⟩, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Multiplication, averaging and multiplication give the exact rank-one operator. -/
theorem schwartz_rankOne_factorization (f g h : SchwartzBruhat X)
    (hh : ∀ x y, f.val x ≠ 0 → g.val y ≠ 0 → h.val (x - y) = 1) :
    (schwartzMultiplicationL2 F n ψ hψ f).comp
      ((schwartzConvolutionL2 F n ψ hψ h).comp
        (schwartzMultiplicationL2 F n ψ hψ (schwartzConjugate F n g))) =
      InnerProductSpace.rankOne ℂ (ι f) (ι g) := by
  apply DFunLike.coe_injective
  apply localL2_ext F n
    ((schwartzMultiplicationL2 F n ψ hψ f).comp
      ((schwartzConvolutionL2 F n ψ hψ h).comp
        (schwartzMultiplicationL2 F n ψ hψ (schwartzConjugate F n g)))).continuous
    (InnerProductSpace.rankOne ℂ (ι f) (ι g)).continuous
  intro u
  apply (schwartzToL2_denseRange μ).eq_of_inner_right ℂ
  intro k
  let v := schwartzMul (schwartzConjugate F n g).val u
  let M := schwartzMultiplicationL2 F n ψ hψ f
  have hi := integratedSchrodinger_integrable F n ψ hψ
    (localTranslationParameter F n) (localTranslationParameter_continuous F n) h (ι v)
  simp only [ContinuousLinearMap.comp_apply, schwartzMultiplicationL2_apply_test,
    InnerProductSpace.rankOne_apply, inner_smul_right]
  change inner ℂ (ι k) (M (∫ a, h.val a • ρ (localTranslationParameter F n a) (ι v) ∂μ)) = _
  rw [← M.integral_comp_comm hi, ← integral_inner (M.integrable_comp hi)]
  simp only [map_smul, localSchrodingerL2_apply_test]
  change (∫ a, inner ℂ (ι k) (h.val a •
    schwartzMultiplicationL2 F n ψ hψ f
      (ι (localSchrodinger F n ψ hψ (localTranslationParameter F n a) v))) ∂μ) = _
  simp only [schwartzMultiplicationL2_apply_test, inner_smul_right, schwartzToL2_inner]
  have hp (a z : X) : (schwartzMul f.val
      (localSchrodinger F n ψ hψ (localTranslationParameter F n a) v)).val z =
      f.val z * ((starRingEnd ℂ) (g.val (z - a)) * u.val (z - a)) := by
    change f.val z * (localSchrodinger F n ψ hψ (localTranslationParameter F n a) v).val z = _
    simp [localSchrodinger_apply, localTranslationParameter, v, schwartzMul,
      schwartzConjugate, dotProduct]
  simp_rw [hp]
  have hc : Continuous (fun p : X × X ↦ h.val p.1 *
      ((starRingEnd ℂ) (k.val p.2) * (f.val p.2 *
        ((starRingEnd ℂ) (g.val (p.2 - p.1)) * u.val (p.2 - p.1))))) := by
    exact (h.val.continuous.comp continuous_fst).mul
      ((Complex.continuous_conj.comp (k.val.continuous.comp continuous_snd)).mul
        ((f.val.continuous.comp continuous_snd).mul
          ((Complex.continuous_conj.comp
            (g.val.continuous.comp (continuous_snd.sub continuous_fst))).mul
              (u.val.continuous.comp (continuous_snd.sub continuous_fst)))))
  have hs : HasCompactSupport (fun p : X × X ↦ h.val p.1 *
      ((starRingEnd ℂ) (k.val p.2) * (f.val p.2 *
        ((starRingEnd ℂ) (g.val (p.2 - p.1)) * u.val (p.2 - p.1))))) := by
    apply HasCompactSupport.of_support_subset_isCompact (h.property.prod k.property)
    intro p hp
    exact ⟨subset_tsupport _ (fun hz ↦ hp (by simp [hz])),
      subset_tsupport _ (fun hz ↦ hp (by simp [hz]))⟩
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  apply integral_congr_ae
  filter_upwards [] with z
  calc
    _ = ∫ a, (starRingEnd ℂ) (k.val z) * f.val z *
        ((starRingEnd ℂ) (g.val (z - a)) * u.val (z - a)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with a
      by_cases hf : f.val z = 0
      · simp [hf]
      by_cases hg : g.val (z - a) = 0
      · simp [hg]
      have he := hh z (z - a) hf hg
      have he' : h.val a = 1 := by simpa using he
      rw [he']
      ring
    _ = (starRingEnd ℂ) (k.val z) * f.val z *
        ∫ a, (starRingEnd ℂ) (g.val (z - a)) * u.val (z - a) ∂μ := integral_const_mul _ _
    _ = (starRingEnd ℂ) (k.val z) * f.val z *
        ∫ y, (starRingEnd ℂ) (g.val y) * u.val y ∂μ := by
      rw [integral_sub_left_eq_self (fun y : X ↦ (starRingEnd ℂ) (g.val y) * u.val y) μ z]
    _ = _ := by ring

/-- Every bounded Schrödinger intertwiner commutes with all rank-one test operators. -/
theorem schrodinger_commute_rankOne (T : LocalL2 F n →L[ℂ] LocalL2 F n)
    (hT : ∀ (h : LocalHeisenberg F n) (u : LocalL2 F n), T (ρ h u) = ρ h (T u))
    (f g : SchwartzBruhat X) (u : LocalL2 F n) :
    T (inner ℂ (ι g) u • ι f) = inner ℂ (ι g) (T u) • ι f := by
  obtain ⟨h, hh⟩ := exists_schwartz_difference_cutoff F n f g
  have hc (e : X → LocalHeisenberg F n) (he : Continuous e) (w : SchwartzBruhat X)
      (v : LocalL2 F n) := integratedSchrodinger_commute F n ψ hψ T hT e he w v
  have hm (w : SchwartzBruhat X) (v : LocalL2 F n) :
      T (schwartzMultiplicationL2 F n ψ hψ w v) =
        schwartzMultiplicationL2 F n ψ hψ w (T v) := hc _ _ _ _
  have ht (w : SchwartzBruhat X) (v : LocalL2 F n) :
      T (schwartzConvolutionL2 F n ψ hψ w v) =
        schwartzConvolutionL2 F n ψ hψ w (T v) := hc _ _ _ _
  have he := schwartz_rankOne_factorization F n ψ hψ f g h hh
  have hap (v : LocalL2 F n) := congrArg (fun A : LocalL2 F n →L[ℂ] LocalL2 F n ↦ A v) he
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply] at hap
  rw [← hap, hm, ht, hm, hap]

/-- Schur's scalarity conclusion on the actual full L² Hilbert space. -/
theorem localSchrodinger_commutant_scalar (T : LocalL2 F n →L[ℂ] LocalL2 F n)
    (hT : ∀ (h : LocalHeisenberg F n) (u : LocalL2 F n), T (ρ h u) = ρ h (T u)) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (LocalL2 F n) := by
  let v := ι (latticeDelta F n 0).val
  have hv : v ≠ 0 := schwartzToL2_delta_ne_zero F n
  have hd : inner ℂ v v ≠ 0 := inner_self_ne_zero.mpr hv
  let c := (inner ℂ v v)⁻¹ * inner ℂ v (T v)
  refine ⟨c, ?_⟩
  apply DFunLike.coe_injective
  apply localL2_ext F n T.continuous (c • ContinuousLinearMap.id ℂ (LocalL2 F n)).continuous
  intro f
  have he := schrodinger_commute_rankOne F n ψ hψ T hT f (latticeDelta F n 0).val v
  change T (inner ℂ v v • ι f) = inner ℂ v (T v) • ι f at he
  rw [map_smul] at he
  have hi := congrArg (fun w : LocalL2 F n ↦ (inner ℂ v v)⁻¹ • w) he
  change T (ι f) = c • ι f
  simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using hi

/-- The unitary commutant consists exactly of unit-modulus scalar operators. -/
theorem localSchrodingerCommutant_eq_scalar
    (U : unitary (LocalL2 F n →L[ℂ] LocalL2 F n))
    (hU : U ∈ localSchrodingerCommutant F ψ hψ n) :
    ∃ c : unitary ℂ, U = localIntertwinerOperator F n ψ hψ
      (localIntertwinerScalar F n ψ hψ c) := by
  obtain ⟨c, hc⟩ := localSchrodinger_commutant_scalar F n ψ hψ
    (U : LocalL2 F n →L[ℂ] LocalL2 F n) (by
      intro h u
      have he := hU (localSchrodingerL2Unitary F n ψ hψ h) ⟨h, rfl⟩
      exact (congrArg (fun V : unitary (LocalL2 F n →L[ℂ] LocalL2 F n) ↦
        (V : LocalL2 F n →L[ℂ] LocalL2 F n) u) he).symm)
  have hn : ‖c‖ = 1 := by
    have he := Unitary.norm_map U (ι (latticeDelta F n 0).val)
    rw [hc] at he
    change ‖c • ι (latticeDelta F n 0).val‖ = ‖ι (latticeDelta F n 0).val‖ at he
    rw [norm_smul] at he
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr (schwartzToL2_delta_ne_zero F n)))
      (he.trans (one_mul _).symm)
  refine ⟨⟨c, ?_⟩, ?_⟩
  · rw [Unitary.mem_iff_star_mul_self]
    change (starRingEnd ℂ) c * c = 1
    rw [Complex.conj_mul', hn]
    norm_num
  · apply Subtype.ext
    exact hc

/-- The ambient projection kernel is precisely the existing scalar circle embedding. -/
theorem localIntertwinerProjection_ker_eq_scalar_range :
    (localIntertwinerProjection F n ψ hψ).ker = (localIntertwinerScalar F n ψ hψ).range := by
  ext a
  constructor
  · intro ha
    obtain ⟨c, hc⟩ := localSchrodingerCommutant_eq_scalar F n ψ hψ
      (localIntertwinerOperator F n ψ hψ a)
      ((localIntertwinerProjection_eq_one_iff F ψ hψ n a).mp ha)
    exact ⟨c, localIntertwinerOperator_injective F ψ hψ n hc.symm⟩
  · rintro ⟨c, rfl⟩
    exact localIntertwinerScalar_projection F n ψ hψ c

/-- Every element of the actual derived kernel is a scalar intertwining pair. -/
theorem derivedIntertwinerKernel_scalar (a : localIntertwinerDerived F n ψ hψ)
    (ha : derivedIntertwinerProjection F n ψ hψ a = 1) :
    ∃ c : unitary ℂ, a.val = localIntertwinerScalar F n ψ hψ c := by
  have hm : a.val ∈ (localIntertwinerProjection F n ψ hψ).ker := ha
  rw [localIntertwinerProjection_ker_eq_scalar_range] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, hc.symm⟩

/-- The actual derived kernel is central; its cardinality requires a further theorem. -/
theorem derivedIntertwinerKernel_central (a : localIntertwinerDerived F n ψ hψ)
    (ha : derivedIntertwinerProjection F n ψ hψ a = 1)
    (b : localIntertwinerDerived F n ψ hψ) : Commute a b := by
  obtain ⟨c, hc⟩ := derivedIntertwinerKernel_scalar F n ψ hψ a ha
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  rw [hc]
  exact localIntertwinerScalar_central F n ψ hψ c b.val

end
end Char2Theta.Dyadic

/-!
## Basic identities for the local Weil index

Negating a quadratic form conjugates its Gaussian integral and Weil index. The Weil index
is invariant under invertible linear changes. In rank one it therefore depends only on the square class of the coefficient.
All identities use the existing oscillatory integral and positive Haar normalization.
-/

namespace Char2Theta.Dyadic
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

namespace LocalQuadraticDatum
variable {F n}

/-- Negating a quadratic form also negates its polar equivalence. -/
def neg (D : LocalQuadraticDatum F n) : LocalQuadraticDatum F n where
  form := -D.form
  polarEquiv := D.polarEquiv.trans (LinearEquiv.neg F)
  map_add x y := by
    simp only [QuadraticMap.neg_apply, LinearEquiv.trans_apply, LinearEquiv.neg_apply,
      D.map_add, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring

/-- Pullback of nondegenerate quadratic data along an invertible linear change. -/
def congr (D : LocalQuadraticDatum F n) (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    LocalQuadraticDatum F n where
  form := D.form.comp e.toLinearMap
  polarEquiv := (e.trans D.polarEquiv).trans (linearTranspose F n e)
  map_add x y := by
    change D.form (e (x + y)) = D.form (e x) + D.form (e y) +
      2 * ∑ i, x i * linearTranspose F n e (D.polarEquiv (e y)) i
    rw [e.map_add, D.map_add, dot_linearTranspose]

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
/-- The dual form transforms by the inverse transpose. -/
theorem congr_dualForm (D : LocalQuadraticDatum F n)
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (D.congr e).dualForm = D.dualForm.comp (linearTranspose F n e).symm.toLinearMap := by
  ext x
  simp [LocalQuadraticDatum.congr, LocalQuadraticDatum.dualForm]

end LocalQuadraticDatum

omit [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] in
/-- Coordinate transpose is involutive. -/
theorem linearTranspose_involutive (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearTranspose F n (linearTranspose F n e) = e := by
  apply LinearEquiv.ext
  intro x
  apply dotProduct_eq
  intro y
  rw [dot_linearTranspose_left]
  exact dot_linearTranspose F n e x y

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
local notation "μ" => latticeFourierHaar F n

/-- Reflection has unit Haar scale. -/
theorem linearChangeScale_neg :
    linearChangeScale F n (LinearEquiv.neg F : (Fin n → F) ≃ₗ[F] (Fin n → F)) = 1 := by
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.neg F
  have he : e.trans e = LinearEquiv.refl F _ := by ext x; simp [e]
  have h := linearChangeScale_trans F n e e
  rw [he] at h
  have hr : linearChangeScale F n (LinearEquiv.refl F _) = 1 := by
    simp [linearChangeScale]
  rw [hr] at h
  have hp := linearChangeScale_pos F n e
  change linearChangeScale F n e = 1
  nlinarith

/-- Transpose preserves the positive Haar scale. -/
theorem linearChangeScale_transpose (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    linearChangeScale F n (linearTranspose F n e) = linearChangeScale F n e := by
  have h := linearChangeScale_mul_inverseTranspose F n e
  rw [linearTranspose_symm, linearChangeScale_symm] at h
  have hn := (linearChangeScale_pos F n (linearTranspose F n e)).ne'
  field_simp at h
  exact h.symm

variable (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Negating the phase conjugates its stabilized Gaussian integral. -/
theorem localGaussianIntegral_neg (D : LocalQuadraticDatum F n) :
    localGaussianIntegral F n ψ hψ D.neg =
      (starRingEnd ℂ) (localGaussianIntegral F n ψ hψ D) := by
  obtain ⟨R, hR, hD⟩ := gaussianTruncation_stabilizes F n ψ hψ D
  obtain ⟨S, hS, hN⟩ := gaussianTruncation_stabilizes F n ψ hψ D.neg
  have hr : 0 < max R S := lt_max_of_lt_left hR
  rw [← hN (max R S) (le_max_right _ _) hr,
    ← hD (max R S) (le_max_left _ _) hr]
  unfold gaussianTruncation gaussianFunctional
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  change (ψ (-D.form x) : ℂ) * (gaussianCutoff F n (max R S) hr).val x = _
  rw [ψ.map_neg_eq_inv, Units.val_inv_eq_inv_val,
    Complex.inv_eq_conj (norm_character_of_hasConductorFour F ψ hψ _)]
  simp only [gaussianCutoff_apply]
  split_ifs <;> simp

/-- The oscillatory Weil index of the negative form is its complex conjugate. -/
theorem localWeilIndex_neg (D : LocalQuadraticDatum F n) :
    localWeilIndex F n ψ hψ D.neg = (starRingEnd ℂ) (localWeilIndex F n ψ hψ D) := by
  change (linearChangeScale F n (D.polarEquiv.trans (LinearEquiv.neg F)) : ℂ) *
    localGaussianIntegral F n ψ hψ D.neg =
      (starRingEnd ℂ) ((linearChangeScale F n D.polarEquiv : ℂ) *
        localGaussianIntegral F n ψ hψ D)
  rw [linearChangeScale_trans, linearChangeScale_neg, mul_one,
    localGaussianIntegral_neg, map_mul, Complex.conj_ofReal]

/-- Opposite nondegenerate forms have reciprocal Weil indices. -/
theorem localWeilIndex_mul_neg (D : LocalQuadraticDatum F n) :
    localWeilIndex F n ψ hψ D * localWeilIndex F n ψ hψ D.neg = 1 := by
  rw [localWeilIndex_neg, Complex.mul_conj', norm_localWeilIndex]
  norm_num

/-- Change of variables for the quadratic functional, with the positive square-root factor. -/
theorem gaussianFunctional_linearChange (Q : QuadraticForm F (Fin n → F))
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (f : SchwartzBruhat (Fin n → F)) :
    (linearChangeScale F n e : ℂ) *
      gaussianFunctional F n ψ (Q.comp e.toLinearMap) (linearChange F n e f) =
        gaussianFunctional F n ψ Q f := by
  unfold gaussianFunctional
  simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe, linearChange_apply]
  simp_rw [mul_left_comm _ (linearChangeScale F n e : ℂ)]
  rw [integral_const_mul, ← mul_assoc, ← pow_two, ← Complex.ofReal_pow,
    linearChangeScale_sq]
  exact linearHaarModulus_integral F n e (fun x ↦ (ψ (Q x) : ℂ) * f.val x)

/-- The unnormalized Gaussian integral transforms by the full inverse Haar modulus. -/
theorem localGaussianIntegral_congr (D : LocalQuadraticDatum F n)
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (linearHaarModulus F n e : ℂ) * localGaussianIntegral F n ψ hψ (D.congr e) =
      localGaussianIntegral F n ψ hψ D := by
  let t := linearTranspose F n e.symm
  have ht : linearTranspose F n t.symm = e := by
    simp [t, linearTranspose_symm, linearTranspose_involutive]
  have hd : -(D.congr e).dualForm = (-D.dualForm).comp t.toLinearMap := by
    ext x
    simp [LocalQuadraticDatum.congr_dualForm, t, linearTranspose_symm]
  let f := (linearChange F n t).symm (gaussianReference F n ψ hψ (D.congr e))
  have hf : linearChange F n t f = gaussianReference F n ψ hψ (D.congr e) :=
    (linearChange F n t).apply_symm_apply _
  have h := gaussianFunctional_linearChange F n ψ D.form e
    (localFourierOperator F n ψ hψ μ f)
  have hfourier := localFourier_linearChange F n ψ hψ t f
  rw [ht] at hfourier
  change (linearChangeScale F n e : ℂ) *
    gaussianFunctional F n ψ (D.congr e).form
      (linearChange F n e (localFourierOperator F n ψ hψ μ f)) = _ at h
  rw [← hfourier, gaussian_fourier_duality, gaussian_fourier_duality] at h
  have hdual := gaussianFunctional_linearChange F n ψ (-D.dualForm) t f
  rw [← hd] at hdual
  rw [← hdual, hf] at h
  have hc : (linearChangeScale F n e : ℂ) * localGaussianIntegral F n ψ hψ (D.congr e) =
      localGaussianIntegral F n ψ hψ D * (linearChangeScale F n t : ℂ) := by
    apply mul_right_cancel₀ (gaussianReference_integral_ne_zero F n ψ hψ (D.congr e))
    simpa only [mul_assoc] using h
  have hs : (linearChangeScale F n e : ℂ) * (linearChangeScale F n t : ℂ) = 1 := by
    exact_mod_cast linearChangeScale_mul_inverseTranspose F n e
  have he : (linearHaarModulus F n e : ℂ) = (linearChangeScale F n e : ℂ) ^ 2 := by
    exact_mod_cast (linearChangeScale_sq F n e).symm
  rw [he, pow_two, mul_assoc, hc]
  calc
    _ = localGaussianIntegral F n ψ hψ D *
      ((linearChangeScale F n e : ℂ) * (linearChangeScale F n t : ℂ)) := by ring
    _ = _ := by rw [hs, mul_one]

/-- The normalized Weil index is invariant under invertible linear changes. -/
theorem localWeilIndex_congr (D : LocalQuadraticDatum F n)
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    localWeilIndex F n ψ hψ (D.congr e) = localWeilIndex F n ψ hψ D := by
  have hs : linearChangeScale F n (D.congr e).polarEquiv =
      linearChangeScale F n D.polarEquiv * (linearHaarModulus F n e : ℝ) := by
    change linearChangeScale F n ((e.trans D.polarEquiv).trans (linearTranspose F n e)) = _
    rw [linearChangeScale_trans, linearChangeScale_trans, linearChangeScale_transpose,
      ← linearChangeScale_sq]
    ring
  simp only [localWeilIndex, hs, Complex.ofReal_mul]
  change (linearChangeScale F n D.polarEquiv : ℂ) *
    (linearHaarModulus F n e : ℂ) * localGaussianIntegral F n ψ hψ (D.congr e) = _
  rw [mul_assoc, localGaussianIntegral_congr]

/-- Multiplying the coefficient by a square does not change a scalar Weil index. -/
theorem localWeilIndex_scalar_mul_sq (a b : Fˣ) :
    localWeilIndex F n ψ hψ (scalarQuadraticDatum F n (a * b ^ 2)) =
      localWeilIndex F n ψ hψ (scalarQuadraticDatum F n a) := by
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.smulOfUnit b
  have ht : linearTranspose F n e = e := by
    apply LinearEquiv.ext
    intro x
    apply dotProduct_eq
    intro y
    rw [dot_linearTranspose_left]
    change dotProduct x ((b : F) • y) = dotProduct ((b : F) • x) y
    rw [dotProduct_smul, smul_dotProduct]
  have he : (scalarQuadraticDatum F n a).congr e =
      scalarQuadraticDatum F n (a * b ^ 2) := by
    apply LocalQuadraticDatum.ext
    · ext x
      change (a : F) * standardLocalQuadraticForm F n ((b : F) • x) =
        ((a : F) * (b : F) ^ 2) * standardLocalQuadraticForm F n x
      rw [QuadraticMap.map_smul]
      simp only [smul_eq_mul]
      ring
    · change (e.trans (LinearEquiv.smulOfUnit a)).trans (linearTranspose F n e) =
        LinearEquiv.smulOfUnit (a * b ^ 2)
      rw [ht]
      ext x i
      change (b : F) * ((a : F) * ((b : F) * x i)) =
        ((a : F) * (b : F) ^ 2) * x i
      ring
  rw [← he]
  exact localWeilIndex_congr F n ψ hψ (scalarQuadraticDatum F n a) e

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The normalized rank-one index is a function of the coefficient's square class. -/
theorem normalizedRankOneWeilIndex_mul_sq (a b : Fˣ) :
    normalizedRankOneWeilIndex F ψ hψ (a * b ^ 2) =
      normalizedRankOneWeilIndex F ψ hψ a := by
  simp only [normalizedRankOneWeilIndex, localWeilIndex_scalar_mul_sq]

/-- A square coefficient has normalized rank-one Weil index one. -/
theorem normalizedRankOneWeilIndex_sq (a : Fˣ) :
    normalizedRankOneWeilIndex F ψ hψ (a ^ 2) = 1 := by
  simpa using (normalizedRankOneWeilIndex_mul_sq F ψ hψ 1 a).trans
    (normalizedRankOneWeilIndex_one F ψ hψ)

end
end Char2Theta.Dyadic


/-! ## Products of rank-one Gaussian integrals -/

namespace Char2Theta.Dyadic
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

/-- Each coordinate is regarded as a one-dimensional vector, without changing its value. -/
def rankOnePiEquiv : (Fin n → F) ≃L[F] (Fin n → (Fin 1 → F)) where
  toFun x i _ := x i
  invFun y i := y i 0
  left_inv x := rfl
  right_inv y := by ext i j; have hj : j = 0 := Subsingleton.elim _ _; subst j; rfl
  map_add' x y := rfl
  map_smul' a x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A diagonal nondegenerate form with unit coefficients. -/
def diagonalQuadraticDatum (a : Fin n → Fˣ) : LocalQuadraticDatum F n where
  form := QuadraticMap.weightedSumSquares F (fun i ↦ (a i : F))
  polarEquiv := LinearEquiv.piCongrRight (fun i ↦ LinearEquiv.smulOfUnit (a i))
  map_add x y := by
    simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
    change (∑ i, (a i : F) * ((x i + y i) * (x i + y i))) =
      (∑ i, (a i : F) * (x i * x i)) + (∑ i, (a i : F) * (y i * y i)) +
      2 * ∑ i, x i * ((a i : F) * y i)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- The lattice normalization factors into its one-coordinate normalizations. -/
theorem latticeFourierScale_rankOne_pow :
    latticeFourierScale F n = latticeFourierScale F 1 ^ n := by
  simp only [latticeFourierScale, latticeLabelCard, Fintype.card_fun, Fintype.card_fin,
    pow_one, Nat.cast_pow, inv_pow]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]

/-- The self-dual Haar measure is the coordinate product of the rank-one measures. -/
theorem latticeFourierHaar_rankOnePi_map :
    (Measure.pi (fun _ : Fin n ↦ latticeFourierHaar F 1)).map (rankOnePiEquiv F n).symm =
      latticeFourierHaar F n := by
  let ν := Measure.pi (fun _ : Fin n ↦ latticeFourierHaar F 1)
  let e := rankOnePiEquiv F n
  haveI : ν.IsAddHaarMeasure := by
    dsimp [ν]
    exact Measure.pi.isAddHaarMeasure _
  haveI : (ν.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  apply latticeFourierHaar_unique
  rw [Measure.map_apply e.symm.continuous.measurable (multipleLattice_isOpen F n 2 (by decide)).measurableSet]
  have hp : e.symm ⁻¹' (multipleLattice F n 2 : Set (Fin n → F)) =
      Set.univ.pi (fun _ : Fin n ↦ (multipleLattice F 1 2 : Set (Fin 1 → F))) := by
    ext y
    simp only [Set.mem_preimage, multipleLattice, Set.mem_setOf_eq,
      Set.mem_univ_pi]
    change (∀ i, y i 0 ∈ multiples (Integers F).toSubring 2) ↔
      ∀ i, ∀ j : Fin 1, y i j ∈ multiples (Integers F).toSubring 2
    constructor
    · intro h i j
      have hj : j = 0 := Subsingleton.elim _ _
      simpa [hj] using h i
    · intro h i; exact h i 0
  rw [hp, Measure.pi_pi]
  simp only [latticeFourierHaar_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (latticeFourierScale_pos F 1).le, latticeFourierScale_rankOne_pow F n]

/-- Fubini with exactly the existing self-dual Haar normalizations. -/
theorem integral_rankOnePi_prod (f : Fin n → (Fin 1 → F) → ℂ) :
    (∫ x, ∏ i, f i ((rankOnePiEquiv F n) x i) ∂latticeFourierHaar F n) =
      ∏ i, ∫ x, f i x ∂latticeFourierHaar F 1 := by
  let e := rankOnePiEquiv F n
  rw [← latticeFourierHaar_rankOnePi_map F n]
  change (∫ x, ∏ i, f i (e x i) ∂(Measure.pi (fun _ : Fin n ↦ latticeFourierHaar F 1)).map
    e.symm.toHomeomorph) = _
  rw [e.symm.toHomeomorph.measurableEmbedding.integral_map]
  change (∫ x, ∏ i, f i (e (e.symm x) i) ∂Measure.pi
    (fun _ : Fin n ↦ latticeFourierHaar F 1)) = _
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ latticeFourierHaar F 1) f)

variable (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- A diagonal Gaussian integral over a closed ball factors coordinatewise. -/
theorem gaussianTruncation_diagonal (a : Fin n → Fˣ) (r : ℝ) (hr : 0 < r) :
    gaussianTruncation F n ψ (diagonalQuadraticDatum F n a).form r hr =
      ∏ i, gaussianTruncation F 1 ψ (scalarQuadraticDatum F 1 (a i)).form r hr := by
  classical
  unfold gaussianTruncation gaussianFunctional
  rw [← integral_rankOnePi_prod F n (fun i x ↦
    (ψ ((scalarQuadraticDatum F 1 (a i)).form x) : ℂ) *
      (gaussianCutoff F 1 r hr).val x)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hphase : (ψ ((diagonalQuadraticDatum F n a).form x) : ℂ) =
      ∏ i, (ψ ((scalarQuadraticDatum F 1 (a i)).form (rankOnePiEquiv F n x i)) : ℂ) := by
    simp only [diagonalQuadraticDatum, QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul, scalarQuadraticDatum, QuadraticMap.smul_apply,
      standardLocalQuadraticForm_apply, Fin.sum_univ_one]
    change (ψ (∑ i, (a i : F) * (x i * x i)) : ℂ) =
      ∏ i, (ψ ((a i : F) * (x i) ^ 2) : ℂ)
    simp only [pow_two]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, Units.val_mul, ih]
  rw [hphase, Finset.prod_mul_distrib]
  congr 1
  simp only [gaussianCutoff_apply]
  change (if ‖x‖ ≤ r then (1 : ℂ) else 0) =
    ∏ i, if ‖fun _ : Fin 1 ↦ x i‖ ≤ r then 1 else 0
  simp only [pi_norm_const, Fintype.prod_ite_zero, Finset.prod_const_one,
    pi_norm_le_iff_of_nonneg hr.le]

/-- Stabilization respects the finite coordinate product. -/
theorem localGaussianIntegral_diagonal (a : Fin n → Fˣ) :
    localGaussianIntegral F n ψ hψ (diagonalQuadraticDatum F n a) =
      ∏ i, localGaussianIntegral F 1 ψ hψ (scalarQuadraticDatum F 1 (a i)) := by
  have hd := localGaussianIntegral_eventually_eq F n ψ hψ (diagonalQuadraticDatum F n a)
  have hi := Filter.eventually_all.mpr
    (fun i ↦ localGaussianIntegral_eventually_eq F 1 ψ hψ (scalarQuadraticDatum F 1 (a i)))
  obtain ⟨r, hr, hdr, hir⟩ := (eventually_gt_atTop (0 : ℝ) |>.and (hd.and hi)).exists
  dsimp only at hdr hir
  rw [← hdr, ← gaussianTruncation_eq_setIntegral F n ψ _ r hr,
    gaussianTruncation_diagonal]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianTruncation_eq_setIntegral]
  exact hir i

omit [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)] in
/-- The positive Haar factor divides out exactly the norm of the Gaussian integral. -/
theorem localWeilIndex_eq_div_norm (D : LocalQuadraticDatum F n) :
    localWeilIndex F n ψ hψ D =
      localGaussianIntegral F n ψ hψ D / (‖localGaussianIntegral F n ψ hψ D‖ : ℂ) := by
  rw [norm_localGaussianIntegral, Complex.ofReal_inv, div_inv_eq_mul,
    localWeilIndex, mul_comm]

/-- Orthogonal multiplicativity for diagonal nondegenerate quadratic forms. -/
theorem localWeilIndex_diagonal (a : Fin n → Fˣ) :
    localWeilIndex F n ψ hψ (diagonalQuadraticDatum F n a) =
      ∏ i, localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 (a i)) := by
  rw [localWeilIndex_eq_div_norm, localGaussianIntegral_diagonal]
  simp_rw [localWeilIndex_eq_div_norm]
  rw [norm_prod, Complex.ofReal_prod, Finset.prod_div_distrib]

end
end Char2Theta.Dyadic


/-! ## The split binary form -/

namespace Char2Theta.Dyadic
noncomputable section
open scoped BigOperators
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The scalar coefficient `-a` gives the conjugate oscillatory Weil index. -/
theorem localWeilIndex_scalar_neg (a : Fˣ) :
    localWeilIndex F n ψ hψ (scalarQuadraticDatum F n (-a)) =
      (starRingEnd ℂ) (localWeilIndex F n ψ hψ (scalarQuadraticDatum F n a)) := by
  have he : (scalarQuadraticDatum F n a).neg = scalarQuadraticDatum F n (-a) := by
    apply LocalQuadraticDatum.ext
    · ext x
      simp [LocalQuadraticDatum.neg, scalarQuadraticDatum]
    · ext x i
      change -((a : F) * x i) = (-(a : F)) * x i
      ring
  rw [← he, localWeilIndex_neg]

end

noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin 2 → F)] [BorelSpace (Fin 2 → F)]
  [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The split plane `a x₀² - a x₁²` has Weil index one. -/
theorem localWeilIndex_hyperbolic_diagonal (a : Fˣ) :
    localWeilIndex F 2 ψ hψ (diagonalQuadraticDatum F 2 ![a, -a]) = 1 := by
  rw [localWeilIndex_diagonal]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [localWeilIndex_scalar_neg, Complex.mul_conj', norm_localWeilIndex]
  norm_num

end
end Char2Theta.Dyadic


/-! ## Binary changes and the obstruction to multiplicativity of the squared index -/

namespace Char2Theta.Dyadic
noncomputable section
open scoped BigOperators
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F]

namespace LocalQuadraticDatum

omit [FiniteDimensional ℚ_[2] F] in
/-- In characteristic zero the quadratic form uniquely determines its polar equivalence. -/
theorem ext_form {n : ℕ} {D E : LocalQuadraticDatum F n} (h : D.form = E.form) : D = E := by
  apply LocalQuadraticDatum.ext h
  apply LinearEquiv.ext
  intro y
  apply dotProduct_eq
  intro x
  have hd := D.map_add x y
  have he := E.map_add x y
  rw [h] at hd
  have heq : (∑ i, x i * D.polarEquiv y i) = ∑ i, x i * E.polarEquiv y i := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
    linear_combination he - hd
  simpa only [dotProduct, mul_comm] using heq

end LocalQuadraticDatum

/-- The binary change sends `(x,y)` to `(x+b*y,x-a*y)`.
The condition `a+b ≠ 0` is exactly its invertibility condition. -/
def binaryDiagonalChange (a b : F) (hab : a + b ≠ 0) :
    (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) where
  toFun x := ![x 0 + b * x 1, x 0 - a * x 1]
  invFun y := ![(a * y 0 + b * y 1) / (a + b), (y 0 - y 1) / (a + b)]
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  right_inv y := by
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

omit [FiniteDimensional ℚ_[2] F] in
/-- Completing the square as an equality of the existing nondegenerate quadratic data. -/
theorem diagonalQuadraticDatum_binary_congr (a b s : Fˣ)
    (hs : (s : F) = (a : F) + (b : F)) :
    (diagonalQuadraticDatum F 2 ![a, b]).congr
      (binaryDiagonalChange F a b (hs ▸ s.ne_zero)) =
      diagonalQuadraticDatum F 2 ![s, a * b * s] := by
  apply LocalQuadraticDatum.ext_form F
  ext x
  simp only [LocalQuadraticDatum.congr, diagonalQuadraticDatum,
    QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
    Fin.sum_univ_two]
  change (a : F) * ((x 0 + (b : F) * x 1) * (x 0 + (b : F) * x 1)) +
      (b : F) * ((x 0 - (a : F) * x 1) * (x 0 - (a : F) * x 1)) =
    (s : F) * (x 0 * x 0) + ((a : F) * (b : F) * (s : F)) * (x 1 * x 1)
  rw [hs]
  ring

variable [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The proposed square character, as a function; multiplicativity is not assumed. -/
def rankOneWeilSquare (a : Fˣ) : ℂ := (normalizedRankOneWeilIndex F ψ hψ a) ^ 2

/-- The multiplicative defect of the existing normalized rank-one Weil index. -/
def rankOneWeilDefect (a b : Fˣ) : ℂ :=
  normalizedRankOneWeilIndex F ψ hψ a * normalizedRankOneWeilIndex F ψ hψ b /
    normalizedRankOneWeilIndex F ψ hψ (a * b)

@[simp] theorem rankOneWeilSquare_one : rankOneWeilSquare F ψ hψ 1 = 1 := by
  simp [rankOneWeilSquare]

/-- The proposed square character takes values on the unit circle. -/
theorem norm_rankOneWeilSquare (a : Fˣ) : ‖rankOneWeilSquare F ψ hψ a‖ = 1 := by
  simp [rankOneWeilSquare, norm_normalizedRankOneWeilIndex]

/-- The defect is also unitary. -/
theorem norm_rankOneWeilDefect (a b : Fˣ) : ‖rankOneWeilDefect F ψ hψ a b‖ = 1 := by
  simp [rankOneWeilDefect, norm_normalizedRankOneWeilIndex]

/-- Associativity gives the cocycle identity for the multiplicative defect. -/
theorem rankOneWeilDefect_cocycle (a b c : Fˣ) :
    rankOneWeilDefect F ψ hψ a b * rankOneWeilDefect F ψ hψ (a * b) c =
      rankOneWeilDefect F ψ hψ a (b * c) * rankOneWeilDefect F ψ hψ b c := by
  have hn (u : Fˣ) : normalizedRankOneWeilIndex F ψ hψ u ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_normalizedRankOneWeilIndex]; exact one_ne_zero)
  simp only [rankOneWeilDefect, mul_assoc]
  field_simp [hn]

/-- Opposite coefficients have trivial defect, by hyperbolic cancellation. -/
theorem rankOneWeilDefect_neg (a : Fˣ) : rankOneWeilDefect F ψ hψ a (-a) = 1 := by
  let g (u : Fˣ) := localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 u)
  let z := localWeilIndex F 1 ψ hψ (standardQuadraticDatum F 1)
  have hg (u : Fˣ) : g u ≠ 0 :=
    norm_ne_zero_iff.mp (by dsimp [g]; rw [norm_localWeilIndex]; exact one_ne_zero)
  have hz : z ≠ 0 :=
    norm_ne_zero_iff.mp (by dsimp [z]; rw [norm_localWeilIndex]; exact one_ne_zero)
  have hc (u : Fˣ) : g u * g (-u) = 1 := by
    dsimp [g]
    rw [localWeilIndex_scalar_neg, Complex.mul_conj', norm_localWeilIndex]
    norm_num
  have hzneg : z * g (-1) = 1 := by
    simpa only [g, scalarQuadraticDatum_one] using hc 1
  have hs : a * (-a) = (-1 : Fˣ) * a ^ 2 := by
    apply Units.ext
    simp
    ring
  have hcoef : g (a * (-a)) = g (-1) := by
    dsimp [g]
    rw [hs, localWeilIndex_scalar_mul_sq]
  change ((g a / z) * (g (-a) / z)) / (g (a * (-a)) / z) = 1
  rw [hcoef]
  calc
    _ = g a * g (-a) / (z * g (-1)) := by field_simp [hg, hz]
    _ = 1 := by rw [hc, hzneg]; norm_num

/-- Squaring the defect measures precisely the failure of multiplicativity of `h`. -/
theorem rankOneWeilSquare_mul_defect (a b : Fˣ) :
    rankOneWeilSquare F ψ hψ a * rankOneWeilSquare F ψ hψ b =
      rankOneWeilSquare F ψ hψ (a * b) * rankOneWeilDefect F ψ hψ a b ^ 2 := by
  have hn : normalizedRankOneWeilIndex F ψ hψ (a * b) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_normalizedRankOneWeilIndex]; exact one_ne_zero)
  simp only [rankOneWeilSquare, rankOneWeilDefect]
  field_simp

/-- The binary Gaussian relation obtained from an explicit invertible change of variables. -/
theorem localWeilIndex_binary_add (a b s : Fˣ) (hs : (s : F) = (a : F) + (b : F)) :
    localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 a) *
      localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 b) =
    localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 s) *
      localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 (a * b * s)) := by
  letI : MeasurableSpace (Fin 2 → F) := borel _
  letI : BorelSpace (Fin 2 → F) := ⟨rfl⟩
  have h := localWeilIndex_congr F 2 ψ hψ (diagonalQuadraticDatum F 2 ![a, b])
    (binaryDiagonalChange F a b (hs ▸ s.ne_zero))
  rw [diagonalQuadraticDatum_binary_congr F a b s hs,
    localWeilIndex_diagonal, localWeilIndex_diagonal] at h
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h.symm

/-- The defect satisfies the Steinberg relation for two nonzero coefficients summing to one. -/
theorem rankOneWeilDefect_add_eq_one (a b : Fˣ) (hab : (a : F) + (b : F) = 1) :
    rankOneWeilDefect F ψ hψ a b = 1 := by
  let g (u : Fˣ) := localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 u)
  let z := localWeilIndex F 1 ψ hψ (standardQuadraticDatum F 1)
  have hg (u : Fˣ) : g u ≠ 0 :=
    norm_ne_zero_iff.mp (by dsimp [g]; rw [norm_localWeilIndex]; exact one_ne_zero)
  have hz : z ≠ 0 :=
    norm_ne_zero_iff.mp (by dsimp [z]; rw [norm_localWeilIndex]; exact one_ne_zero)
  have h : g a * g b = z * g (a * b) := by
    simpa only [Units.val_one, mul_one, scalarQuadraticDatum_one] using
      localWeilIndex_binary_add F ψ hψ a b 1 hab.symm
  change ((g a / z) * (g b / z)) / (g (a * b) / z) = 1
  calc
    _ = (g a * g b) / (z * g (a * b)) := by field_simp [hg, hz]
    _ = 1 := by rw [h, div_self (mul_ne_zero hz (hg _))]

end

noncomputable section
open scoped BigOperators
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F]
  [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  [MeasurableSpace (Fin 4 → F)] [BorelSpace (Fin 4 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The four-dimensional Pfister form records the inverse of the rank-one defect. -/
theorem localWeilIndex_pfister_mul_defect (a b : Fˣ) :
    localWeilIndex F 4 ψ hψ (diagonalQuadraticDatum F 4 ![1, -a, -b, a * b]) *
      rankOneWeilDefect F ψ hψ a b = 1 := by
  let g (u : Fˣ) := localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 u)
  let z := localWeilIndex F 1 ψ hψ (standardQuadraticDatum F 1)
  have hg (u : Fˣ) : g u ≠ 0 :=
    norm_ne_zero_iff.mp (by dsimp [g]; rw [norm_localWeilIndex]; exact one_ne_zero)
  have hz : z ≠ 0 :=
    norm_ne_zero_iff.mp (by dsimp [z]; rw [norm_localWeilIndex]; exact one_ne_zero)
  have hc (u : Fˣ) : g (-u) * g u = 1 := by
    dsimp [g]
    rw [localWeilIndex_scalar_neg, Complex.conj_mul', norm_localWeilIndex]
    norm_num
  rw [localWeilIndex_diagonal, Fin.prod_univ_four]
  change g 1 * g (-a) * g (-b) * g (a * b) *
    (((g a / z) * (g b / z)) / (g (a * b) / z)) = 1
  have h1 : g 1 = z := by dsimp [g, z]; rw [scalarQuadraticDatum_one]
  rw [h1]
  calc
    _ = (g (-a) * g a) * (g (-b) * g b) := by field_simp [hg, hz]
    _ = 1 := by rw [hc, hc, one_mul]

/-- For each pair of coefficients, multiplicativity of `h` is equivalent to the
square-one formula for the associated four-dimensional Pfister Weil index.
This reduction does not assert either of these still-needed arithmetic conclusions. -/
theorem rankOneWeilSquare_mul_iff_pfister_sq (a b : Fˣ) :
    rankOneWeilSquare F ψ hψ (a * b) =
        rankOneWeilSquare F ψ hψ a * rankOneWeilSquare F ψ hψ b ↔
      localWeilIndex F 4 ψ hψ (diagonalQuadraticDatum F 4 ![1, -a, -b, a * b]) ^ 2 = 1 := by
  have hn : rankOneWeilSquare F ψ hψ (a * b) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_rankOneWeilSquare]; exact one_ne_zero)
  have hp := congrArg (fun z : ℂ ↦ z ^ 2) (localWeilIndex_pfister_mul_defect F ψ hψ a b)
  rw [mul_pow, one_pow] at hp
  rw [rankOneWeilSquare_mul_defect]
  constructor
  · intro h
    have hd : rankOneWeilDefect F ψ hψ a b ^ 2 = 1 :=
      mul_left_cancel₀ hn (h.symm.trans (mul_one _).symm)
    simpa only [hd, mul_one] using hp
  · intro h
    rw [h, one_mul] at hp
    rw [hp, mul_one]

end
end Char2Theta.Dyadic


/-! ## Local arithmetic for anisotropic quadratic forms -/

namespace Char2Theta.Dyadic
noncomputable section
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F]

/-- A small constant term gives a small root of `t² - t + c`.
Completeness and the ultrametric inequality supply the contraction. -/
theorem exists_small_quadratic_root (c : F) (hc : ‖c‖ < 1) :
    ∃ t : F, t ^ 2 - t + c = 0 ∧ ‖t‖ ≤ ‖c‖ := by
  let S := Metric.closedBall (0 : F) ‖c‖
  let f : F → F := fun t ↦ t ^ 2 + c
  have hmaps : Set.MapsTo f S S := by
    intro t ht
    have ht' : ‖t‖ ≤ ‖c‖ := by simpa [S, dist_zero_right] using ht
    have ht1 : ‖t‖ ≤ 1 := ht'.trans hc.le
    change dist (t ^ 2 + c) 0 ≤ ‖c‖
    rw [dist_zero_right]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le _ le_rfl
    rw [norm_pow]
    nlinarith [norm_nonneg t]
  have hcontract : ContractingWith ‖c‖₊ (hmaps.restrict f S S) := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul fun t u ↦ ?_⟩
    change dist (f t) (f u) ≤ ‖c‖ * dist (t : F) (u : F)
    have ht : ‖(t : F)‖ ≤ ‖c‖ := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right] using t.property
    have hu : ‖(u : F)‖ ≤ ‖c‖ := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right] using u.property
    rw [dist_eq_norm, dist_eq_norm]
    have heq : f t - f u = ((t : F) - u) * ((t : F) + u) := by dsimp [f]; ring
    rw [heq, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht hu)) (norm_nonneg _)
  obtain ⟨t, ht, hfixed, _⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps
    (show (0 : F) ∈ S by simp [S, norm_nonneg]) (edist_ne_top _ _)
  refine ⟨t, ?_, by simpa [S, dist_zero_right] using ht⟩
  have h : t ^ 2 + c = t := hfixed
  linear_combination h

variable {M : Type*} [AddCommGroup M] [Module F M]

/-- The polar form of an anisotropic quadratic form satisfies the nonarchimedean
Cauchy--Schwarz bound. The polar form here is `Q(x+y)-Q(x)-Q(y)`, without division by two. -/
theorem anisotropic_polar_norm_sq_le (Q : QuadraticForm F M) (hQ : Q.Anisotropic)
    (x y : M) : ‖QuadraticMap.polar Q x y‖ ^ 2 ≤ ‖Q x‖ * ‖Q y‖ := by
  by_contra! hlt
  let B := QuadraticMap.polar Q x y
  have hB : B ≠ 0 := by
    intro h
    have hnorm : ‖QuadraticMap.polar Q x y‖ = 0 := by
      change ‖B‖ = 0
      rw [h, norm_zero]
    rw [hnorm, zero_pow (by decide : 2 ≠ 0)] at hlt
    exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).not_gt hlt
  have hy : y ≠ 0 := by
    intro h
    apply hB
    simp [B, h]
  have hC : Q y ≠ 0 := fun h ↦ hy (hQ y h)
  let c := Q x * Q y / B ^ 2
  have hc : ‖c‖ < 1 := by
    dsimp [c]
    rw [norm_div, norm_mul, norm_pow]
    exact (div_lt_one (pow_pos (norm_pos_iff.mpr hB) 2)).mpr hlt
  obtain ⟨t, ht, htnorm⟩ := exists_small_quadratic_root F c hc
  let r := -(B / Q y) * t
  have hzero : Q (x + r • y) = 0 := by
    calc
      Q (x + r • y) = (B ^ 2 / Q y) * (t ^ 2 - t + c) := by
        rw [QuadraticMap.map_add Q x (r • y), Q.map_smul, Q.polar_smul_right]
        change Q x + (r * r) * Q y + r * B = _
        dsimp [r, c]
        field_simp
        ring
      _ = 0 := by rw [ht, mul_zero]
  have hxy : x = (-r) • y := by
    have h := hQ _ hzero
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left h
  have hrel : B = (-r) * (2 * Q y) := by
    change QuadraticMap.polar Q x y = _
    rw [hxy, Q.polar_smul_left, Q.polar_self]
    simp only [two_smul, smul_eq_mul]
    ring
  have hcancel : B * 1 = B * (2 * t) := by
    calc
      B * 1 = (-r) * (2 * Q y) := by simpa using hrel
      _ = B * (2 * t) := by dsimp [r]; field_simp
  have hone : (1 : F) = 2 * t := mul_left_cancel₀ hB hcancel
  have htwo : ‖(2 : F)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one F 2
  have hsmall : ‖2 * t‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg t) htwo).trans_lt (htnorm.trans_lt hc)
  rw [← hone, norm_one] at hsmall
  exact (lt_irrefl 1) hsmall

/-- The value norm of an anisotropic quadratic form is nonarchimedean.
This is a prerequisite for the local quaternion valuation argument, not the Pfister square formula. -/
theorem anisotropic_norm_add_le_max (Q : QuadraticForm F M) (hQ : Q.Anisotropic)
    (x y : M) : ‖Q (x + y)‖ ≤ max ‖Q x‖ ‖Q y‖ := by
  have hp := anisotropic_polar_norm_sq_le F Q hQ x y
  have hp' : ‖QuadraticMap.polar Q x y‖ ≤ max ‖Q x‖ ‖Q y‖ := by
    rcases le_total ‖Q x‖ ‖Q y‖ with h | h
    · rw [max_eq_right h]
      nlinarith [norm_nonneg (QuadraticMap.polar Q x y), norm_nonneg (Q y),
        mul_le_mul_of_nonneg_right h (norm_nonneg (Q y))]
    · rw [max_eq_left h]
      nlinarith [norm_nonneg (QuadraticMap.polar Q x y), norm_nonneg (Q x),
        mul_le_mul_of_nonneg_left h (norm_nonneg (Q x))]
  rw [QuadraticMap.map_add Q x y]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (IsUltrametricDist.norm_add_le_max _ _) hp')

end
end Char2Theta.Dyadic

/-!
## Schwartz–Bruhat action of every unitary intertwining pair

Symmetric shears generate the full symplectic group. Their operators and Fourier preserve
Schwartz–Bruhat functions; every other intertwiner with the same projection differs by a
unit-modulus scalar. This gives an unconditional action of the actual intertwining group,
and hence of its derived subgroup, on the original test-function space. Identifying the
derived group with the twofold metaplectic cover remains a separate kernel theorem.
-/

namespace Char2Theta.Dyadic
noncomputable section
open MeasureTheory

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

local notation "ι" => schwartzToL2 (latticeFourierHaar F n)
local notation "T" => localIntertwinerOperator F n ψ hψ
local notation "S" => SchwartzBruhat (Fin n → F)

set_option maxHeartbeats 2000000 in
/-- Every actual unitary intertwiner preserves the original test-function space. -/
theorem localIntertwiner_test_exists (a : LocalIntertwiner F n ψ hψ) (f : S) :
    ∃ g : S, ι g = (T a : LocalL2 F n →L[ℂ] LocalL2 F n) (ι f) := by
  let H : Submonoid (LocalIntertwiner F n ψ hψ) :=
    { carrier := {a | ∀ f : S, ∃ g : S, ι g = (T a : LocalL2 F n →L[ℂ] LocalL2 F n) (ι f)}
      one_mem' := by intro f; exact ⟨f, rfl⟩
      mul_mem' := fun {a b} ha hb f ↦ by
        obtain ⟨g, hg⟩ := hb f
        obtain ⟨k, hk⟩ := ha g
        refine ⟨k, (hk.trans (congrArg (T a : LocalL2 F n →L[ℂ] LocalL2 F n) hg)).trans ?_⟩
        exact congrArg (fun U : unitary (LocalL2 F n →L[ℂ] LocalL2 F n) ↦
          (U : LocalL2 F n →L[ℂ] LocalL2 F n) (ι f)) (map_mul T a b).symm }
  have hupper (Q : QuadraticForm F (Fin n → F)) : localIntertwinerUpper F n ψ hψ Q ∈ H := by
    intro f
    exact ⟨quadraticPhase F n ψ hψ Q f, (quadraticPhaseL2_apply_test F n ψ hψ Q f).symm⟩
  have hfourier : localIntertwinerFourier F n ψ hψ ∈ H := by
    intro f
    exact ⟨localFourierEquiv F n ψ hψ f, (localFourierL2_apply_test F n ψ hψ f).symm⟩
  have hinverse : (localIntertwinerFourier F n ψ hψ)⁻¹ ∈ H := by
    intro f
    refine ⟨(localFourierEquiv F n ψ hψ).symm f, ?_⟩
    change ι _ = (↑((localFourierL2Unitary F n ψ hψ)⁻¹) :
      LocalL2 F n →L[ℂ] LocalL2 F n) (ι f)
    rw [localFourierL2Unitary, ← map_inv]
    exact (localFourierL2_symm_apply_test F n ψ hψ f).symm
  have hlower (Q : QuadraticForm F (Fin n → F)) : localIntertwinerLower F n ψ hψ Q ∈ H :=
    H.mul_mem (H.mul_mem hinverse (hupper Q)) hfourier
  let p := (K F n).subtype.comp ((localIntertwinerProjection F n ψ hψ).comp H.subtype)
  have hu (B : Matrix (Fin n) (Fin n) F) (hB : B.IsSymm) :
      Matrix.fromBlocks 1 B 0 1 ∈ MonoidHom.mrange p := by
    refine ⟨⟨localIntertwinerUpper F n ψ hψ B.toBilin'.toQuadraticMap, hupper _⟩, ?_⟩
    exact symplecticQuadraticShear_matrix F n B hB
  have hl (B : Matrix (Fin n) (Fin n) F) (hB : B.IsSymm) :
      Matrix.fromBlocks 1 0 B 1 ∈ MonoidHom.mrange p := by
    refine ⟨⟨localIntertwinerLower F n ψ hψ (-B.toBilin'.toQuadraticMap), hlower _⟩, ?_⟩
    exact localIntertwinerLower_projection_matrix F n ψ hψ B hB
  obtain ⟨b, hb⟩ := symplectic_mem_of_upper_lower (MonoidHom.mrange p) hu hl
    (localIntertwinerProjection F n ψ hψ a)
  have hb' : localIntertwinerProjection F n ψ hψ b.val =
      localIntertwinerProjection F n ψ hψ a := Subtype.ext hb
  have hk : a * b.val⁻¹ ∈ (localIntertwinerProjection F n ψ hψ).ker := by
    change localIntertwinerProjection F n ψ hψ (a * b.val⁻¹) = 1
    simp [hb']
  rw [localIntertwinerProjection_ker_eq_scalar_range] at hk
  obtain ⟨c, hc⟩ := hk
  have ha : a = localIntertwinerScalar F n ψ hψ c * b.val := by rw [hc]; group
  obtain ⟨g, hg⟩ := b.property f
  refine ⟨(c : ℂ) • g, ?_⟩
  rw [ha, map_mul, map_smul]
  change (c : ℂ) • ι g = (c : ℂ) • (T b.val : LocalL2 F n →L[ℂ] LocalL2 F n) (ι f)
  rw [hg]

/-- Restriction through the injective embedding into the full L² space. -/
def localIntertwinerSchwartzMap (a : LocalIntertwiner F n ψ hψ) : S →ₗ[ℂ] S :=
  (LinearEquiv.ofInjective ι (schwartzToL2_injective _)).symm.toLinearMap.comp
    (((T a : LocalL2 F n →L[ℂ] LocalL2 F n).toLinearMap.comp ι).codRestrict
      (LinearMap.range ι) (fun f ↦ localIntertwiner_test_exists F n ψ hψ a f))

/-- The restricted action and the full L² operator agree under the original embedding. -/
theorem localIntertwinerSchwartzMap_toL2 (a : LocalIntertwiner F n ψ hψ) (f : S) :
    ι (localIntertwinerSchwartzMap F n ψ hψ a f) =
      (T a : LocalL2 F n →L[ℂ] LocalL2 F n) (ι f) := by
  exact LinearEquiv.ofInjective_symm_apply _ (h := schwartzToL2_injective _) _

/-- Restriction preserves the identity operator. -/
theorem localIntertwinerSchwartzMap_one :
    localIntertwinerSchwartzMap F n ψ hψ 1 = 1 := by
  apply LinearMap.ext
  intro f
  apply schwartzToL2_injective (latticeFourierHaar F n)
  rw [localIntertwinerSchwartzMap_toL2]
  simp

/-- Restriction preserves composition in the same order as the L² action. -/
theorem localIntertwinerSchwartzMap_mul (a b : LocalIntertwiner F n ψ hψ) :
    localIntertwinerSchwartzMap F n ψ hψ (a * b) =
      localIntertwinerSchwartzMap F n ψ hψ a * localIntertwinerSchwartzMap F n ψ hψ b := by
  apply LinearMap.ext
  intro f
  apply schwartzToL2_injective (latticeFourierHaar F n)
  simp only [Module.End.mul_apply, localIntertwinerSchwartzMap_toL2, map_mul]
  rfl

/-- The representation on the entire Schwartz–Bruhat space of actual intertwining pairs. -/
def localIntertwinerSchwartz : Representation ℂ (LocalIntertwiner F n ψ hψ) S where
  toFun := localIntertwinerSchwartzMap F n ψ hψ
  map_one' := localIntertwinerSchwartzMap_one F n ψ hψ
  map_mul' := localIntertwinerSchwartzMap_mul F n ψ hψ

/-- The resulting representation of the actual derived subgroup; its covering degree
has not been assumed. -/
def derivedIntertwinerSchwartz : Representation ℂ (localIntertwinerDerived F n ψ hψ) S :=
  (localIntertwinerSchwartz F n ψ hψ).comp (localIntertwinerDerived F n ψ hψ).subtype

/-- No information about an intertwining pair is lost on restriction to test functions. -/
theorem localIntertwinerSchwartz_injective :
    Function.Injective (localIntertwinerSchwartz F n ψ hψ) := by
  intro a b hab
  apply localIntertwinerOperator_injective F ψ hψ n
  apply Subtype.ext
  apply DFunLike.coe_injective
  apply localL2_ext F n (T a : LocalL2 F n →L[ℂ] LocalL2 F n).continuous
    (T b : LocalL2 F n →L[ℂ] LocalL2 F n).continuous
  intro f
  rw [← localIntertwinerSchwartzMap_toL2, ← localIntertwinerSchwartzMap_toL2]
  exact congrArg (fun U : S →ₗ[ℂ] S ↦ ι (U f)) hab

/-- The restricted representation retains the specified scalar, including its sign. -/
theorem localIntertwinerSchwartz_scalar (c : unitary ℂ) (f : S) :
    localIntertwinerSchwartz F n ψ hψ (localIntertwinerScalar F n ψ hψ c) f =
      (c : ℂ) • f := by
  apply schwartzToL2_injective (latticeFourierHaar F n)
  change ι (localIntertwinerSchwartzMap F n ψ hψ _ f) = _
  rw [localIntertwinerSchwartzMap_toL2, map_smul]
  rfl

/-- The full group action extends the previously constructed Fourier operator. -/
theorem localIntertwinerSchwartz_fourier (f : S) :
    localIntertwinerSchwartz F n ψ hψ (localIntertwinerFourier F n ψ hψ) f =
      localFourierEquiv F n ψ hψ f := by
  apply schwartzToL2_injective (latticeFourierHaar F n)
  change ι (localIntertwinerSchwartzMap F n ψ hψ _ f) = _
  rw [localIntertwinerSchwartzMap_toL2]
  exact localFourierL2_apply_test F n ψ hψ f

/-- The full group action extends every quadratic phase, including degenerate forms. -/
theorem localIntertwinerSchwartz_upper (Q : QuadraticForm F (Fin n → F)) (f : S) :
    localIntertwinerSchwartz F n ψ hψ (localIntertwinerUpper F n ψ hψ Q) f =
      quadraticPhase F n ψ hψ Q f := by
  apply schwartzToL2_injective (latticeFourierHaar F n)
  change ι (localIntertwinerSchwartzMap F n ψ hψ _ f) = _
  rw [localIntertwinerSchwartzMap_toL2]
  exact quadraticPhaseL2_apply_test F n ψ hψ Q f

/-- Schrödinger covariance holds on the original Schwartz–Bruhat space for every pair. -/
theorem localIntertwinerSchwartz_covariance (a : LocalIntertwiner F n ψ hψ)
    (h : LocalHeisenberg F n) (f : S) :
    localIntertwinerSchwartz F n ψ hψ a (localSchrodinger F n ψ hψ h f) =
      localSchrodinger F n ψ hψ
        (heisenbergSymplecticAction F n (localIntertwinerProjection F n ψ hψ a) h)
        (localIntertwinerSchwartz F n ψ hψ a f) := by
  apply schwartzToL2_injective (latticeFourierHaar F n)
  change ι (localIntertwinerSchwartzMap F n ψ hψ a _) = _
  rw [localIntertwinerSchwartzMap_toL2]
  calc
    _ = (T a : LocalL2 F n →L[ℂ] LocalL2 F n)
        (localSchrodingerL2 F n ψ hψ h (ι f)) :=
      congrArg _ (localSchrodingerL2_apply_test F n ψ hψ h f).symm
    _ = localSchrodingerL2 F n ψ hψ
        (heisenbergSymplecticAction F n (localIntertwinerProjection F n ψ hψ a) h)
        ((T a : LocalL2 F n →L[ℂ] LocalL2 F n) (ι f)) :=
      localIntertwiner_covariance F n ψ hψ a h (ι f)
    _ = localSchrodingerL2 F n ψ hψ
        (heisenbergSymplecticAction F n (localIntertwinerProjection F n ψ hψ a) h)
        (ι (localIntertwinerSchwartz F n ψ hψ a f)) :=
      congrArg _ (localIntertwinerSchwartzMap_toL2 F n ψ hψ a f).symm
    _ = _ := localSchrodingerL2_apply_test F n ψ hψ _ _

end
end Char2Theta.Dyadic

/-!
## The integral stabilizer and its actual lattice representation

The conductor condition identifies `S_L` with the test vectors fixed by the Heisenberg
operators with labels in `2L` and central coordinate zero. Integral symplectic matrices
preserve this condition, so every intertwiner over `Sp(L)` preserves `S_L`. The resulting
representations use the actual ambient and derived intertwining groups; the identification
of the derived group as the twofold cover is not assumed here.
-/

namespace Char2Theta.Dyadic
noncomputable section
open scoped BigOperators

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- Heisenberg elements with label in `2L` and central coordinate zero. Their set is not
asserted to be a subgroup; products can have a central coordinate in `4𝒪`. -/
def latticeHeisenbergElement (u v : Fin n → Integers F) : LocalHeisenberg F n :=
  ⟨(fun i ↦ 2 * (u i : F), fun i ↦ 2 * (v i : F)), 0⟩

/-- The conductor condition characterizes the original lattice subspace by fixed vectors. -/
theorem mem_lattice_iff_heisenberg_fixed (f : SchwartzBruhat (Fin n → F)) :
    f ∈ LocalLatticeSpace F n ↔ ∀ u v : Fin n → Integers F,
      localSchrodinger F n ψ hψ (latticeHeisenbergElement F n u v) f = f := by
  classical
  constructor
  · intro hf u v
    apply Subtype.ext
    apply LocallyConstant.ext
    intro z
    rw [localSchrodinger_apply]
    have ht : f.val (z - fun i ↦ 2 * (v i : F)) = f.val z := by
      simpa [sub_eq_add_neg, mul_neg, integralVector, ← Pi.neg_def] using hf.2 z (-v)
    change (ψ (0 + 2 * dotProduct (fun i ↦ 2 * (u i : F)) z -
      dotProduct (fun i ↦ 2 * (u i : F)) (fun i ↦ 2 * (v i : F))) : ℂ) *
        f.val (z - fun i ↦ 2 * (v i : F)) = f.val z
    rw [ht]
    by_cases hz : f.val z = 0
    · rw [hz, mul_zero]
    have hzO : ∀ i, z i ∈ Integers F := by
      intro i
      by_contra hi
      exact hz (hf.1 z ⟨i, hi⟩)
    let w : Fin n → Integers F := fun i ↦ ⟨z i, hzO i⟩
    have hp : 0 + 2 * dotProduct (fun i ↦ 2 * (u i : F)) z -
        dotProduct (fun i ↦ 2 * (u i : F)) (fun i ↦ 2 * (v i : F)) =
        4 * ((∑ i, u i * (w i - v i) : Integers F) : F) := by
      have hs := map_sum (Integers F).val (fun i ↦ u i * (w i - v i)) Finset.univ
      change ((∑ i, u i * (w i - v i) : Integers F) : F) =
        ∑ i, (u i : F) * (z i - (v i : F)) at hs
      rw [hs]
      simp only [dotProduct, zero_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hp, trivial_on_four (Integers F).toSubring ψ hψ, Units.val_one, one_mul]
  · intro hf
    constructor
    · intro z hz
      by_contra hnonzero
      have hzO := (localFourierKernel_annihilator F n ψ hψ z).mp (fun u ↦ ?_)
      · exact hz.elim (fun i hi ↦ hi (hzO i))
      have he := congrArg (fun g : SchwartzBruhat (Fin n → F) ↦ g.val z) (hf u 0)
      have he' : localFourierKernel F n ψ hψ z (fun i ↦ 2 * (u i : F)) * f.val z =
          1 * f.val z := by
        simpa [localSchrodinger_apply, latticeHeisenbergElement, localFourierKernel_apply,
          dotProduct, ← Pi.zero_def] using he
      exact mul_right_cancel₀ hnonzero he'
    · intro z u
      have he := congrArg (fun g : SchwartzBruhat (Fin n → F) ↦ g.val z) (hf 0 (-u))
      simpa [localSchrodinger_apply, latticeHeisenbergElement, sub_eq_add_neg, ← Pi.neg_def] using he

omit [FiniteDimensional ℚ_[2] F] in
/-- Entrywise inclusion of an integral symplectic matrix agrees with inclusion of its action. -/
theorem symplecticAction_integral (g : K (Integers F) n) (v : W (Integers F) n) :
    symplecticAction F n (symplecticMap n (Integers F).val.toRingHom g)
        (integralVector F n v.1, integralVector F n v.2) =
      (integralVector F n (symplecticAction (Integers F) n g v).1,
        integralVector F n (symplecticAction (Integers F) n g v).2) := by
  classical
  have hF := LinearMap.toMatrix_mulVec_repr (symplecticBasis F n) (symplecticBasis F n)
    (symplecticAction F n (symplecticMap n (Integers F).val.toRingHom g))
    (integralVector F n v.1, integralVector F n v.2)
  have hO := LinearMap.toMatrix_mulVec_repr (symplecticBasis (Integers F) n)
    (symplecticBasis (Integers F) n) (symplecticAction (Integers F) n g) v
  rw [symplecticAction_matrix] at hF hO
  apply Prod.ext <;> funext i
  · have hFi := congrFun hF (Sum.inl i)
    have hOi := congrFun hO (Sum.inl i)
    simp only [symplecticBasis, Module.Basis.prod_repr_inl, Pi.basisFun_repr] at hFi hOi
    rw [← hFi]
    change _ = ((symplecticAction (Integers F) n g v).1 i : F)
    rw [← hOi]
    simp [symplecticMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, integralVector]
  · have hFi := congrFun hF (Sum.inr i)
    have hOi := congrFun hO (Sum.inr i)
    simp only [symplecticBasis, Module.Basis.prod_repr_inr, Pi.basisFun_repr] at hFi hOi
    rw [← hFi]
    change _ = ((symplecticAction (Integers F) n g v).2 i : F)
    rw [← hOi]
    simp [symplecticMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, integralVector]

/-- Integral symplectic action preserves the Heisenberg labels used in the lattice criterion. -/
theorem heisenbergSymplecticAction_lattice (g : K (Integers F) n)
    (u v : Fin n → Integers F) :
    heisenbergSymplecticAction F n (symplecticMap n (Integers F).val.toRingHom g)
        (latticeHeisenbergElement F n u v) =
      latticeHeisenbergElement F n (symplecticAction (Integers F) n g (u, v)).1
        (symplecticAction (Integers F) n g (u, v)).2 := by
  apply BilinearExtension.ext
  · change symplecticAction F n (symplecticMap n (Integers F).val.toRingHom g)
        ((2 : F) • (integralVector F n u, integralVector F n v)) = _
    rw [map_smul, symplecticAction_integral F n g (u, v)]
    rfl
  · rfl

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- The actual preimage of the integral symplectic group in the unitary intertwining group. -/
def integralIntertwinerGroup : Subgroup (LocalIntertwiner F n ψ hψ) :=
  (symplecticMap n (Integers F).val.toRingHom).range.comap (localIntertwinerProjection F n ψ hψ)

set_option maxHeartbeats 2000000 in
/-- Every actual intertwiner over `Sp(L)` preserves the lattice space, without a
hypothesis prescribing its operator formula or a choice of integral generators. -/
theorem localIntertwiner_lattice_stable (a : integralIntertwinerGroup F n ψ hψ)
    (f : SchwartzBruhat (Fin n → F)) (hf : f ∈ LocalLatticeSpace F n) :
    localIntertwinerSchwartz F n ψ hψ a.val f ∈ LocalLatticeSpace F n := by
  apply (mem_lattice_iff_heisenberg_fixed F n ψ hψ _).mpr
  intro u v
  have ha : localIntertwinerProjection F n ψ hψ a.val ∈
      (symplecticMap n (Integers F).val.toRingHom).range := a.property
  obtain ⟨g, hg⟩ := ha
  let w := symplecticAction (Integers F) n g⁻¹ (u, v)
  have hw : symplecticAction (Integers F) n g w = (u, v) := by
    exact (symplecticLinearEquiv (Integers F) n g).apply_symm_apply (u, v)
  have hh : heisenbergSymplecticAction F n (localIntertwinerProjection F n ψ hψ a.val)
      (latticeHeisenbergElement F n w.1 w.2) = latticeHeisenbergElement F n u v := by
    rw [← hg, heisenbergSymplecticAction_lattice]
    change latticeHeisenbergElement F n (symplecticAction (Integers F) n g w).1
      (symplecticAction (Integers F) n g w).2 = _
    rw [hw]
  have he := localIntertwinerSchwartz_covariance F n ψ hψ a.val
    (latticeHeisenbergElement F n w.1 w.2) f
  rw [(mem_lattice_iff_heisenberg_fixed F n ψ hψ f).mp hf w.1 w.2, hh] at he
  exact he.symm

/-- The original lattice space as a subrepresentation of the whole integral preimage. -/
def integralIntertwinerLatticeSubrepresentation :
    Subrepresentation ((localIntertwinerSchwartz F n ψ hψ).comp
      (integralIntertwinerGroup F n ψ hψ).subtype) :=
  ⟨LocalLatticeSpace F n, fun a f hf ↦ localIntertwiner_lattice_stable F n ψ hψ a f hf⟩

/-- The lattice representation of the actual integral intertwining group. -/
def integralIntertwinerLatticeRepresentation :
    Representation ℂ (integralIntertwinerGroup F n ψ hψ) (LocalLatticeSpace F n) :=
  (integralIntertwinerLatticeSubrepresentation F n ψ hψ).toRepresentation

/-- Inclusion of the lattice representation into the Schwartz–Bruhat action. -/
theorem integralIntertwinerLatticeRepresentation_apply
    (a : integralIntertwinerGroup F n ψ hψ) (f : LocalLatticeSpace F n) :
    (integralIntertwinerLatticeRepresentation F n ψ hψ a f).val =
      localIntertwinerSchwartz F n ψ hψ a.val f.val := by
  rfl

/-- The preimage of the integral symplectic group in the actual derived subgroup. -/
def integralDerivedIntertwinerGroup : Subgroup (localIntertwinerDerived F n ψ hψ) :=
  (symplecticMap n (Integers F).val.toRingHom).range.comap
    (derivedIntertwinerProjection F n ψ hψ)

/-- Inclusion of the integral derived preimage into the ambient integral preimage. -/
def integralDerivedIntertwinerInclusion : integralDerivedIntertwinerGroup F n ψ hψ →*
    integralIntertwinerGroup F n ψ hψ where
  toFun a := ⟨a.val.val, a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The lattice representation restricted to the actual derived group over `Sp(L)`.
Identifying this group with the notes' `K̃` still requires the twofold-kernel theorem. -/
def integralDerivedIntertwinerLatticeRepresentation :
    Representation ℂ (integralDerivedIntertwinerGroup F n ψ hψ) (LocalLatticeSpace F n) :=
  (integralIntertwinerLatticeRepresentation F n ψ hψ).comp
    (integralDerivedIntertwinerInclusion F n ψ hψ)

/-- This restriction is the same action on the original lattice functions. -/
theorem integralDerivedIntertwinerLatticeRepresentation_apply
    (a : integralDerivedIntertwinerGroup F n ψ hψ) (f : LocalLatticeSpace F n) :
    (integralDerivedIntertwinerLatticeRepresentation F n ψ hψ a f).val =
      derivedIntertwinerSchwartz F n ψ hψ a.val f.val := by
  rfl

end
end Char2Theta.Dyadic

import Char2Theta.Section3.Restriction
import Mathlib.Algebra.DirectSum.Module

/-!
# §6.3 分歧情形的中心特征与格特征空间

在原格空间以中心位移的共同特征方程标记定理 6.5 的分量。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.RamifiedLabels
open scoped Classical BigOperators
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local notation "O" => Integers F
abbrev m := ramificationIndex (Integers F) / 2
abbrev h := ramificationIndex (Integers F) - m F
abbrev S := Integers F ⧸ (IsLocalRing.maximalIdeal (Integers F)) ^ m F
abbrev B := residueIdealLayer F (h F)
variable (n : ℕ) (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)
local notation "β" => binaryCharacter F ψ hψ
local notation "red" => Ideal.Quotient.mk (rationalIdeal O 2)
local notation "proj" => Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ m F)

def displacement (w : W (R O) n) : (Module.End ℂ (LocalLatticeSpace F n))ˣ :=
  latticePauliZ F n ψ hψ w.1 * latticePauliX F n ψ hψ w.2

def layerCoordinates (z : W (B F) n) : W (R O) n :=
  (fun i ↦ (z.1 i).val, fun i ↦ (z.2 i).val)

def liftLabel (a : S F) : R O :=
  red ((Ideal.Quotient.mk_surjective (I := (IsLocalRing.maximalIdeal O) ^ m F) a).choose)

def labelChar (l : W (S F) n) : AddChar (W (B F) n) ℂ :=
  let restrictFirst : W (B F) n →+ (Fin n → R O) :=
    { toFun := fun z ↦ (layerCoordinates F n z).1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let restrictSecond : W (B F) n →+ (Fin n → R O) :=
    { toFun := fun z ↦ (layerCoordinates F n z).2, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  ((fourierPairingChar F ψ hψ n (liftLabel F ∘ l.1)).compAddMonoidHom restrictFirst) *
    ((fourierPairingChar F ψ hψ n (liftLabel F ∘ l.2)).compAddMonoidHom restrictSecond)

local notation "D" => displacement F n ψ hψ
local notation "ι" => layerCoordinates F n
def weightSpace (χ : AddChar (W (B F) n) ℂ) : Submodule ℂ (LocalLatticeSpace F n) :=
  ⨅ z : W (B F) n, Module.End.eigenspace (R := ℂ) (M := ↥(LocalLatticeSpace F n)) (D (ι z)).val (χ z)

def V (l : W (S F) n) : Submodule ℂ (LocalLatticeSpace F n) := weightSpace F n ψ hψ (labelChar F n ψ hψ l)

/-- 取两个互补深度的理想零化公式。 -/
theorem mutual_annihilators (a : R O) :
    ((∀ b ∈ B F, β (a * b) = 0) ↔ a ∈ residueIdealLayer F (m F)) ∧
    ((∀ b ∈ residueIdealLayer F (m F), β (a * b) = 0) ↔ a ∈ B F) := by
  constructor
  · have depth : ramificationIndex (Integers F) - h F = m F := by
      unfold h m
      omega
    simpa only [depth] using
      (residueIdealLayer_annihilator F ψ hψ (h F) (Nat.sub_le _ _) a)
  · exact residueIdealLayer_annihilator F ψ hψ (m F) (Nat.div_le_self _ _) a

/-- 由层的正交性消去换序相位，再用 Pauli 正规形辨别标签。 -/
theorem layer_displacement :
    (∀ z t : W (B F) n, D (ι (z + t)) = D (ι z) * D (ι t)) ∧
    Function.Injective (fun w ↦ D (ι w)) ∧
    ∀ z : W (B F) n, D (ι z) ∈ pauliJ F n ψ hψ ∧
      ∀ g ∈ pauliJ F n ψ hψ, Commute (D (ι z)) g := by
  let X := latticePauliX F n ψ hψ
  let Z := latticePauliZ F n ψ hψ
  let J := residueIdealLayer F (m F)
  have incl : B F ≤ J := Ideal.map_mono (Ideal.pow_le_pow_right (by unfold h m; omega))
  have orth (a : Fin n → B F) (b : Fin n → R O) (hb : ∀ i, b i ∈ J) :
      β (dotProduct (fun i ↦ (a i).val) b) = 0 := by
    unfold dotProduct
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦
      ((mutual_annihilators F ψ hψ _).2.mpr (a i).property) _ (hb i)
  have zx (a b : Fin n → R O) (hab : β (dotProduct a b) = 0) : Commute (Z a) (X b) := by
    have hf := finitePauliZ_mul_X F ψ hψ n a b
    rw [hab, sign_zero, one_smul] at hf
    apply latticeUnit_ext F n
    intro f
    change latticeEquivFinite F n ((Z a).val ((X b).val f)) =
      latticeEquivFinite F n ((X b).val ((Z a).val f))
    simpa only [Z, X, latticePauliX_finite, latticePauliZ_finite, Module.End.mul_apply] using
      DFunLike.congr_fun hf (latticeEquivFinite F n f)
  have cross (a b : Fin n → B F) := zx _ _ (orth a _ (fun i ↦ incl (b i).property))
  refine ⟨?_, ?_, ?_⟩
  · intro z t
    change Z ((ι z).1 + (ι t).1) * X ((ι z).2 + (ι t).2) = _
    rw [show Z ((ι z).1 + (ι t).1) = Z (ι z).1 * Z (ι t).1 from latticePauliZ_add _ _ _ _ _ _,
      show X ((ι z).2 + (ι t).2) = X (ι z).2 * X (ι t).2 from latticePauliX_add _ _ _ _ _ _]
    exact (cross t.1 z.2).mul_mul_mul_comm _ _
  · intro z t eq
    have he : (1, (ι z).2, (ι z).1) = ((1 : ℂˣ), (ι t).2, (ι t).1) := by
      apply latticePauli_normalForm_injective F n ψ hψ
      change latticeScalar F n 1 * X (ι z).2 * Z (ι z).1 =
        latticeScalar F n 1 * X (ι t).2 * Z (ι t).1
      simp only [map_one, one_mul]
      exact (cross z.1 z.2).eq.symm.trans (eq.trans (cross t.1 t.2).eq)
    exact Prod.ext (funext fun i ↦ Subtype.ext (congrFun (congrArg (fun a ↦ a.2.2) he) i))
      (funext fun i ↦ Subtype.ext (congrFun (congrArg (fun a ↦ a.2.1) he) i))
  · intro z
    refine ⟨(pauliJ F n ψ hψ).mul_mem (latticePauliZ_mem_pauliJ _ _ _ _ _ (fun i ↦ incl (z.1 i).property))
      (latticePauliX_mem_pauliJ _ _ _ _ _ (fun i ↦ incl (z.2 i).property)), ?_⟩
    intro g hg
    obtain ⟨s, _, a, b, ha, hb, rfl⟩ := (mem_pauliJ_iff F n ψ hψ g).mp hg
    have scalar : Commute (D (ι z)) (latticeScalar F n s) := by
      apply Units.ext
      apply LinearMap.ext
      intro f
      exact ((D (ι z)).val.map_smul (s : ℂ) f)
    have xx : Commute (X (ι z).2) (X b) :=
      (latticePauliX_add F n ψ hψ _ _).symm.trans
        ((congrArg X (add_comm (ι z).2 b)).trans (latticePauliX_add F n ψ hψ _ _))
    have zz : Commute (Z (ι z).1) (Z a) :=
      (latticePauliZ_add F n ψ hψ _ _).symm.trans
        ((congrArg Z (add_comm (ι z).1 a)).trans (latticePauliZ_add F n ψ hψ _ _))
    have rev : β (dotProduct a (ι z).2) = 0 :=
      (congrArg β (dotProduct_comm a (ι z).2)).trans (orth z.2 a ha)
    exact (scalar.mul_right ((zx _ _ (orth z.1 b hb)).mul_left xx)).mul_right
      (zz.mul_left (zx _ _ rev).symm)

/-- 用互零化公式消去整数提升之差，按两组坐标计算相位。 -/
theorem labelChar_of_lift (a : W O n) (z : W (B F) n) :
    labelChar F n ψ hψ (proj ∘ a.1, proj ∘ a.2) z =
      sign (β (dotProduct (red ∘ a.1) (ι z).1 + dotProduct (red ∘ a.2) (ι z).2)) := by
  have coord (x : O) (b : B F) :
      β (liftLabel F (proj x) * b.val) = β (red x * b.val) := by
    let y := (Ideal.Quotient.mk_surjective (I := (IsLocalRing.maximalIdeal O) ^ m F) (proj x)).choose
    have hy : proj y = proj x := (Ideal.Quotient.mk_surjective (proj x)).choose_spec
    have hm := (residueIdealLayer_mk_mem F (m F) (Nat.div_le_self _ _) (y - x)).mpr
      (Ideal.Quotient.eq.mp hy)
    have hz := ((mutual_annihilators F ψ hψ _).1.mpr hm) b.val b.property
    rw [map_sub, sub_mul, map_sub, sub_eq_zero] at hz
    exact hz
  have pair (u : Fin n → O) (v : Fin n → B F) (s : Finset (Fin n)) :
      (∏ i ∈ s, (characterModTwo F ψ hψ (liftLabel F (proj (u i)) * (v i).val) : ℂ)) =
        sign (β (∑ i ∈ s, red (u i) * (v i).val)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, map_add, sign_add, ih]
      exact congrArg (fun c : ℂ ↦ c * _) ((binaryCharacterValue_spec F ψ hψ _).symm.trans
        (congrArg sign (coord (u i) (v i))))
  rw [map_add, sign_add]
  exact congrArg₂ (· * ·) (pair a.1 z.1 Finset.univ) (pair a.2 z.2 Finset.univ)

/-- 用极大理想幂商的基数计算两组标签的数目。 -/
theorem label_count : Nat.card (W (S F) n) = residueCard F ^ (2 * n * m F) := by
  have cardS : Nat.card (S F) = residueCard F ^ m F := by
    change Submodule.cardQuot ((IsLocalRing.maximalIdeal (Integers F)) ^ m F) = _
    rw [cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field (Integers F))]
    rfl
  change Nat.card ((Fin n → S F) × (Fin n → S F)) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, cardS, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- 单坐标配对区分标签，再用有限群与复特征对偶的等势性。 -/
theorem labelChar_bijective : Function.Bijective (labelChar F n ψ hψ) := by
  classical
  let C (u : Fin n → S F) := fourierPairingChar F ψ hψ n (liftLabel F ∘ u)
  have separates (u v : Fin n → S F)
      (hv : ∀ b : Fin n → B F, C u (fun i ↦ (b i).val) = C v (fun i ↦ (b i).val)) : u = v := by
    funext i
    let rep (s : S F) := (Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal O ^ m F) s).choose
    have hr (s : S F) : proj (rep s) = s := (Ideal.Quotient.mk_surjective s).choose_spec
    rw [← hr (u i), ← hr (v i)]
    apply Ideal.Quotient.eq.mpr
    apply (residueIdealLayer_mk_mem F (m F) (Nat.div_le_self _ _) _).mp
    apply ((mutual_annihilators F ψ hψ _).1).mp
    intro y hy
    have inc : (fun j ↦ (((Pi.single i ⟨y, hy⟩ : Fin n → B F) j).val)) = Pi.single i y := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    have he := hv (Pi.single i ⟨y, hy⟩)
    rw [inc] at he
    change fourierPairingChar F ψ hψ n _ _ = fourierPairingChar F ψ hψ n _ _ at he
    rw [fourierPairingChar_single, fourierPairingChar_single] at he
    rw [map_sub, sub_mul, map_sub, sub_eq_zero]
    apply sign_injective
    exact (binaryCharacterValue_spec F ψ hψ _).trans (he.trans (binaryCharacterValue_spec F ψ hψ _).symm)
  letI : Fintype (W (B F) n) := Fintype.ofFinite _
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v he
    apply Prod.ext
    · apply separates
      intro b
      have H := congrArg (fun χ : AddChar (W (B F) n) ℂ ↦ χ (b, 0)) he
      change C u.1 (fun i ↦ (b i).val) * C u.2 0 = C v.1 (fun i ↦ (b i).val) * C v.2 0 at H
      simpa only [AddChar.map_zero_eq_one, mul_one] using H
    · apply separates
      intro b
      have H := congrArg (fun χ : AddChar (W (B F) n) ℂ ↦ χ (0, b)) he
      change C u.1 0 * C u.2 (fun i ↦ (b i).val) = C v.1 0 * C v.2 (fun i ↦ (b i).val) at H
      simpa only [AddChar.map_zero_eq_one, one_mul] using H
  · rw [label_count, Nat.card_eq_fintype_card (α := AddChar _ ℂ), AddChar.card_eq,
      ← Nat.card_eq_fintype_card]
    change _ = Nat.card ((Fin n → B F) × (Fin n → B F))
    have cb : Nat.card (B F) = residueCard F ^ m F := by
      have d : ramificationIndex (Integers F) - h F = m F := by unfold h m; omega
      exact (residueIdealLayer_card F (h F) (Nat.sub_le _ _)).trans (congrArg (_ ^ ·) d)
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, cb, ← pow_mul, ← pow_add]
    congr 1
    ring

/-- 在有限格模型中固定调制支集，沿平移陪集取值。 -/
theorem weight_finrank (l : W (S F) n) :
    Module.finrank ℂ (V F n ψ hψ l) = residueCard F ^ (n * (h F - m F)) := by
  classical
  let H := Fin n → R (Integers F)
  let T := Fin n → B F
  let J := residueIdealLayer F (m F)
  let inc (t : T) : H := fun i ↦ (t i).val
  let rep (s : S F) := (Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal O ^ m F) s).choose
  let a : H := red ∘ rep ∘ l.1
  let b : H := red ∘ rep ∘ l.2
  let P (u x : H) := sign (β (dotProduct u x))
  let L := latticeEquivFinite F n
  have form (u v : T) : labelChar F n ψ hψ l (u,v) = P (inc u) a * P b (inc v) := by
    let t : W O n := (rep ∘ l.1, rep ∘ l.2)
    have ht : (proj ∘ t.1, proj ∘ t.2) = l := Prod.ext
      (funext fun i ↦ (Ideal.Quotient.mk_surjective (l.1 i)).choose_spec)
      (funext fun i ↦ (Ideal.Quotient.mk_surjective (l.2 i)).choose_spec)
    have eq := labelChar_of_lift F n ψ hψ t (u,v)
    rw [ht, map_add, sign_add] at eq
    exact eq.trans (congrArg (fun k ↦ sign (β k) * P b (inc v)) (dotProduct_comm a (inc u)))
  have joint (f : LocalLatticeSpace F n) : f ∈ V F n ψ hψ l ↔
      ∀ u v : T, ∀ x : H, P (inc u) x * L f (x - inc v) =
        (P (inc u) a * P b (inc v)) * L f x := by
    simp only [V, weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    have point (u v : T) (x : H) : L ((D (ι (u,v))).val f) x =
        P (inc u) x * L f (x - inc v) := by
      change latticeEquivFinite F n ((latticePauliZ F n ψ hψ (inc u)).val
        ((latticePauliX F n ψ hψ (inc v)).val f)) x = _
      rw [latticePauliZ_finite]
      change P (inc u) x * latticeEquivFinite F n ((latticePauliX F n ψ hψ (inc v)).val f) _ = _
      rw [latticePauliX_finite]
      rfl
    constructor
    · intro hf u v x
      simpa only [point, form, map_smul, Pi.smul_apply, smul_eq_mul] using
        congrArg (fun k : LocalLatticeSpace F n ↦ L k x) (hf (u,v))
    · rintro hf ⟨u,v⟩
      apply L.injective
      funext x
      rw [point, map_smul, Pi.smul_apply, smul_eq_mul, form]
      exact hf u v x
  have radical (x : H) : (∀ u : T, P (inc u) x = P (inc u) a) ↔
      ∀ i, x i - a i ∈ J := by
    constructor
    · intro hx i
      apply ((mutual_annihilators F ψ hψ _).1).mp
      intro y hy
      have hs : inc (Pi.single i ⟨y, hy⟩) = Pi.single i y := by
        funext j
        by_cases hj : j = i <;> simp [inc, hj]
      have eq := sign_injective (hx (Pi.single i ⟨y,hy⟩))
      change β (dotProduct _ x) = β (dotProduct _ a) at eq
      rw [hs, single_dotProduct, single_dotProduct] at eq
      rw [sub_mul, map_sub, sub_eq_zero, mul_comm (x i), mul_comm (a i)]
      exact eq
    · intro hx u
      apply congrArg sign
      apply sub_eq_zero.mp
      rw [← map_sub, ← dotProduct_sub]
      change β (∑ i, (u i).val * (x i - a i)) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [mul_comm]
        exact ((mutual_annihilators F ψ hψ _).1.mpr (hx i)) _ (u i).property
  have phase0 (x : H) : P (inc 0) x = 1 := by change sign (β (dotProduct 0 x)) = 1; simp
  have phase0' : P b 0 = 1 := by change sign (β (dotProduct b 0)) = 1; simp
  have criterion (f : LocalLatticeSpace F n) : f ∈ V F n ψ hψ l ↔
      (∀ x : H, L f x ≠ 0 → ∀ i, x i - a i ∈ J) ∧
      (∀ (v : T) (x : H), L f (x - inc v) = P b (inc v) * L f x) := by
    rw [joint]
    constructor
    · intro hf
      constructor
      · intro x hx
        apply (radical x).mp
        intro u
        apply mul_right_cancel₀ hx
        simpa only [show inc 0 = 0 from rfl, sub_zero, phase0', mul_one] using hf u 0 x
      · intro v x
        simpa only [phase0, one_mul] using hf 0 v x
    · rintro ⟨hs, ht⟩ u v x
      rw [ht, ← mul_assoc]
      by_cases hx : L f x = 0
      · simp [hx]
      · rw [(radical x).mpr (hs x hx) u]
  have incl : B F ≤ J := Ideal.map_mono (Ideal.pow_le_pow_right (by unfold h m; omega))
  let K := Submodule.comap J.subtype (B F)
  let Q := J ⧸ K
  let s (c : Q) : J := Quotient.out c
  let loc (c : Fin n → Q) : H := fun i ↦ a i + (s (c i)).val
  let E : V F n ψ hψ l →ₗ[ℂ] ((Fin n → Q) → ℂ) :=
    { toFun := fun f c ↦ L f.val (loc c)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective E := by
    intro f g hfg
    apply Subtype.ext
    apply L.injective
    funext x
    by_cases hx : ∀ i, x i - a i ∈ J
    · let y (i : Fin n) : J := ⟨x i - a i, hx i⟩
      let c (i : Fin n) : Q := Submodule.Quotient.mk (y i)
      have diff (i : Fin n) : y i - s (c i) ∈ K :=
        (Submodule.Quotient.eq K).mp (Submodule.Quotient.mk_out (c i)).symm
      let v : T := fun i ↦ ⟨(y i).val - (s (c i)).val, diff i⟩
      have he : x - inc v = loc c := by
        funext i
        change x i - ((x i - a i) - (s (c i)).val) = a i + (s (c i)).val
        abel
      have hf := ((criterion f.val).mp f.property).2 v x
      have hg := ((criterion g.val).mp g.property).2 v x
      rw [he] at hf hg
      exact mul_left_cancel₀ (sign_ne_zero _) (hf.symm.trans ((congrFun hfg c).trans hg))
    · have vanish (k : V F n ψ hψ l) : L k.val x = 0 := by
        by_contra hn
        exact hx (((criterion k.val).mp k.property).1 x hn)
      exact (vanish f).trans (vanish g).symm
  let supp (x : H) := ∀ i, x i - a i ∈ J
  let idx (x : H) (hx : supp x) (i : Fin n) : Q := Submodule.Quotient.mk (⟨x i - a i, hx i⟩ : J)
  have onto : Function.Surjective E := by
    intro g
    let f (x : H) := if hx : supp x then P b (x - loc (idx x hx)) * g (idx x hx) else 0
    have trans (v : T) (x : H) : f (x - inc v) = P b (inc v) * f x := by
      have same : supp (x - inc v) ↔ supp x := by
        constructor
        · intro hx i
          have eq : x i - a i = ((x i - (v i).val) - a i) + (v i).val := by abel
          rw [eq]
          exact J.add_mem (hx i) (incl (v i).property)
        · intro hx i
          change x i - (v i).val - a i ∈ J
          rw [sub_right_comm]
          exact J.sub_mem (hx i) (incl (v i).property)
      by_cases hx : supp x
      · have hs := same.mpr hx
        have hi : idx (x-inc v) hs = idx x hx := by
          funext i
          apply (Submodule.Quotient.eq K).mpr
          change x i - (v i).val - a i - (x i - a i) ∈ B F
          rw [show x i - (v i).val - a i - (x i - a i) = -(v i).val by abel]
          exact (B F).neg_mem (v i).property
        simp only [f, dif_pos hs, dif_pos hx, hi]
        rw [sub_right_comm, ← mul_assoc]
        apply congrArg (· * _)
        change sign (β (dotProduct b (_ - _))) = _ * _
        rw [dotProduct_sub, map_sub, CharTwo.sub_eq_add, sign_add, mul_comm]
      · simp only [f, dif_neg hx, dif_neg (fun ht ↦ hx (same.mp ht)), mul_zero]
    have hm : L.symm f ∈ V F n ψ hψ l := by
      apply (criterion _).mpr
      simp only [L.apply_symm_apply]
      exact ⟨fun x hn ↦ by by_contra hx; exact hn (dif_neg hx), trans⟩
    refine ⟨⟨L.symm f, hm⟩, funext fun c ↦ ?_⟩
    change L (L.symm f) (loc c) = _
    rw [L.apply_symm_apply]
    have hs : supp (loc c) := fun i ↦ by
      change a i + (s (c i)).val - a i ∈ J
      simpa only [add_sub_cancel_left] using (s (c i)).property
    have hi : idx (loc c) hs = c := by
      funext i
      have he : (⟨loc c i - a i, hs i⟩ : J) = s (c i) := Subtype.ext (add_sub_cancel_left _ _)
      exact (congrArg (Submodule.Quotient.mk (p := K)) he).trans (Submodule.Quotient.mk_out _)
    simp [f, hs, hi, P]
  letI : Fintype (Fin n → Q) := Fintype.ofFinite _
  rw [(LinearEquiv.ofBijective E ⟨inj, onto⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]
  have ek : K ≃ B F := ⟨fun x ↦ ⟨x.val.val, x.property⟩,
    fun x ↦ ⟨⟨x.val, incl x.property⟩, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K.toAddSubgroup
  change Nat.card J = Nat.card Q * Nat.card K at hc
  rw [Nat.card_congr ek, residueIdealLayer_card F (m F) (Nat.div_le_self _ _),
    residueIdealLayer_card F (h F) (Nat.sub_le _ _)] at hc
  have d : ramificationIndex (Integers F) - h F = m F := by unfold h m; omega
  rw [d] at hc
  have cq : Nat.card Q = residueCard F ^ (h F - m F) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (residueCard_pos F) (m F))
    rw [← hc, ← pow_add]
    congr 1
    unfold h m
    omega
  rw [cq, ← pow_mul, Nat.mul_comm]

/-- 由维数公式与剩余域基数的正性得到非零向量。 -/
theorem weight_ne_bot (l : W (S F) n) : V F n ψ hψ l ≠ ⊥ := by
  intro hbot
  have hd := weight_finrank F n ψ hψ l
  rw [hbot, finrank_bot] at hd
  exact (pow_ne_zero _ (residueCard_pos F).ne') hd.symm

/-- 由中心特征空间的独立性及总维数得到原格空间的内直和。 -/
theorem weights_internal : DirectSum.IsInternal (V F n ψ hψ) := by
  let I := W (S F) n
  letI : DecidableEq I := inferInstanceAs (DecidableEq (W (S F) n))
  classical
  let G := W (B F) n
  let χ := labelChar F n ψ hψ
  let A : I → Submodule ℂ (LocalLatticeSpace F n) := V F n ψ hψ
  haveI : FiniteDimensional ℂ (LocalLatticeSpace F n) := localLatticeSpace_finiteDimensional F n
  letI : Fintype G := Fintype.ofFinite _
  letI : Finite I := Nat.finite_of_card_ne_zero (by
    rw [show Nat.card I = _ from label_count F n]
    exact pow_ne_zero _ (residueCard_pos F).ne')
  letI : Fintype I := Fintype.ofFinite _
  let projWeight (i : I) : Module.End ℂ (LocalLatticeSpace F n) :=
    ∑ z : G, ((χ i)⁻¹ z) • (D (ι z)).val
  have acts (i j : I) (x : LocalLatticeSpace F n) (hx : x ∈ A j) :
      projWeight i x = (if i = j then (Fintype.card G : ℂ) else 0) • x := by
    have eig (z : G) : (D (ι z)).val x = χ j z • x := by
      change x ∈ V F n ψ hψ j at hx
      simp only [V, weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hx
      exact hx z
    change (∑ z : G, ((χ i)⁻¹ z) • (D (ι z)).val) x = _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, eig, smul_smul, ← Finset.sum_smul]
    change (∑ z : G, ((χ i)⁻¹ * χ j) z) • x = _
    rw [AddChar.sum_eq_ite]
    congr 1
    simp only [← AddChar.one_eq_zero, inv_mul_eq_one,
      (labelChar_bijective F n ψ hψ).injective.eq_iff, χ]
  have indep : iSupIndep A := by
    rw [iSupIndep_def]
    intro i
    have leker : (⨆ (j : I) (_ : j ≠ i), A j) ≤ LinearMap.ker (projWeight i) := by
      refine iSup_le fun j ↦ iSup_le fun hj x hx ↦ ?_
      change projWeight i x = 0
      rw [acts i j x hx, if_neg hj.symm, zero_smul]
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have hz : projWeight i x = 0 := leker hy
    rw [acts i i x hx, if_pos rfl, smul_eq_zero] at hz
    exact hz.resolve_left (by exact_mod_cast (Fintype.card_ne_zero (α := G)))
  have dim : (∑ i : I, Module.finrank ℂ (A i)) =
      Module.finrank ℂ (LocalLatticeSpace F n) := by
    rw [localLatticeSpace_finrank]
    simp only [A, weight_finrank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, show Nat.card I = _ from label_count F n, Nat.cast_id, ← pow_add]
    congr 1
    have hm : m F = ramificationIndex (Integers F) / 2 := rfl
    have hh : h F = ramificationIndex (Integers F) - m F := rfl
    have he : 2 * m F + (h F - m F) = ramificationIndex (Integers F) := by omega
    calc
      _ = (2 * m F + (h F - m F)) * n := by ring
      _ = _ := congrArg (· * n) he
  have internalOfFinrank {K : type_of% I} [Fintype K] [DecidableEq K]
      {M : type_of% (↥(LocalLatticeSpace F n))} [AddCommGroup M] [Module ℂ M]
      [FiniteDimensional ℂ M] (U : K → Submodule ℂ M) (hi : iSupIndep U)
      (hd : (∑ i : K, Module.finrank ℂ (U i)) = Module.finrank ℂ M) :
      DirectSum.IsInternal U := by
    let Φ := DirectSum.coeLinearMap U
    have hf : Function.Injective Φ := hi.dfinsupp_lsum_injective
    rw [← Module.finrank_directSum] at hd
    exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ) hd).mp hf⟩
  have specialized := @internalOfFinrank I _ _ (↥(LocalLatticeSpace F n)) _ _ _ A
  exact specialized indep dim

end Char2Theta.Dyadic.RamifiedLabels

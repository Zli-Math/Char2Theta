import Char2Theta.Section3.CongruenceOrder
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# 定理 3.5：模二同余子群上的格表示

在有限格函数上沿标签理想的正交补作部分 Fourier 展开，以平移和调制区分各分量，
证明原格表示限制到模二同余原像后的无重数分解，并计算分量数和每个分量的维数。
-/

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic
open Module
open scoped BigOperators Classical

/-- A finite direct sum on explicit coordinate spaces; the factors are irreducible and
pairwise inequivalent, and the displayed change of basis intertwines the original action. -/
def HasMultiplicityFreeBlocks {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (count dim : ℕ) : Prop :=
  ∃ (σ : Fin count → Representation ℂ G (Fin dim → ℂ))
    (E : V ≃ₗ[ℂ] (Fin count → Fin dim → ℂ)),
    (∀ g v i, E (ρ g v) i = σ i g (E v i)) ∧
    (∀ i, (σ i).IsIrreducible) ∧ Pairwise (fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))

/-- Extract diagonal blocks from a finite function model of an action. -/
private theorem diagonalBlocks {G V I D : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [Fintype I] [Fintype D] [DecidableEq D] [Nonempty D] (ρ : Representation ℂ G V)
    (E : V ≃ₗ[ℂ] (I → D → ℂ))
    (stable : ∀ g i, ∃ T : Module.End ℂ (D → ℂ), ∀ v, E (ρ g v) i = T (E v i))
    (separates : ∀ (i : I) (d : D) (j : I) (e : D), (i, d) ≠ (j, e) →
      ∃ (g : G) (w : I → D → ℂ), w i d ≠ w j e ∧
        ∀ v k x, E (ρ g v) k x = w k x * E v k x)
    (moves : ∀ (i : I) (d e : D), ∃ g : G, ∀ v, E v i = Pi.single d 1 →
      E (ρ g v) i = Pi.single e 1) :
    ∃ σ : I → Representation ℂ G (D → ℂ),
      (∀ g v i, E (ρ g v) i = σ i g (E v i)) ∧
      (∀ i, (σ i).IsIrreducible) ∧ Pairwise (fun i j ↦ IsEmpty ((σ i).Equiv (σ j))) := by
  classical
  choose T hT using stable
  let insert (i : I) (f : D → ℂ) := E.symm (Pi.single i f)
  have val (i : I) (f : D → ℂ) : E (insert i f) i = f := by simp [insert]
  let σ (i : I) : Representation ℂ G (D → ℂ) :=
    { toFun := fun g ↦ T g i
      map_one' := by
        apply LinearMap.ext
        intro f
        funext x
        exact congrFun (by simpa only [map_one, Module.End.one_apply, val] using
          (hT 1 i (insert i f)).symm) x
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro f
        funext x
        have he := (hT (g * h) i (insert i f)).symm
        rw [val, map_mul, Module.End.mul_apply, hT, hT, val] at he
        exact congrFun he x }
  have diag {g : G} {w : I → D → ℂ} (h : ∀ v k x, E (ρ g v) k x = w k x * E v k x)
      (k : I) (f : D → ℂ) (x : D) : σ k g f x = w k x * f x := by
    simpa only [hT, val, σ, MonoidHom.coe_mk, OneHom.coe_mk] using h (insert k f) k x
  have δ (i : I) (d e : D) : ∃ g : G, σ i g (Pi.single d 1) = Pi.single e 1 := by
    obtain ⟨g, h⟩ := moves i d e
    refine ⟨g, ?_⟩
    change T g i _ = _
    simpa only [hT, val] using h (insert i _) (val i _)
  refine ⟨σ, fun g v i ↦ hT g i v, ?_, ?_⟩
  · intro i
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
    · intro he
      have h : (1 : D → ℂ) ∈ (⊥ : Subrepresentation (σ i)) := he ▸ (by trivial)
      exact one_ne_zero (show (1 : D → ℂ) = 0 from h)
    · intro W
      by_cases hb : W.toSubmodule = ⊥
      · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
      right
      obtain ⟨f, hf, hn⟩ := W.toSubmodule.ne_bot_iff.mp hb
      obtain ⟨d, hd⟩ : ∃ d, f d ≠ 0 := by simpa [funext_iff] using hn
      let L := {p : G × (I → D → ℂ) // ∀ v k x, E (ρ p.1 v) k x = p.2 k x * E v k x}
      have sep (a b : D) (hab : a ≠ b) : ∃ l : L, l.val.2 i a ≠ l.val.2 i b := by
        obtain ⟨g, w, ne, hw⟩ := separates i a i b (fun h ↦ hab (congrArg Prod.snd h))
        exact ⟨⟨(g, w), hw⟩, ne⟩
      have hs := submodule_single_mem_of_separating_multipliers (fun l : L ↦ l.val.2 i) sep
        W.toSubmodule (fun l v hv ↦ by
          exact (funext (diag l.property i v)) ▸ W.apply_mem_toSubmodule l.val.1 hv) f hf d
      have h1 := W.toSubmodule.smul_mem (f d)⁻¹ hs
      rw [← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ hd] at h1
      apply Subrepresentation.toSubmodule_injective
      apply top_unique
      intro v _
      rw [← (Pi.basisFun ℂ D).sum_repr v]
      apply Submodule.sum_mem
      intro x _
      obtain ⟨g, hg⟩ := δ i d x
      apply W.toSubmodule.smul_mem
      rw [Pi.basisFun_apply, ← hg]
      exact W.apply_mem_toSubmodule g h1
  · intro i j hij
    refine ⟨fun u ↦ ?_⟩
    let d := Classical.choice (inferInstance : Nonempty D)
    have hz : u (Pi.single d 1) = 0 := by
      funext e
      obtain ⟨g, w, hne, hw⟩ := separates i d j e (fun h ↦ hij (congrArg Prod.fst h))
      have eig : σ i g (Pi.single d 1) = w i d • Pi.single d 1 := by
        funext x
        by_cases hx : x = d <;> simp [diag hw, hx]
      have hh := congrFun (u.toIntertwiningMap.isIntertwining (σ i) (σ j) g (Pi.single d 1)) e
      rw [eig, map_smul, diag hw] at hh
      exact (mul_eq_zero.mp (show (w i d - w j e) * u (Pi.single d 1) e = 0 by
        rw [sub_mul]
        exact sub_eq_zero.mpr hh)).resolve_left
          (sub_ne_zero.mpr hne)
    have h := u.injective (hz.trans (map_zero u).symm)
    simpa using congrFun h d

private theorem numberBlocks {G V I D : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [Fintype I] [Fintype D] [Nonempty D] (ρ : Representation ℂ G V)
    (E : V ≃ₗ[ℂ] (I → D → ℂ)) {m r : ℕ}
    (hi : Nat.card I = m) (hd : Nat.card D = r)
    (stable : ∀ g i, ∃ T : Module.End ℂ (D → ℂ), ∀ v, E (ρ g v) i = T (E v i))
    (sep : ∀ (i : I) (d : D) (j : I) (e : D), (i, d) ≠ (j, e) →
      ∃ (g : G) (w : I → D → ℂ), w i d ≠ w j e ∧
        ∀ v k x, E (ρ g v) k x = w k x * E v k x)
    (moves : ∀ (i : I) (d e : D), ∃ g : G, ∀ v, E v i = Pi.single d 1 →
      E (ρ g v) i = Pi.single e 1) : HasMultiplicityFreeBlocks ρ m r := by
  classical
  let a := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hi)).symm
  let b := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hd)).symm
  let B := LinearEquiv.funCongrLeft ℂ ℂ b
  let E' := E.trans ((LinearEquiv.funCongrLeft ℂ (D → ℂ) a).trans (LinearEquiv.piCongrRight (fun _ ↦ B)))
  letI : Nonempty (Fin r) := Nonempty.map b.symm inferInstance
  have single (x : Fin r) : B (Pi.single (b x) (1 : ℂ)) = Pi.single x 1 := by
    funext y
    change (Pi.single (b x) 1 : D → ℂ) (b y) = _
    simp [Pi.single_apply]
  obtain ⟨σ, h⟩ := diagonalBlocks ρ E' (by
    intro g i
    obtain ⟨T, hT⟩ := stable g (a i)
    refine ⟨B.conj T, fun v ↦ ?_⟩
    change B (E (ρ g v) (a i)) = _
    rw [hT, LinearEquiv.conj_apply_apply]
    exact (congrArg (fun t ↦ B (T t)) (B.symm_apply_apply _)).symm) (by
    intro i d j e ne
    obtain ⟨g, w, hw, hh⟩ := sep (a i) (b d) (a j) (b e) (fun h ↦ ne
      (Prod.ext (a.injective (congrArg Prod.fst h)) (b.injective (congrArg Prod.snd h))))
    exact ⟨g, fun k x ↦ w (a k) (b x), hw, fun v k x ↦ hh v (a k) (b x)⟩) (by
    intro i d e
    obtain ⟨g, hg⟩ := moves (a i) (b d) (b e)
    refine ⟨g, fun v hv ↦ ?_⟩
    change B (E (ρ g v) (a i)) = _
    rw [hg v (B.injective (hv.trans (single d).symm)), single])
  exact ⟨σ, E', h⟩

section PartialFourier
variable {H A D B : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup D] [AddCommGroup B]
  [Fintype B] [Fintype (AddChar B ℂ)] (θ : (A × D × B) ≃+ H)

/-- Fourier coefficients along the radical B, keeping the other two coordinates fixed. -/
private def blockCoordinates : (H → ℂ) ≃ₗ[ℂ] ((A × AddChar B ℂ) → D → ℂ) where
  toFun v i d := (AddChar.complexBasis B).equivFun (fun b ↦ v (θ (i.1, d, b))) i.2
  invFun c y := (AddChar.complexBasis B).equivFun.symm
    (fun χ ↦ c ((θ.symm y).1, χ) (θ.symm y).2.1) (θ.symm y).2.2
  left_inv v := by
    funext y
    obtain ⟨⟨a, d, b⟩, rfl⟩ := θ.surjective y
    simp only [θ.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv c := by
    funext i d
    simp only [θ.symm_apply_apply, LinearEquiv.apply_symm_apply]
  map_add' v w := by
    funext i d
    exact congrFun (map_add (AddChar.complexBasis B).equivFun
      (fun b ↦ v (θ (i.1, d, b))) (fun b ↦ w (θ (i.1, d, b)))) i.2
  map_smul' z v := by
    funext i d
    exact congrFun (map_smul (AddChar.complexBasis B).equivFun z (fun b ↦ v (θ (i.1, d, b)))) i.2

private theorem characterCoefficients_shift (f : B → ℂ) (c : ℂ) (u : B) :
    (AddChar.complexBasis B).equivFun (fun b ↦ c * f (b - u)) =
      fun χ ↦ (c * χ (-u)) * (AddChar.complexBasis B).equivFun f χ := by
  let basis := AddChar.complexBasis B
  have eval (y : B) : ∑ χ, basis.equivFun f χ * χ y = f y := by
    have h := congrFun (basis.sum_equivFun f) y
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis, AddChar.complexBasis_apply] using h
  apply basis.equivFun.apply_eq_iff_eq_symm_apply.mpr
  funext y
  change _ = (basis.equivFun.symm _) y
  rw [Basis.equivFun_symm_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis, AddChar.complexBasis_apply]
  rw [← eval (y - u), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

private theorem blockCoordinates_weighted {v v' : H → ℂ} (t : D) (u : B) (w : A → D → ℂ)
    (h : ∀ a d b, v' (θ (a, d, b)) = w a d * v (θ (a, d - t, b - u))) (i : A × AddChar B ℂ) (d : D) :
    blockCoordinates θ v' i d =
      (w i.1 d * i.2 (-u)) * blockCoordinates θ v i (d - t) := by
  change (AddChar.complexBasis B).equivFun (fun b ↦ v' (θ (i.1, d, b))) i.2 = _
  simp_rw [h]
  exact congrFun (characterCoefficients_shift (fun b ↦ v (θ (i.1, d - t, b))) (w i.1 d) u) i.2

end PartialFourier

/-- In coordinates (a, d, b), translations move the d-coordinate inside a block and the
radical translations act by the character of b. Modulations distinguish the (a, d) pairs. -/
private theorem splitFunctionModel {G V A D B : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup A] [AddCommGroup D] [AddCommGroup B] [Fintype A] [Fintype D] [Fintype B]
    (ρ : Representation ℂ G V) (L : V ≃ₗ[ℂ] ((A × D × B) → ℂ)) {m r : ℕ}
    (hm : Nat.card A * Nat.card B = m) (hr : Nat.card D = r)
    (normal : ∀ g, ∃ (t : D) (u : B) (w : A → D → ℂ), ∀ v a d b,
      L (ρ g v) (a, d, b) = w a d * L v (a, d - t, b - u))
    (translate : ∀ (t : D) (u : B), ∃ g, ∀ v a d b,
      L (ρ g v) (a, d, b) = L v (a, d - t, b - u))
    (modulate : ∀ p q : A × D, p ≠ q →
      ∃ (g : G) (w : A → D → ℂ), w p.1 p.2 ≠ w q.1 q.2 ∧
        ∀ v a d b, L (ρ g v) (a, d, b) = w a d * L v (a, d, b)) :
    HasMultiplicityFreeBlocks ρ m r := by
  classical
  let θ := AddEquiv.refl (A × D × B)
  let E := L.trans (blockCoordinates θ)
  have weighted {g : G} {t : D} {u : B} {w : A → D → ℂ}
      (h : ∀ v a d b, L (ρ g v) (a, d, b) = w a d * L v (a, d - t, b - u))
      (v : V) (i : A × AddChar B ℂ) (d : D) :
      E (ρ g v) i d = (w i.1 d * i.2 (-u)) * E v i (d - t) :=
    blockCoordinates_weighted θ t u w (h v) i d
  have shift (t : D) (u : B) : ∃ g : G, ∀ v (i : A × AddChar B ℂ) d,
      E (ρ g v) i d = i.2 (-u) * E v i (d - t) := by
    obtain ⟨g, hg⟩ := translate t u
    refine ⟨g, fun v i d ↦ ?_⟩
    simpa only [one_mul] using weighted (w := fun _ _ ↦ 1) (fun v a d b ↦ (hg v a d b).trans (one_mul _).symm) v i d
  apply numberBlocks ρ E (by simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, AddChar.card_eq] using hm) hr
  · intro g i
    obtain ⟨t, u, w, hw⟩ := normal g
    let T : Module.End ℂ (D → ℂ) :=
      { toFun := fun f d ↦ (w i.1 d * i.2 (-u)) * f (d - t)
        map_add' := fun f h ↦ funext fun d ↦ mul_add _ _ _
        map_smul' := fun z f ↦ funext fun d ↦ mul_left_comm _ z _ }
    exact ⟨T, fun v ↦ funext (weighted hw v i)⟩
  · rintro ⟨a, χ⟩ d ⟨a', χ'⟩ d' ne
    by_cases he : (a, d) = (a', d')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hc : χ ≠ χ' := fun h ↦ ne (h ▸ rfl)
      obtain ⟨b, hb⟩ : ∃ b, χ b ≠ χ' b := by
        by_contra! h
        exact hc (DFunLike.ext _ _ h)
      obtain ⟨g, hg⟩ := shift 0 (-b)
      exact ⟨g, fun k _ ↦ k.2 b, hb, fun v k x ↦ by simpa using hg v k x⟩
    · obtain ⟨g, w, hw, hg⟩ := modulate (a, d) (a', d') he
      refine ⟨g, fun k x ↦ w k.1 x, hw, fun v k x ↦ ?_⟩
      simpa using weighted (t := 0) (u := 0) (w := w)
        (fun v a d b ↦ by simpa using hg v a d b) v k x
  · intro i d e
    obtain ⟨g, hg⟩ := shift (e - d) 0
    refine ⟨g, fun v hv ↦ funext fun x ↦ ?_⟩
    rw [hg, hv]
    by_cases h : x = e
    · subst x; simp
    · have hn : x - (e - d) ≠ d := by
        intro he
        apply h
        calc x = d + (e - d) := sub_eq_iff_eq_add.mp he
             _ = e := by abel
      simp [h, hn]

private theorem splitLabelFlag {G V H : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module F₂ H] [Finite H] (ρ : Representation ℂ G V)
    (L : V ≃ₗ[ℂ] (H → ℂ)) (J K : Submodule F₂ H) (hle : K ≤ J)
    (β : LinearMap.BilinForm F₂ H)
    (rad : ∀ y : H, (∀ c : J, β c.val y = 0) ↔ y ∈ K)
    {s r : ℕ} (hH : Nat.card H = s * Nat.card J) (hK : Nat.card K = s)
    (hJ : Nat.card J = r * Nat.card K)
    (normal : ∀ g, ∃ (z : ℂ) (c t : J), ∀ v y,
      L (ρ g v) y = (z * sign (β c.val (y - t.val))) * L v (y - t.val))
    (hX : ∀ t : J, ∃ g, ∀ v y, L (ρ g v) y = L v (y - t.val))
    (hZ : ∀ c : J, ∃ g, ∀ v y, L (ρ g v) y = sign (β c.val y) * L v y) :
    HasMultiplicityFreeBlocks ρ (s * s) r := by
  classical
  let B := K.comap J.subtype
  obtain ⟨A, hA⟩ := J.exists_isCompl
  obtain ⟨D, hD⟩ := B.exists_isCompl
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite B
  let inner := D.prodEquivOfIsCompl B hD.symm
  let outer := A.prodEquivOfIsCompl J hA.symm
  let θ := ((LinearEquiv.refl F₂ A).prodCongr inner).trans outer
  let E := L.trans (LinearEquiv.funCongrLeft ℂ ℂ θ.toEquiv)
  let inc (b : B) : K := ⟨b.val.val, b.property⟩
  let bk : B ≃ K :=
    { toFun := inc
      invFun := fun b ↦ ⟨⟨b.val, hle b.property⟩, b.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have cB : Nat.card B = s := (Nat.card_congr bk).trans hK
  have cA : Nat.card A = s := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := J)) (by
    rw [← Nat.card_prod, Nat.card_congr outer.toEquiv, hH])
  have cD : Nat.card D = r := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := B)) (by
    rw [← Nat.card_prod, Nat.card_congr inner.toEquiv, hJ, Nat.card_congr bk])
  have split (a : A) (d t : D) (b u : B) :
      θ (a, d, b) - (inner (t, u)).val = θ (a, d - t, b - u) := by
    change a.val + (d.val.val + b.val.val) - (t.val.val + u.val.val) =
      a.val + ((d.val.val - t.val.val) + (b.val.val - u.val.val))
    abel
  have phase (c : J) (a : A) (d : D) (b : B) :
      β c.val (θ (a, d, b)) = β c.val (θ (a, d, 0)) := by
    change β c.val (a.val + (d.val.val + b.val.val)) = β c.val (a.val + (d.val.val + 0))
    simp [map_add, (rad b.val.val).mpr b.property c]
  apply splitFunctionModel ρ E (by rw [cA, cB]) cD
  · intro g
    obtain ⟨z, c, t, h⟩ := normal g
    obtain ⟨⟨t, u⟩, rfl⟩ := inner.surjective t
    refine ⟨t, u, fun a d ↦ z * sign (β c.val (θ (a, d - t, 0))), fun v a d b ↦ ?_⟩
    change L (ρ g v) (θ (a, d, b)) = _ * L v (θ (a, d - t, b - u))
    rw [h, split, phase c a (d - t) (b - u)]
  · intro t u
    obtain ⟨g, hg⟩ := hX (inner (t, u))
    exact ⟨g, fun v a d b ↦ (hg v (θ (a, d, b))).trans (congrArg (L v) (split a d t b u))⟩
  · rintro ⟨a, d⟩ ⟨a', d'⟩ ne
    have nn : θ (a, d, 0) - θ (a', d', 0) ∉ K := by
      intro h
      let y := θ (a, d, 0) - θ (a', d', 0)
      let b : B := ⟨⟨y, hle h⟩, h⟩
      have hb : θ (0, 0, b) = y := by change 0 + (0 + y) = y; simp
      have he := θ.injective (hb.trans (map_sub θ (a, d, 0) (a', d', 0)).symm)
      have he1 : (0 : A) = a - a' := congrArg Prod.fst he
      have he2 : (0 : D) = d - d' := congrArg (fun p : A × D × B ↦ p.2.1) he
      exact ne (Prod.ext (sub_eq_zero.mp he1.symm) (sub_eq_zero.mp he2.symm))
    obtain ⟨c, hc⟩ : ∃ c : J, β c.val (θ (a, d, 0)) ≠ β c.val (θ (a', d', 0)) := by
      by_contra! hh
      exact nn ((rad _).mp (fun c ↦ by rw [map_sub, hh c, sub_self]))
    obtain ⟨g, hg⟩ := hZ c
    refine ⟨g, fun a d ↦ sign (β c.val (θ (a, d, 0))), sign_injective.ne hc, fun v a d b ↦ ?_⟩
    exact (hg v (θ (a, d, b))).trans (congrArg (fun x ↦ sign x * L v (θ (a, d, b))) (phase c a d b))

section LatticeLabels
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] (n : ℕ)

private def labelLayer (s : ℕ) : Submodule F₂ (Fin n → R (Integers F)) :=
  Submodule.pi Set.univ (fun _ ↦ (residueIdealLayer F s).restrictScalars F₂)

private theorem mem_labelLayer (s : ℕ) (v : Fin n → R (Integers F)) :
    v ∈ labelLayer F n s ↔ ∀ i, v i ∈ residueIdealLayer F s :=
  ⟨fun h i ↦ h i (Set.mem_univ i), fun h i _ ↦ h i⟩

private theorem card_labelLayer (s : ℕ) (hs : s ≤ ramificationIndex (Integers F)) :
    Nat.card (labelLayer F n s) = residueCard F ^ (n * (ramificationIndex (Integers F) - s)) := by
  let e : labelLayer F n s ≃ (Fin n → residueIdealLayer F s) :=
    { toFun := fun v i ↦ ⟨v.val i, (mem_labelLayer F n s v.val).mp v.property i⟩
      invFun := fun v ↦ ⟨fun i ↦ (v i).val, (mem_labelLayer F n s _).mpr (fun i ↦ (v i).property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, residueIdealLayer_card F s hs, ← pow_mul, Nat.mul_comm]

private theorem labelLayer_radical (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ) (s : ℕ)
    (hs : s ≤ ramificationIndex (Integers F)) (v : Fin n → R (Integers F)) :
    (∀ c : labelLayer F n s, binaryLatticePairing F ψ hψ n c.val v = 0) ↔
      v ∈ labelLayer F n (ramificationIndex (Integers F) - s) := by
  classical
  rw [mem_labelLayer]
  constructor
  · intro h i
    apply (residueIdealLayer_annihilator F ψ hψ s hs _).mp
    intro a ha
    have hmem : Pi.single i a ∈ labelLayer F n s := by
      apply (mem_labelLayer F n s _).mpr
      intro j
      by_cases hj : j = i
      · subst j; simpa using ha
      · simp [hj]
    have hx := h ⟨Pi.single i a, hmem⟩
    change binaryCharacter F ψ hψ (dotProduct (Pi.single i a) v) = 0 at hx
    simpa [single_dotProduct, mul_comm] using hx
  · intro h c
    change binaryCharacter F ψ hψ (∑ i, c.val i * v i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ ↦ by
      rw [mul_comm]
      exact (residueIdealLayer_annihilator F ψ hψ s hs _).mpr (h i) _ ((mem_labelLayer F n s _).mp c.property i))

end LatticeLabels

/-- In the finite lattice model a Pauli operator modulates before it translates. -/
private theorem pauliJ_action (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
    [FiniteDimensional ℚ_[2] F] (n : ℕ) (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ)
    [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
    (u : (Module.End ℂ (LocalLatticeSpace F n))ˣ) (hu : u ∈ pauliJ F n ψ hψ) :
    let J := labelLayer F n (ramificationIndex (Integers F) / 2)
    let L := latticeEquivFinite F n
    ∃ (z : ℂ) (c t : J), ∀ v y, L (u.val v) y =
      (z * sign (binaryLatticePairing F ψ hψ n c.val (y - t.val))) * L v (y - t.val) := by
  obtain ⟨z, _, a, b, ha, hb, he⟩ := (mem_pauliJ_iff F n ψ hψ u).mp hu
  refine ⟨z.val, ⟨a, (mem_labelLayer F n _ a).mpr ha⟩, ⟨b, (mem_labelLayer F n _ b).mpr hb⟩, ?_⟩
  intro v y
  rw [he]
  change latticeEquivFinite F n ((latticeScalar F n z).val ((latticePauliX F n ψ hψ b).val
    ((latticePauliZ F n ψ hψ a).val v))) y = _
  simp only [latticeScalar_apply, map_smul, Pi.smul_apply, smul_eq_mul, latticePauliX_finite,
    finitePauliX, LinearMap.coe_mk, AddHom.coe_mk, latticePauliZ_finite, finitePauliZ]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 400000 in
private theorem restriction_of_pauli_image (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
    [FiniteDimensional ℚ_[2] F] (n : ℕ) (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ)
    [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] {G : Type*} [Group G]
    (ρ : Representation ℂ G (LocalLatticeSpace F n)) (h : ρ.asGroupHom.range = pauliJ F n ψ hψ) :
    let e := ramificationIndex (Integers F)
    let q := residueCard F
    HasMultiplicityFreeBlocks (G := G) (V := LocalLatticeSpace F n) ρ
      (q ^ (2 * n * (e / 2))) (q ^ (n * (e % 2))) := by
  classical
  let e := ramificationIndex (Integers F)
  let q := residueCard F
  let J := labelLayer F n (e / 2)
  let K := labelLayer F n (e - e / 2)
  let L := latticeEquivFinite F n
  let β := binaryLatticePairing F ψ hψ n
  have hle : K ≤ J := by
    intro v hv
    apply (mem_labelLayer F n _ _).mpr
    intro i
    exact Ideal.map_mono (Ideal.pow_le_pow_right (show e / 2 ≤ e - e / 2 by omega))
      ((mem_labelLayer F n _ _).mp hv i)
  have cardK : Nat.card K = q ^ (n * (e / 2)) := by
    change Nat.card (labelLayer F n (e - e / 2)) = _
    rw [card_labelLayer F n _ (Nat.sub_le _ _), show e - (e - e / 2) = e / 2 by omega]
  have cardJ : Nat.card J = q ^ (n * (e - e / 2)) := card_labelLayer F n _ (Nat.div_le_self e 2)
  have realizes (u : (Module.End ℂ (LocalLatticeSpace F n))ˣ) (hu : u ∈ pauliJ F n ψ hψ)
      (T : LocalLatticeSpace F n → (Fin n → R (Integers F)) → ℂ)
      (acts : ∀ v y, L (u.val v) y = T v y) :
      ∃ g : G, ∀ v y, L (ρ g v) y = T v y := by
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (show u ∈ ρ.asGroupHom.range from h.ge hu)
    exact ⟨g, fun v y ↦ (congrArg (fun w : (Module.End ℂ (LocalLatticeSpace F n))ˣ ↦ L (w.val v) y) hg).trans
      (acts v y)⟩
  have cardH : Nat.card (Fin n → R (Integers F)) = q ^ (n * (e / 2)) * Nat.card J := by
    rw [Nat.card_fun, Nat.card_fin, card_R, cardJ, ← pow_mul, ← pow_add, ← Nat.mul_add]
    congr 1
    rw [Nat.mul_comm e, Nat.add_sub_of_le (Nat.div_le_self e 2)]
  have cardJK : Nat.card J = q ^ (n * (e % 2)) * Nat.card K := by
    rw [cardJ, cardK, ← pow_add, ← Nat.mul_add]
    congr 2
    omega
  have res := splitLabelFlag (G := G) (V := LocalLatticeSpace F n) ρ L J K hle β
    (labelLayer_radical F n ψ hψ _ (Nat.div_le_self e 2)) cardH cardK cardJK
    (fun g ↦ pauliJ_action F n ψ hψ (ρ.asGroupHom g) (h.le (show ρ.asGroupHom g ∈ ρ.asGroupHom.range from ⟨g, rfl⟩)))
    (fun t ↦ realizes (latticePauliX F n ψ hψ t.val)
      (latticePauliX_mem_pauliJ F n ψ hψ t.val ((mem_labelLayer F n (e / 2) t.val).mp t.property))
      (fun v y ↦ L v (y - t.val)) (fun v y ↦ congrFun (latticePauliX_finite F n ψ hψ t.val v) y))
    (fun c ↦ realizes (latticePauliZ F n ψ hψ c.val)
      (latticePauliZ_mem_pauliJ F n ψ hψ c.val ((mem_labelLayer F n (e / 2) c.val).mp c.property))
      (fun v y ↦ sign (β c.val y) * L v y)
      (fun v y ↦ congrFun (latticePauliZ_finite F n ψ hψ c.val v) y))
  have count : q ^ (n * (e / 2)) * q ^ (n * (e / 2)) = q ^ (2 * n * (e / 2)) := by
    rw [← pow_add]
    congr 1
    ring
  exact (congrArg (fun m ↦ HasMultiplicityFreeBlocks (V := LocalLatticeSpace F n)
    (G := G) ρ m (q ^ (n * (e % 2)))) count).mp res

/-- Theorem 3.5. The restriction of the original lattice representation to the lifted
level-two subgroup is the sum of q^(2n⌊e / 2⌋) pairwise inequivalent irreducibles,
each of dimension q^(n(e mod 2)). -/
theorem theorem_3_5 (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
    [FiniteDimensional ℚ_[2] F] (n : ℕ) (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ)
    [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] (hn : 0 < n) :
    let e := ramificationIndex (Integers F)
    let q := residueCard F
    let N := (metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)
    HasMultiplicityFreeBlocks (V := LocalLatticeSpace F n) (G := ↥N) ((tauL F n ψ hψ).comp N.subtype)
      (q ^ (2 * n * (e / 2))) (q ^ (n * (e % 2))) := by
  let N := (metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)
  exact restriction_of_pauli_image F n ψ hψ (G := ↥N) ((tauL F n ψ hψ).comp N.subtype)
    ((MonoidHom.restrict_range N (tauL F n ψ hψ).asGroupHom).trans
      (metaplecticLevelTwo_tauL_image F n ψ hψ hn))

private theorem irreducible_iff_one_block {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {m r : ℕ} (h : HasMultiplicityFreeBlocks ρ m r)
    (hm : 0 < m) (hr : 0 < r) : ρ.IsIrreducible ↔ m = 1 := by
  classical
  obtain ⟨σ, E, act, irr, _⟩ := h
  let i : Fin m := ⟨0, hm⟩
  let p : ρ.IntertwiningMap (σ i) :=
    { toLinearMap := (LinearMap.proj i).comp E.toLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext (fun v ↦ act g v i) }
  have eval (v : V) : p v = E v i := rfl
  have surj : Function.Surjective p := fun f ↦
    ⟨E.symm (fun _ ↦ f), by rw [eval, E.apply_symm_apply]⟩
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  constructor
  · intro hρ
    letI := hρ
    have inj := (Representation.IsIrreducible.injective_or_eq_zero p).resolve_right (by
      intro he
      obtain ⟨v, hv⟩ := surj 1
      exact one_ne_zero (α := Fin r → ℂ) (by simpa [he] using hv.symm))
    have he := (E.symm.trans (LinearEquiv.ofBijective p.toLinearMap ⟨inj, surj⟩)).finrank_eq
    apply Nat.eq_of_mul_eq_mul_right hr
    simpa [Module.finrank_pi_fintype] using he
  · rintro rfl
    have inj : Function.Injective p := fun x y hxy ↦ E.injective (funext fun j ↦
      Subsingleton.elim i j ▸ (show E x i = E y i from hxy))
    exact (Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr
      (((Representation.IntertwiningMap.equivLinearMapAsModule ρ (σ i) p).isSimpleModule_iff_of_bijective
        ⟨inj, surj⟩).mpr ((Representation.irreducible_iff_isSimpleModule_asModule (σ i)).mp (irr i)))

/-- In positive rank the restriction to the level-two preimage is irreducible exactly
in the unramified case (§§3.3.1–3.3.2). -/
theorem levelTwoTau_irreducible_iff (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
    [FiniteDimensional ℚ_[2] F] (n : ℕ) (ψ : AddChar F ℂˣ)
    (hψ : HasConductorFour (Integers F).toSubring ψ)
    [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] (hn : 0 < n) :
    let N := (metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)
    Representation.IsIrreducible (k := ℂ) (V := LocalLatticeSpace F n) (G := ↥N)
      ((tauL F n ψ hψ).comp N.subtype) ↔ ramificationIndex (Integers F) = 1 := by
  let e := ramificationIndex (Integers F)
  let N := (metaplecticKlevel F n ψ hψ 2).subgroupOf (metaplecticK F n ψ hψ)
  let ρ : Representation ℂ N (LocalLatticeSpace F n) := (tauL F n ψ hψ).comp N.subtype
  change Representation.IsIrreducible (k := ℂ) (G := ↥N) (V := LocalLatticeSpace F n) ρ ↔ e = 1
  rw [irreducible_iff_one_block (G := ↥N) (V := LocalLatticeSpace F n) ρ (theorem_3_5 F n ψ hψ hn)
    (pow_pos (residueCard_pos F) _) (pow_pos (residueCard_pos F) _)]
  have hq : residueCard F ≠ 1 := (Finite.one_lt_card (α := Residue F)).ne'
  have he : 0 < e := ramificationIndex_pos F
  change residueCard F ^ (2 * n * (e / 2)) = 1 ↔ e = 1
  simp only [Nat.pow_eq_one, hq, Nat.mul_eq_zero, hn.ne', Nat.reduceEqDiff, false_or, or_false]
  omega

end Char2Theta.Dyadic

import Char2Theta.Section2.CanonicalRoots

/-!
# 积分辛矩阵与格表示（§2，命题 2.1）

本文件证明积分规范根提升生成原 `metaplecticK`，并在原来的 `LocalLatticeSpace`
和 `tauL` 上证明命题 2.1 的不可约性。局部整环上的消元与对称剪切给出投影满射；
保留准确 Gaussian 标量的单位对角根词及负 Weil 缺陷补上中心 −1。
长根相位区分模二标签，有限次线性组合抽取 delta 分量；实际 Weyl 算子的有限
Fourier 公式保留 Weil 标量，其非零矩阵系数连接全部 delta 基。生成性使用原文
正秩条件；不可约性亦适用于零秩。
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Char2Theta.Dyadic
noncomputable section
open scoped Classical

/-- A separating family of diagonal operators extracts every coordinate in a stable submodule. -/
theorem submodule_single_mem_of_separating_multipliers
    {k α ι : Type*} [Field k] [Fintype α] [DecidableEq α]
    (w : ι → α → k) (hw : ∀ a b, a ≠ b → ∃ i, w i a ≠ w i b)
    (W : Submodule k (α → k))
    (hW : ∀ i f, f ∈ W → (fun a ↦ w i a * f a) ∈ W)
    (f : α → k) (hf : f ∈ W) (a : α) : Pi.single a (f a) ∈ W := by
  classical
  have aux (s : Finset α) : ∃ g : α → k, g ∈ W ∧ g a = f a ∧
      ∀ b ∈ s, b ≠ a → g b = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, hf, rfl, by simp⟩
    | @insert b s hbs ih =>
      obtain ⟨g, hg, hga, hgs⟩ := ih
      by_cases hba : b = a
      · subst b
        exact ⟨g, hg, hga, by simpa using hgs⟩
      obtain ⟨i, hi⟩ := hw a b (Ne.symm hba)
      let c := (w i a - w i b)⁻¹
      let h : α → k := c • ((fun x ↦ w i x * g x) - w i b • g)
      refine ⟨h, W.smul_mem c (W.sub_mem (hW i g hg) (W.smul_mem _ hg)), ?_, ?_⟩
      · change c * (w i a * g a - w i b * g a) = f a
        rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hi), one_mul, hga]
      · intro x hx hxa
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [h]
        · simp [h, hgs x hx hxa]
  obtain ⟨g, hg, hga, hgs⟩ := aux Finset.univ
  have he : g = Pi.single a (f a) := by
    funext b
    by_cases hba : b = a
    · subst b; simpa using hga
    · simp [hba, hgs b (Finset.mem_univ b) hba]
  exact he ▸ hg

/-- Symmetric pivot over a local ring, lifted from the residue-field pivot. -/
theorem symplectic_local_symmetric_pivot {O : Type*} [CommRing O] [IsLocalRing O]
    {n : ℕ} (g : K O n) :
    ∃ X : Matrix (Fin n) (Fin n) O, X.IsSymm ∧
      IsUnit (g.val.toBlocks₁₁ + X * g.val.toBlocks₂₁) := by
  classical
  let r := IsLocalRing.residue O
  let g' : K (IsLocalRing.ResidueField O) n := symplecticMap n r g
  obtain ⟨Y, hY, hu⟩ := symplectic_exists_symmetric_pivot g'
  choose s hs using (IsLocalRing.residue_surjective (R := O))
  let X := Y.map s
  have hX : X.map r = Y := Matrix.ext fun i j ↦ hs (Y i j)
  refine ⟨X, hY.map s, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change r (Matrix.det (g.val.toBlocks₁₁ + X * g.val.toBlocks₂₁)) ≠ 0
  rw [RingHom.map_det, map_add, map_mul]
  change Matrix.det (g.val.toBlocks₁₁.map r + X.map r * g.val.toBlocks₂₁.map r) ≠ 0
  rw [hX]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- An invertible matrix over a local ring has a unit in every column. -/
theorem local_matrix_unit_column {O ι : Type*} [CommRing O] [IsLocalRing O]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι O) (hM : IsUnit M) (j : ι) :
    ∃ i, IsUnit (M i j) := by
  classical
  by_contra h
  push Not at h
  let f := IsLocalRing.residue O
  have hz : (M.map f).det = 0 := Matrix.det_eq_zero_of_column_eq_zero j (by
    intro i
    change f (M i j) = 0
    by_contra hi
    exact h i ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi))
  have hu := ((Matrix.isUnit_iff_isUnit_det M).mp hM).map f
  rw [RingHom.map_det] at hu
  exact hu.ne_zero hz

/-- Integral elementary operations split off the last coordinate over a local domain. -/
theorem local_matrix_block_reduction {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) O)
    (hM : IsUnit M) :
    ∃ L L' : List (Matrix.TransvectionStruct (Fin r ⊕ Unit) O),
      Matrix.IsTwoBlockDiagonal ((L.map Matrix.TransvectionStruct.toMatrix).prod * M *
        (L'.map Matrix.TransvectionStruct.toMatrix).prod) := by
  classical
  let f : O →+* FractionRing O := algebraMap O (FractionRing O)
  have hf : Function.Injective f := IsFractionRing.injective O (FractionRing O)
  have split (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) O)
      (hN : IsUnit (N (Sum.inr ()) (Sum.inr ()))) :
      ∃ L L' : List (Matrix.TransvectionStruct (Fin r ⊕ Unit) O),
        Matrix.IsTwoBlockDiagonal ((L.map Matrix.TransvectionStruct.toMatrix).prod * N *
          (L'.map Matrix.TransvectionStruct.toMatrix).prod) := by
    obtain ⟨u, hu⟩ := hN
    let L : List (Matrix.TransvectionStruct (Fin r ⊕ Unit) O) := List.ofFn fun i : Fin r ↦
      ⟨Sum.inl i, Sum.inr (), by simp, -N (Sum.inl i) (Sum.inr ()) * (u⁻¹ : Oˣ)⟩
    let L' : List (Matrix.TransvectionStruct (Fin r ⊕ Unit) O) := List.ofFn fun i : Fin r ↦
      ⟨Sum.inr (), Sum.inl i, by simp, -N (Sum.inr ()) (Sum.inl i) * (u⁻¹ : Oˣ)⟩
    let Nf := N.map f
    have hmap (i j : Fin r ⊕ Unit) (c : O) :
        f.mapMatrix (Matrix.transvection i j c) = Matrix.transvection i j (f c) := by
      ext a b
      by_cases hi : i = a <;> by_cases hj : j = b <;>
        simp [Matrix.transvection, Matrix.single, Matrix.one_apply, map_add, hi, hj]
    have huinv : f (u⁻¹ : Oˣ) = (Nf (Sum.inr ()) (Sum.inr ()))⁻¹ := by
      simpa only [hu, Nf, Matrix.map_apply] using map_units_inv f u
    have hL : f.mapMatrix (L.map Matrix.TransvectionStruct.toMatrix).prod =
        (Matrix.Pivot.listTransvecCol Nf).prod := by
      rw [map_list_prod]
      simp only [L, List.map_ofFn, Function.comp_def, Matrix.TransvectionStruct.toMatrix_mk,
        hmap, map_mul, map_neg, huinv]
      rfl
    have hL' : f.mapMatrix (L'.map Matrix.TransvectionStruct.toMatrix).prod =
        (Matrix.Pivot.listTransvecRow Nf).prod := by
      rw [map_list_prod]
      simp only [L', List.map_ofFn, Function.comp_def, Matrix.TransvectionStruct.toMatrix_mk,
        hmap, map_mul, map_neg, huinv]
      rfl
    have hNf : Nf (Sum.inr ()) (Sum.inr ()) ≠ 0 := by
      change f (N (Sum.inr ()) (Sum.inr ())) ≠ 0
      rw [← hu]
      exact (u.isUnit.map f).ne_zero
    have hdiag := Matrix.Pivot.isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow Nf hNf
    have he : f.mapMatrix ((L.map Matrix.TransvectionStruct.toMatrix).prod * N *
        (L'.map Matrix.TransvectionStruct.toMatrix).prod) =
      (Matrix.Pivot.listTransvecCol Nf).prod * Nf * (Matrix.Pivot.listTransvecRow Nf).prod := by
      rw [map_mul, map_mul, hL, hL']
      rfl
    refine ⟨L, L', ?_, ?_⟩
    · ext i j
      apply hf
      change f _ = f (0 : O)
      rw [map_zero]
      exact (congrFun (congrFun he (Sum.inl i)) (Sum.inr j)).trans
        (congrFun (congrFun hdiag.1 i) j)
    · ext i j
      apply hf
      change f _ = f (0 : O)
      rw [map_zero]
      exact (congrFun (congrFun he (Sum.inr i)) (Sum.inl j)).trans
        (congrFun (congrFun hdiag.2 i) j)
  by_cases hlast : IsUnit (M (Sum.inr ()) (Sum.inr ()))
  · exact split M hlast
  obtain ⟨j, hj⟩ := local_matrix_unit_column M hM (Sum.inr ())
  have hjlast : Sum.inr () ≠ j := by rintro rfl; exact hlast hj
  let t : Matrix.TransvectionStruct (Fin r ⊕ Unit) O := ⟨Sum.inr (), j, hjlast, 1⟩
  have hp : IsUnit ((t.toMatrix * M) (Sum.inr ()) (Sum.inr ())) := by
    have he : (t.toMatrix * M) (Sum.inr ()) (Sum.inr ()) =
        M (Sum.inr ()) (Sum.inr ()) + M j (Sum.inr ()) := by
      simp [t, Matrix.transvection_mul_apply_same]
    rw [he]
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_add]
    have hz : IsLocalRing.residue O (M (Sum.inr ()) (Sum.inr ())) = 0 := by
      by_contra h
      exact hlast ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
    rw [hz, zero_add]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hj
  obtain ⟨L, L', h⟩ := split (t.toMatrix * M) hp
  refine ⟨L ++ [t], L', ?_⟩
  simpa only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    Matrix.mul_assoc] using h

/-- Diagonal reduction over the actual local domain uses integral transvections throughout. -/
theorem local_matrix_diagonal_reduction {O ι : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι O) (hM : IsUnit M) :
    ∃ (L L' : List (Matrix.TransvectionStruct ι O)) (D : ι → O),
      (L.map Matrix.TransvectionStruct.toMatrix).prod * M *
        (L'.map Matrix.TransvectionStruct.toMatrix).prod = Matrix.diagonal D := by
  classical
  open Matrix Matrix.TransvectionStruct in
  have transport {α : Type _} {β : Type _} [Fintype α] [DecidableEq α]
      [Fintype β] [DecidableEq β] (A : Matrix α α O) (e : α ≃ β)
      (h : ∃ (L L' : List (TransvectionStruct β O)) (D : β → O),
        (L.map toMatrix).prod * reindexAlgEquiv O O e A * (L'.map toMatrix).prod = diagonal D) :
      ∃ (L L' : List (TransvectionStruct α O)) (D : α → O),
        (L.map toMatrix).prod * A * (L'.map toMatrix).prod = diagonal D := by
    obtain ⟨L, L', D, hd⟩ := h
    refine ⟨L.map (reindexEquiv e.symm), L'.map (reindexEquiv e.symm), D ∘ e, ?_⟩
    have he : A = reindexAlgEquiv O O e.symm (reindexAlgEquiv O O e A) := by simp
    rw [he]
    simp_rw [List.map_map, toMatrix_reindexEquiv_prod, ← map_mul, hd]
    simp
  open Matrix Matrix.TransvectionStruct in
  have aux (m : ℕ) : ∀ A : Matrix (Fin m) (Fin m) O, IsUnit A →
      ∃ (L L' : List (TransvectionStruct (Fin m) O)) (D : Fin m → O),
        (L.map toMatrix).prod * A * (L'.map toMatrix).prod = diagonal D := by
    induction m with
    | zero =>
      intro A _
      exact ⟨[], [], fun _ ↦ 1, Subsingleton.elim _ _⟩
    | succ m ih =>
      intro A hA
      let e : Fin (m + 1) ≃ Fin m ⊕ Unit := Fintype.equivOfCardEq (by simp)
      apply transport A e
      let N := reindexAlgEquiv O O e A
      have hN : IsUnit N := hA.map (reindexAlgEquiv O O e)
      obtain ⟨L₁, L₁', hblock⟩ := local_matrix_block_reduction N hN
      let N' := (L₁.map toMatrix).prod * N * (L₁'.map toMatrix).prod
      have hN' : IsUnit N' := by
        apply (isUnit_iff_isUnit_det _).mpr
        simpa [N', det_mul] using (isUnit_iff_isUnit_det N).mp hN
      have hsplit : N' = fromBlocks N'.toBlocks₁₁ 0 0 N'.toBlocks₂₂ := by
        nth_rw 1 [← fromBlocks_toBlocks N']
        rw [hblock.1, hblock.2]
      have hsmall : IsUnit N'.toBlocks₁₁ := by
        rw [hsplit] at hN'
        exact (isUnit_fromBlocks_zero₂₁.mp hN').1
      obtain ⟨L₀, L₀', D₀, h₀⟩ := ih N'.toBlocks₁₁ hsmall
      let c := N' (Sum.inr ()) (Sum.inr ())
      refine ⟨L₀.map (sumInl Unit) ++ L₁, L₁' ++ L₀'.map (sumInl Unit),
        Sum.elim D₀ (fun _ ↦ c), ?_⟩
      suffices (L₀.map (toMatrix ∘ sumInl Unit)).prod * N' *
          (L₀'.map (toMatrix ∘ sumInl Unit)).prod = diagonal (Sum.elim D₀ (fun _ ↦ c)) by
        simpa only [N', List.map_append, List.prod_append, List.map_map,
          Matrix.mul_assoc] using this
      have hsplit' : N' = fromBlocks N'.toBlocks₁₁ 0 0 (diagonal (fun _ : Unit ↦ c)) := by
        rw [hsplit]
        congr 1
      rw [hsplit']
      simp [h₀]
  let e := Fintype.equivFin ι
  obtain ⟨L, L', D, hd⟩ := aux _ (Matrix.reindexAlgEquiv O O e M)
    (hM.map (Matrix.reindexAlgEquiv O O e))
  refine ⟨L.map (Matrix.TransvectionStruct.reindexEquiv e.symm),
    L'.map (Matrix.TransvectionStruct.reindexEquiv e.symm), D ∘ e, ?_⟩
  have he : M = Matrix.reindexAlgEquiv O O e.symm (Matrix.reindexAlgEquiv O O e M) := by simp
  rw [he]
  simp_rw [List.map_map, Matrix.TransvectionStruct.toMatrix_reindexEquiv_prod, ← map_mul, hd]
  simp

/-- Local symmetric pivot and the three Schur factors suffice over any commutative local ring. -/
theorem local_symplectic_mem_of_shears_levi {O : Type*} [CommRing O] [IsLocalRing O]
    {n : ℕ} (H : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O))
    (hupper : ∀ S : Matrix (Fin n) (Fin n) O,
      S.IsSymm → Matrix.fromBlocks 1 S 0 1 ∈ H)
    (hlower : ∀ S : Matrix (Fin n) (Fin n) O,
      S.IsSymm → Matrix.fromBlocks 1 0 S 1 ∈ H)
    (hdiag : ∀ A : Matrix (Fin n) (Fin n) O, IsUnit A →
      Matrix.fromBlocks A 0 0 (A⁻¹).transpose ∈ H)
    (g : K O n) : g.val ∈ H := by
  classical
  open Matrix in
  have hschur (A B C D : Matrix (Fin n) (Fin n) O)
      (hg : fromBlocks A B C D ∈ K O n) (hu : IsUnit A) : fromBlocks A B C D ∈ H := by
    have : Invertible A := hu.invertible
    have hc := SymplecticGroup.fromBlocks_mem_iff.mp hg
    have hr : A * Bᵀ = B * Aᵀ := by
      have ht : fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ ∈ K O n := by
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
      (hdiag A hu)) (hupper _ hB)
  open Matrix in
  obtain ⟨X, hX, hu⟩ := symplectic_local_symmetric_pivot g
  have hx : fromBlocks 1 X 0 1 ∈ K O n := by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [hX.eq]
  have hm : fromBlocks 1 X 0 1 * g.val =
      fromBlocks (g.val.toBlocks₁₁ + X * g.val.toBlocks₂₁)
        (g.val.toBlocks₁₂ + X * g.val.toBlocks₂₂) g.val.toBlocks₂₁ g.val.toBlocks₂₂ := by
    nth_rw 1 [← g.val.fromBlocks_toBlocks]
    simp [fromBlocks_multiply]
  have hh : fromBlocks 1 X 0 1 * g.val ∈ H := by
    rw [hm]
    apply hschur _ _ _ _ _ hu
    rw [← hm]
    exact (K O n).mul_mem hx g.property
  have hc := H.mul_mem (hupper (-X) hX.neg) hh
  simpa [← Matrix.mul_assoc, fromBlocks_multiply, fromBlocks_one] using hc

/-- Symmetric integral upper and lower shears generate the symplectic group over a local domain. -/
theorem local_symplectic_mem_of_upper_lower {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] {n : ℕ}
    (H : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O))
    (hupper : ∀ S : Matrix (Fin n) (Fin n) O,
      S.IsSymm → Matrix.fromBlocks 1 S 0 1 ∈ H)
    (hlower : ∀ S : Matrix (Fin n) (Fin n) O,
      S.IsSymm → Matrix.fromBlocks 1 0 S 1 ∈ H)
    (g : K O n) : g.val ∈ H := by
  classical
  open Matrix Matrix.TransvectionStruct in
  let d (A : Matrix (Fin n) (Fin n) O) := Matrix.fromBlocks A 0 0 (A⁻¹)ᵀ
  open Matrix Matrix.TransvectionStruct in
  have hdmul (A B : Matrix (Fin n) (Fin n) O) : d (A * B) = d A * d B := by
    simp [d, fromBlocks_multiply, Matrix.mul_inv_rev, transpose_mul]
  open Matrix Matrix.TransvectionStruct in
  have hsym (S : Matrix (Fin n) (Fin n) O) (hS : S.IsSymm) (hu : IsUnit S) : d S ∈ H := by
    have : Invertible S := hu.invertible
    have hi : S⁻¹.IsSymm := by
      change (S⁻¹)ᵀ = S⁻¹
      rw [transpose_nonsing_inv, hS.eq]
    have hw := H.mul_mem (H.mul_mem (hupper S hS) (hlower (-S⁻¹) hi.neg)) (hupper S hS)
    have hw' := H.mul_mem (H.mul_mem (hupper (-1) isSymm_one.neg)
      (hlower 1 isSymm_one)) (hupper (-1) isSymm_one.neg)
    have hm := H.mul_mem hw hw'
    simpa [d, fromBlocks_multiply, Matrix.mul_assoc, transpose_nonsing_inv, hS.eq] using hm
  open Matrix Matrix.TransvectionStruct in
  have htrans (t : TransvectionStruct (Fin n) O) : d t.toMatrix ∈ H := by
    let P := (Equiv.swap t.i t.j).permMatrix O
    have hp : P.IsSymm := by simp [P, Matrix.IsSymm, Matrix.transpose_permMatrix]
    have hpp : P * P = 1 := by simp [P, ← Matrix.permMatrix_mul]
    have hup : IsUnit P := isUnit_iff_exists_inv.mpr ⟨P, hpp⟩
    have hut : IsUnit t.toMatrix := t.toMatrix.isUnit_iff_isUnit_det.mpr (by simp)
    have htp : (t.toMatrix * P).IsSymm := by
      change (t.toMatrix * (Equiv.swap t.i t.j).toPEquiv.toMatrix).IsSymm
      rw [PEquiv.mul_toMatrix_toPEquiv]
      change (t.toMatrix.submatrix id (Equiv.swap t.i t.j).symm)ᵀ = _
      clear hpp hp hup hut hdmul hsym hupper hlower H g d
      ext a b
      by_cases ha : a = t.i <;> by_cases haj : a = t.j <;>
        by_cases hb : b = t.i <;> by_cases hbj : b = t.j <;>
        simp_all [TransvectionStruct.toMatrix, transvection, Matrix.single, Matrix.one_apply,
          submatrix_apply, transpose_apply, Equiv.swap_apply_def, eq_comm]
    have he : t.toMatrix * P * P = t.toMatrix := by rw [mul_assoc, hpp, mul_one]
    have hm := H.mul_mem (hsym (t.toMatrix * P) htp (hut.mul hup)) (hsym P hp hup)
    rwa [← hdmul, he] at hm
  open Matrix Matrix.TransvectionStruct in
  have hlist (L : List (TransvectionStruct (Fin n) O)) : d (L.map toMatrix).prod ∈ H := by
    induction L with
    | nil => simp [d]
    | cons t L ih =>
      simpa only [List.map_cons, List.prod_cons, hdmul] using H.mul_mem (htrans t) ih
  open Matrix Matrix.TransvectionStruct in
  have hdiag (A : Matrix (Fin n) (Fin n) O) (hu : IsUnit A) : d A ∈ H := by
    obtain ⟨L, L', D, he⟩ := local_matrix_diagonal_reduction A hu
    have hD : IsUnit (diagonal D) := by
      rw [← he]
      apply (isUnit_iff_isUnit_det _).mpr
      simpa [det_mul] using (isUnit_iff_isUnit_det A).mp hu
    let Li := L.reverse.map TransvectionStruct.inv
    let Ri := L'.reverse.map TransvectionStruct.inv
    have hinv : (Li.map toMatrix).prod * diagonal D * (Ri.map toMatrix).prod = A := by
      dsimp only [Li, Ri]
      simp only [List.map_map]
      rw [← he]
      calc
        _ = ((L.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod * (L.map toMatrix).prod) *
          A * ((L'.map toMatrix).prod * (L'.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod) := by
            noncomm_ring
        _ = A := by rw [reverse_inv_prod_mul_prod, prod_mul_reverse_inv_prod, one_mul, mul_one]
    have hm := H.mul_mem (H.mul_mem (hlist Li) (hsym (diagonal D) (by simp [Matrix.IsSymm]) hD))
      (hlist Ri)
    rwa [← hdmul, ← hdmul, hinv] at hm
  exact local_symplectic_mem_of_shears_levi H hupper hlower hdiag g

/-- Symmetric matrices are sums of diagonal and paired off-diagonal root matrices. -/
theorem symmetric_matrix_root_decomposition {O : Type*} [CommRing O] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) O) (hS : S.IsSymm) :
    S = (∑ i, Matrix.single i i (S i i)) +
      ∑ i, ∑ j, if i < j then Matrix.single i j (S i j) + Matrix.single j i (S i j) else 0 := by
  classical
  ext a b
  have he (i j : Fin n) :
      (if i < j then Matrix.single i j (S i j) + Matrix.single j i (S i j) else 0) a b =
        (if i = a then if j = b then (if a < b then S a b else 0) else 0 else 0) +
        (if i = b then if j = a then (if b < a then S b a else 0) else 0 else 0) := by
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;>
      simp_all [Matrix.ite_apply, Matrix.add_apply]
  simp only [Matrix.add_apply, Matrix.sum_apply, he, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.single_apply, ite_and]
  by_cases hab : a = b
  · subst b; simp
  · rcases lt_or_gt_of_ne hab with h | h
    · simp [hab, h, not_lt.mpr h.le]
    · simp [hab, h, not_lt.mpr h.le, hS.apply a b]

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)

/-- Equality of integral squares modulo four is precisely equality modulo two. -/
theorem square_congr_four_iff_congr_two (x y : Integers F) :
    Ideal.Quotient.mk (rationalIdeal (Integers F) 4) (x ^ 2) =
        Ideal.Quotient.mk (rationalIdeal (Integers F) 4) (y ^ 2) ↔
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2) x =
        Ideal.Quotient.mk (rationalIdeal (Integers F) 2) y := by
  classical
  rw [Ideal.Quotient.eq, Ideal.Quotient.eq]
  change x ^ 2 - y ^ 2 ∈ Ideal.span {(4 : Integers F)} ↔
    x - y ∈ Ideal.span {(2 : Integers F)}
  simp only [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw⟩
    let z : F := ((x : F) - (y : F)) / 2
    have hz : z ^ 2 + (y : F) * z - (w : F) = 0 := by
      have he := congrArg (fun u : Integers F ↦ (u : F)) hw
      change (x : F) ^ 2 - (y : F) ^ 2 = 4 * (w : F) at he
      dsimp [z]
      linear_combination he / 4
    have hi : IsIntegral (Integers F) z := by
      let P : Polynomial (Integers F) :=
        Polynomial.X ^ 2 + (Polynomial.C y * Polynomial.X - Polynomial.C w)
      refine ⟨P, ?_, ?_⟩
      · apply Polynomial.monic_X_pow_add
        exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt
          ((Polynomial.degree_C_mul_X_le y).trans_lt (by norm_num))
          (Polynomial.degree_C_le.trans_lt (by norm_num)))
      · simpa [P, Polynomial.aeval_def, ← add_sub_assoc] using hz
    obtain ⟨v, hv⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Integers F) (K := F)).mp hi
    refine ⟨v, ?_⟩
    apply Subtype.val_injective
    change (x : F) - (y : F) = 2 * (v : F)
    change (v : F) = z at hv
    rw [hv]
    dsimp [z]
    ring
  · rintro ⟨v, hv⟩
    refine ⟨v * (y + v), ?_⟩
    have hx : x = y + 2 * v := by linear_combination hv
    rw [hx]
    ring

variable (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

include hψ in
/-- Long-root phases distinguish any two different finite lattice labels. -/
theorem integral_longRoot_phases_separate (a b : Fin n → R (Integers F)) (hab : a ≠ b) :
    ∃ i : Fin n, ∃ t : Integers F,
      (ψ ((t : F) * (residueVectorRepresentative F n a i : F) ^ 2) : ℂ) ≠
        (ψ ((t : F) * (residueVectorRepresentative F n b i : F) ^ 2) : ℂ) := by
  classical
  by_contra h
  push Not at h
  apply hab
  have he (i : Fin n) :
      Ideal.Quotient.mk (rationalIdeal (Integers F) 2)
          (residueVectorRepresentative F n a i) =
        Ideal.Quotient.mk (rationalIdeal (Integers F) 2)
          (residueVectorRepresentative F n b i) := by
    let x := residueVectorRepresentative F n a i
    let y := residueVectorRepresentative F n b i
    apply (square_congr_four_iff_congr_two F x y).mp
    have hc : ∀ t : Integers F, ψ (((x : F) ^ 2 - (y : F) ^ 2) * (t : F)) = 1 := by
      intro t
      have ht : ψ ((t : F) * (x : F) ^ 2) = ψ ((t : F) * (y : F) ^ 2) :=
        Units.val_injective (h i t)
      rw [mul_comm, mul_sub, AddChar.map_sub_eq_div, ht, div_self']
    obtain ⟨v, hv⟩ := (conductor_mem_iff (Integers F).toSubring ψ hψ _).mp hc
    rw [Ideal.Quotient.eq]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨v, ?_⟩
    apply Subtype.val_injective
    exact hv
  have ha := reduceVector_representative F n a
  have hb := reduceVector_representative F n b
  exact ha.symm.trans ((funext he).trans hb)

/-- A subspace stable under the integral long roots contains each nonzero delta component. -/
theorem latticeSubmodule_delta_mem (W : Submodule ℂ (LocalLatticeSpace F n))
    (hW : ∀ (i : Fin n) (t : Integers F) (f : LocalLatticeSpace F n),
      f ∈ W → latticeLongRoot F n ψ hψ i t f ∈ W)
    (f : LocalLatticeSpace F n) (hf : f ∈ W) (a : Fin n → R (Integers F))
    (ha : latticeEquivFinite F n f a ≠ 0) : latticeDelta F n a ∈ W := by
  classical
  let e := latticeEquivFinite F n
  let U := W.map e.toLinearMap
  let w (it : Fin n × Integers F) (b : Fin n → R (Integers F)) : ℂ :=
    ψ ((it.2 : F) * (residueVectorRepresentative F n b it.1 : F) ^ 2)
  have hw : ∀ a b, a ≠ b → ∃ it, w it a ≠ w it b := by
    intro a b hab
    obtain ⟨i, t, h⟩ := integral_longRoot_phases_separate F n ψ hψ a b hab
    exact ⟨(i, t), h⟩
  have hU : ∀ it g, g ∈ U → (fun b ↦ w it b * g b) ∈ U := by
    rintro ⟨i, t⟩ g ⟨v, hv, rfl⟩
    refine ⟨latticeLongRoot F n ψ hψ i t v, hW i t v hv, ?_⟩
    funext b
    have he := latticeLongRoot_finite F n ψ hψ i t v (residueVectorRepresentative F n b)
    simpa only [e, w, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap,
      reduceVector_representative] using he
  have hm := submodule_single_mem_of_separating_multipliers w hw U hU
    (e f) (Submodule.mem_map.mpr ⟨f, hf, rfl⟩) a
  have hsingle : Pi.single a (1 : ℂ) ∈ U := by
    have h := U.smul_mem ((e f a)⁻¹) hm
    rw [← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ (show e f a ≠ 0 from ha)] at h
    exact h
  obtain ⟨g, hg, he⟩ := hsingle
  have hg' : g = latticeDelta F n a := by
    apply e.injective
    simpa [e, latticeDelta] using he
  exact hg' ▸ hg

variable [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]

/-- Every matrix coefficient of the actual integral Weyl lift is nonzero in the delta basis. -/
theorem tauL_weyl_delta_ne_zero (a b : Fin n → R (Integers F)) :
    latticeEquivFinite F n
      (tauLOperator F n ψ hψ (integralCanonicalWeyl F n ψ hψ) (latticeDelta F n a)) b ≠ 0 := by
  classical
  rw [tauL_integralCanonicalWeyl, map_smul, normalizedLatticeFourier_finite]
  change localWeilIndex F n ψ hψ (standardQuadraticDatum F n) *
    ((latticeFourierScale F n : ℂ) *
      finiteFourier F ψ hψ n (latticeEquivFinite F n (latticeDelta F n a)) b) ≠ 0
  rw [latticeDelta, LinearEquiv.apply_symm_apply, finiteFourier_apply]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
  · exact fun hz ↦ zero_ne_one (by simpa only [hz, norm_zero] using
      (norm_localWeilIndex F n ψ hψ (standardQuadraticDatum F n)))
  · exact Complex.ofReal_ne_zero.mpr (latticeFourierScale_pos F n).ne'
  · change (∏ i, (characterModTwo F ψ hψ (a i * b i) : ℂ)) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦
      (characterModTwo F ψ hψ (a i * b i)).ne_zero)

/-- Proposition 2.1: the original lattice representation is irreducible. -/
theorem tauL_isIrreducible : Representation.IsIrreducible
    (k := ℂ) (G := metaplecticK F n ψ hψ) (V := LocalLatticeSpace F n) (tauL F n ψ hψ) := by
  classical
  have criterion {G V : Type _} [Group G] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G V) (hv : ∃ v : V, v ≠ 0)
      (h : ∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
      Representation.IsIrreducible ρ := by
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
    · intro he
      obtain ⟨v, hv⟩ := hv
      have hm : v ∈ (⊥ : Subrepresentation ρ) := by rw [he]; trivial
      exact hv ((Submodule.mem_bot (R := ℂ)).mp hm)
    · intro S
      rcases h S.toSubmodule (fun g v hv ↦ S.apply_mem_toSubmodule g hv) with hb | ht
      · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
      · exact Or.inr (Subrepresentation.toSubmodule_injective ht)
  let e := latticeEquivFinite F n
  have hn : latticeDelta F n 0 ≠ 0 := by
    intro h
    have he := congrArg (fun f : LocalLatticeSpace F n ↦ e f 0) h
    simp [e, latticeDelta] at he
  apply criterion (G := metaplecticK F n ψ hψ) (V := LocalLatticeSpace F n)
    (tauL F n ψ hψ) ⟨latticeDelta F n 0, hn⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨f, hf, hf0⟩ := W.ne_bot_iff.mp hbot
  have he0 : e f ≠ 0 := by
    intro h
    apply hf0
    exact e.injective (h.trans (map_zero e).symm)
  obtain ⟨a, ha⟩ : ∃ a, e f a ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (funext h)
  have hs (i : Fin n) (t : Integers F) (v : LocalLatticeSpace F n)
      (hv : v ∈ W) : latticeLongRoot F n ψ hψ i t v ∈ W := by
    rw [← tauL_canonicalLongRoot F n ψ hψ i t v]
    exact hW _ v hv
  have hδ := latticeSubmodule_delta_mem F n ψ hψ W hs f hf a ha
  let v := tauLOperator F n ψ hψ (integralCanonicalWeyl F n ψ hψ) (latticeDelta F n a)
  have hv : v ∈ W := hW _ _ hδ
  have hδall (b : Fin n → R (Integers F)) : latticeDelta F n b ∈ W :=
    latticeSubmodule_delta_mem F n ψ hψ W hs v hv b (tauL_weyl_delta_ne_zero F n ψ hψ a b)
  apply top_unique
  intro g _
  rw [← latticeDelta_expansion F n g]
  exact Submodule.sum_mem _ (fun b _ ↦ W.smul_mem _ (hδall b))

end
section IntegralWeilDefect
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The negative rank-one Weil defect can be realized by two integral units. -/
theorem exists_unit_rankOneWeilDefect_neg_one :
    ∃ a b : (Integers F)ˣ, rankOneWeilDefect F ψ hψ
      (Units.map (Integers F).val.toMonoidHom a)
      (Units.map (Integers F).val.toMonoidHom b) = -1 := by
  letI : MeasurableSpace (Fin 2 → F) := borel _
  letI : BorelSpace (Fin 2 → F) := ⟨rfl⟩
  obtain ⟨c, hc, ⟨a, ha⟩⟩ := exists_integral_binary_parameter F
  obtain ⟨π⟩ := uniformizerNonempty F
  let aF := Units.map (Integers F).val.toMonoidHom a
  let p : Fˣ := Units.mk0 (π.val : F) (Subtype.coe_ne_coe.mpr π.property.ne_zero)
  let u : Fˣ := Units.mk0 2 (by norm_num)
  let s : Fˣ := Units.mk0 4 (by norm_num)
  let g (b : Fˣ) := localWeilIndex F 1 ψ hψ (scalarQuadraticDatum F 1 b)
  have hn (b : Fˣ) : g b ≠ 0 := norm_ne_zero_iff.mp
    (by rw [show ‖g b‖ = 1 from norm_localWeilIndex F 1 ψ hψ _]; exact one_ne_zero)
  have hm (b : Fˣ) : g b * g (-b) = 1 := by
    dsimp [g]
    rw [localWeilIndex_scalar_neg, Complex.mul_conj', norm_localWeilIndex]
    norm_num
  have hbin (b : Fˣ) : localWeilIndex F 2 ψ hψ (binaryNormDatum F aF b) =
      g b * g (-b * aF) := by
    rw [binaryNormDatum, localWeilIndex_congr, localWeilIndex_diagonal]
    simp [Fin.prod_univ_two, g]
  have hs : s = u ^ 2 := by ext; norm_num [s, u]
  have h4 (b : Fˣ) : g (s * b) = g b := by
    rw [hs, mul_comm]
    exact localWeilIndex_scalar_mul_sq F 1 ψ hψ b u
  have hp (b : Fˣ) : g ((s * p⁻¹) * b) = g (p * b) := by
    have he : (s * p⁻¹) * b = (p * b) * (u * p⁻¹) ^ 2 := by
      apply Units.ext
      simp [s, u]
      field_simp
      ring
    rw [he]
    exact localWeilIndex_scalar_mul_sq F 1 ψ hψ (p * b) (u * p⁻¹)
  have h₁ := localWeilIndex_binaryNorm_four F ψ hψ c a ha
  change localWeilIndex F 2 ψ hψ (binaryNormDatum F aF s) = 1 at h₁
  rw [hbin, show -s * aF = s * (-aF) by simp, h4, show g s = g 1 by
    simpa only [mul_one] using h4 1] at h₁
  have h₂ := localWeilIndex_binaryNorm_uniformizer F ψ hψ c hc a ha π
  change localWeilIndex F 2 ψ hψ (binaryNormDatum F aF (s * p⁻¹)) = -1 at h₂
  rw [hbin, show -(s * p⁻¹) * aF = (s * p⁻¹) * (-aF) by simp,
    hp, show g (s * p⁻¹) = g p by simpa only [mul_one] using hp 1] at h₂
  have haG : g aF = g 1 := mul_right_cancel₀ (hn (-aF)) ((hm aF).trans h₁.symm)
  have hpG : g p = -g (aF * p) := by
    apply mul_right_cancel₀ (hn (-(aF * p)))
    calc
      g p * g (-(aF * p)) = -1 := by simpa only [mul_neg, mul_comm p aF] using h₂
      _ = (-g (aF * p)) * g (-(aF * p)) := by rw [neg_mul, hm]
  have hpneg : g (-p) * g (aF * p) = -1 := by
    have h := hm p
    rw [hpG] at h
    linear_combination -h
  have hseed : g 1 * g (-aF) * g (-p) * g (aF * p) = -1 := by
    calc
      _ = (g 1 * g (-aF)) * (g (-p) * g (aF * p)) := by ring
      _ = -1 := by rw [← haG, hm, hpneg, one_mul]
  let r := IsLocalRing.residue (Integers F)
  have hπr : r π.val = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr (by
    rw [π.property.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _))
  have h2r : r 2 = 0 := by
    change IsLocalRing.residue (Integers F) 2 = 0
    rw [map_ofNat]
    exact CharP.cast_eq_zero (Residue F) 2
  obtain ⟨t, ht⟩ : ∃ t : Integers F, 2 = π.val * t := by
    apply Ideal.mem_span_singleton.mp
    rw [← π.property.maximalIdeal_eq]
    exact (IsLocalRing.residue_eq_zero_iff _).mp h2r
  obtain ⟨a₁, ha₁⟩ : IsUnit ((a : Integers F) + π.val) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change r ((a : Integers F) + π.val) ≠ 0
    rw [map_add, hπr, add_zero]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr a.isUnit
  obtain ⟨b₁, hb₁⟩ : IsUnit ((a : Integers F) * (1 - 2 * t * c)) := by
    apply a.isUnit.mul
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change r (1 - 2 * t * c) ≠ 0
    simp only [map_sub, map_one, map_mul, h2r, zero_mul, sub_zero]
    exact one_ne_zero
  let sF := Units.map (Integers F).val.toMonoidHom a₁
  let bF := Units.map (Integers F).val.toMonoidHom b₁
  have hsa : (sF : F) = (aF : F) + (p : F) := by
    exact congrArg (fun z : Integers F ↦ (z : F)) ha₁
  have hrelO : -(π.val ^ 2 * (b₁ : Integers F)) =
      (a : Integers F) * π.val * (1 - (a₁ : Integers F)) := by
    rw [hb₁, ha₁]
    calc
      _ = (a : Integers F) * π.val * (-π.val + 2 * c * (π.val * t)) := by ring
      _ = (a : Integers F) * π.val * (-π.val + 4 * c) := by rw [← ht]; ring
      _ = _ := by rw [ha]; ring
  have hfirst : g (-aF) * g (-p) = g (-sF) * g (-(aF * p * sF)) := by
    have h := localWeilIndex_binary_add F ψ hψ (-aF) (-p) (-sF) (by
      simp only [Units.val_neg]
      rw [hsa]
      ring)
    have he : (-aF) * (-p) * (-sF) = -(aF * p * sF) := by simp
    simpa only [he] using h
  have hsecond : g (-(aF * p * sF)) * g (aF * p) = g (-bF) * g (sF * bF) := by
    have hsum : ((-(p ^ 2 * bF) : Fˣ) : F) =
        ((-(aF * p * sF) : Fˣ) : F) + ((aF * p : Fˣ) : F) := by
      have he := congrArg (fun z : Integers F ↦ (z : F)) hrelO
      change -((p : F) ^ 2 * (bF : F)) = (aF : F) * (p : F) * (1 - (sF : F)) at he
      simp only [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val]
      linear_combination he
    have h := localWeilIndex_binary_add F ψ hψ (-(aF * p * sF)) (aF * p)
      (-(p ^ 2 * bF)) hsum
    have hcoef : -(aF * p * sF) * (aF * p) * -(p ^ 2 * bF) =
        (sF * bF) * (aF * p ^ 2) ^ 2 := by
      apply Units.ext; simp; ring
    have hcoef' : -(p ^ 2 * bF) = (-bF) * p ^ 2 := by
      apply Units.ext; simp; ring
    rw [hcoef, hcoef', localWeilIndex_scalar_mul_sq, localWeilIndex_scalar_mul_sq] at h
    exact h
  have hunit : g 1 * g (-sF) * g (-bF) * g (sF * bF) = -1 := by
    calc
      _ = g 1 * g (-sF) * (g (-(aF * p * sF)) * g (aF * p)) := by rw [hsecond]; ring
      _ = g 1 * (g (-aF) * g (-p)) * g (aF * p) := by rw [hfirst]; ring
      _ = -1 := by rw [← mul_assoc]; exact hseed
  have hneg (z : Fˣ) : g (-z) = (g z)⁻¹ := by
    apply mul_left_cancel₀ (hn z)
    rw [hm, mul_inv_cancel₀ (hn z)]
  rw [hneg, hneg] at hunit
  refine ⟨a₁, b₁, ?_⟩
  change rankOneWeilDefect F ψ hψ sF bF = -1
  simp only [rankOneWeilDefect, normalizedRankOneWeilIndex, ← scalarQuadraticDatum_one F 1]
  change (g sF / g 1) * (g bF / g 1) / (g (sF * bF) / g 1) = -1
  field_simp [hn] at hunit ⊢
  linear_combination hunit

end IntegralWeilDefect

noncomputable section IntegralGeneration
variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ)
  [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
  (ψ : AddChar F ℂˣ) (hψ : HasConductorFour (Integers F).toSubring ψ)

/-- The four quadratic root families in the original intertwining group. -/
def integralIntertwinerRootSet : Set (LocalIntertwiner F n ψ hψ) :=
  {g | (∃ (i : Fin n) (t : Integers F),
      g = localIntertwinerUpper F n ψ hψ ((t : F) • QuadraticMap.proj i i)) ∨
    (∃ (i j : Fin n), i ≠ j ∧ ∃ t : Integers F,
      g = localIntertwinerUpper F n ψ hψ ((t : F) • ((2 : F) • QuadraticMap.proj i j))) ∨
    (∃ (i : Fin n) (t : Integers F),
      g = localIntertwinerLower F n ψ hψ ((t : F) • QuadraticMap.proj i i)) ∨
    (∃ (i j : Fin n), i ≠ j ∧ ∃ t : Integers F,
      g = localIntertwinerLower F n ψ hψ ((t : F) • ((2 : F) • QuadraticMap.proj i j)))}

/-- Algebraic subgroup generated by integral quadratic roots; no topological closure is used. -/
def integralIntertwinerRootGroup : Subgroup (LocalIntertwiner F n ψ hψ) :=
  Subgroup.closure (integralIntertwinerRootSet F n ψ hψ)

/-- All integral canonical root lifts, as elements of the original `K̃`. -/
def integralCanonicalRootSet : Set (metaplecticK F n ψ hψ) :=
  {g | (∃ (i : Fin n) (t : Integers F), g = integralCanonicalLongRoot F n ψ hψ i t) ∨
    (∃ (i j : Fin n) (hij : i ≠ j) (t : Integers F),
      g = integralCanonicalShortRoot F n ψ hψ i j hij t) ∨
    (∃ (i j : Fin n) (hij : i ≠ j) (t : Integers F),
      g = integralCanonicalDifferenceRoot F n ψ hψ i j hij t) ∨
    (∃ (i : Fin n) (t : Integers F), g = integralCanonicalNegativeLongRoot F n ψ hψ i t) ∨
    (∃ (i j : Fin n) (hij : i ≠ j) (t : Integers F),
      g = integralCanonicalNegativeShortRoot F n ψ hψ i j hij t)}

/-- The algebraic subgroup generated by the canonical integral roots inside the original `K̃`. -/
def integralCanonicalRootGroup : Subgroup (metaplecticK F n ψ hψ) :=
  Subgroup.closure (integralCanonicalRootSet F n ψ hψ)

/-- The original nested subgroup inclusions, packaged as one homomorphism. -/
def integralIntertwinerInclusion : metaplecticK F n ψ hψ →* LocalIntertwiner F n ψ hψ :=
  (localIntertwinerDerived F n ψ hψ).subtype.comp (metaplecticK F n ψ hψ).subtype

/-- Every symmetric integral phase, upper and lower, is an integral quadratic-root word. -/
theorem integralIntertwinerRootGroup_symmetric (S : Matrix (Fin n) (Fin n) (Integers F))
    (hS : S.IsSymm) :
    localIntertwinerUpper F n ψ hψ
        (S.map (Integers F).val.toRingHom).toBilin'.toQuadraticMap ∈
      integralIntertwinerRootGroup F n ψ hψ ∧
    localIntertwinerLower F n ψ hψ
        (S.map (Integers F).val.toRingHom).toBilin'.toQuadraticMap ∈
      integralIntertwinerRootGroup F n ψ hψ := by
  classical
  let H := integralIntertwinerRootGroup F n ψ hψ
  let T := S.map (Integers F).val.toRingHom
  let P (A : Matrix (Fin n) (Fin n) F) : Prop :=
    localIntertwinerUpper F n ψ hψ A.toBilin'.toQuadraticMap ∈ H ∧
      localIntertwinerLower F n ψ hψ A.toBilin'.toQuadraticMap ∈ H
  have hz : P 0 := by
    simp [P, localIntertwinerLower, localIntertwinerUpper_zero]
  have hadd (A B : Matrix (Fin n) (Fin n) F) (ha : P A) (hb : P B) : P (A + B) := by
    simpa only [P, map_add, LinearMap.BilinMap.toQuadraticMap_add,
      localIntertwinerUpper_add, localIntertwinerLower_add] using
      And.intro (H.mul_mem ha.1 hb.1) (H.mul_mem ha.2 hb.2)
  have hsum {α : Type _} (s : Finset α) (A : α → Matrix (Fin n) (Fin n) F)
      (ha : ∀ i ∈ s, P (A i)) : P (∑ i ∈ s, A i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd _ _ (ha i (Finset.mem_insert_self i s))
        (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)))
  have hdiag (i : Fin n) : P (Matrix.single i i (T i i)) := by
    have hq : (Matrix.single i i (T i i)).toBilin'.toQuadraticMap =
        ((S i i : Integers F) : F) • QuadraticMap.proj i i := by
      ext x
      simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply, Matrix.single,
        QuadraticMap.proj_apply, T, smul_eq_mul, eq_comm, ite_and]
      ring
    dsimp only [P]
    rw [hq]
    exact ⟨Subgroup.subset_closure (Or.inl ⟨i, S i i, rfl⟩),
      Subgroup.subset_closure (Or.inr (Or.inr (Or.inl ⟨i, S i i, rfl⟩)))⟩
  have hshort (i j : Fin n) (hij : i < j) :
      P (Matrix.single i j (T i j) + Matrix.single j i (T i j)) := by
    have hq : (Matrix.single i j (T i j) + Matrix.single j i (T i j)).toBilin'.toQuadraticMap =
        ((S i j : Integers F) : F) • ((2 : F) • QuadraticMap.proj i j) := by
      ext x
      simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply, Matrix.single,
        QuadraticMap.proj_apply, T, smul_eq_mul, Finset.sum_add_distrib,
        mul_add, add_mul, ite_and]
      ring
    dsimp only [P]
    rw [hq]
    exact ⟨Subgroup.subset_closure (Or.inr (Or.inl ⟨i, j, hij.ne, S i j, rfl⟩)),
      Subgroup.subset_closure (Or.inr (Or.inr (Or.inr ⟨i, j, hij.ne, S i j, rfl⟩)))⟩
  change P T
  rw [symmetric_matrix_root_decomposition T (hS.map _)]
  apply hadd
  · exact hsum _ _ (fun i _ ↦ hdiag i)
  · apply hsum
    intro i _
    apply hsum
    intro j _
    split_ifs with hij
    · exact hshort i j hij
    · exact hz

/-- Integral root words project onto the whole integral symplectic group. -/
theorem integralIntertwinerRootGroup_projection_surjective (g : K (Integers F) n) :
    ∃ a ∈ integralIntertwinerRootGroup F n ψ hψ,
      localIntertwinerProjection F n ψ hψ a = symplecticMap n (Integers F).val.toRingHom g := by
  classical
  let H := integralIntertwinerRootGroup F n ψ hψ
  let f : Integers F →+* F := (Integers F).val.toRingHom
  let p := (K F n).subtype.comp (localIntertwinerProjection F n ψ hψ)
  let M := (H.toSubmonoid.map p).comap f.mapMatrix.toMonoidHom
  have hu (S : Matrix (Fin n) (Fin n) (Integers F)) (hS : S.IsSymm) :
      Matrix.fromBlocks 1 S 0 1 ∈ M := by
    refine ⟨localIntertwinerUpper F n ψ hψ (S.map f).toBilin'.toQuadraticMap,
      (integralIntertwinerRootGroup_symmetric F n ψ hψ S hS).1, ?_⟩
    change (symplecticQuadraticShear F n (S.map f).toBilin'.toQuadraticMap).val = _
    rw [symplecticQuadraticShear_matrix F n (S.map f) (hS.map f)]
    ext i j
    cases i <;> cases j <;> simp [RingHom.mapMatrix_apply, Matrix.fromBlocks, Matrix.one_apply]
  have hl (S : Matrix (Fin n) (Fin n) (Integers F)) (hS : S.IsSymm) :
      Matrix.fromBlocks 1 0 S 1 ∈ M := by
    refine ⟨localIntertwinerLower F n ψ hψ (-(S.map f).toBilin'.toQuadraticMap), ?_, ?_⟩
    · have h := (integralIntertwinerRootGroup_symmetric F n ψ hψ (-S) hS.neg).2
      change localIntertwinerLower F n ψ hψ ((-S).map f).toBilin'.toQuadraticMap ∈ H at h
      rw [Matrix.map_neg f (map_neg f)] at h
      change localIntertwinerLower F n ψ hψ (-(S.map f).toBilin'.toQuadraticMap) ∈ H
      simpa only [map_neg, LinearMap.BilinMap.toQuadraticMap_neg] using h
    · change (localIntertwinerProjection F n ψ hψ
        (localIntertwinerLower F n ψ hψ (-(S.map f).toBilin'.toQuadraticMap))).val = _
      rw [localIntertwinerLower_projection_matrix F n ψ hψ (S.map f) (hS.map f)]
      ext i j
      cases i <;> cases j <;> simp [RingHom.mapMatrix_apply, Matrix.fromBlocks, Matrix.one_apply]
  obtain ⟨a, ha, he⟩ := local_symplectic_mem_of_upper_lower M hu hl g
  exact ⟨a, ha, Subtype.ext he⟩

/-- The previously normalized Weyl element is a word in the integral roots. -/
theorem integralIntertwinerRootGroup_weyl :
    (derivedIntertwinerWeyl F n ψ hψ).val ∈ integralIntertwinerRootGroup F n ψ hψ := by
  classical
  have h := integralIntertwinerRootGroup_symmetric F n ψ hψ
    (1 : Matrix (Fin n) (Fin n) (Integers F)) Matrix.isSymm_one
  have he : ((1 : Matrix (Fin n) (Fin n) (Integers F)).map
      (Integers F).val.toRingHom).toBilin'.toQuadraticMap = standardLocalQuadraticForm F n := by
    ext x
    simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply,
      Matrix.one_apply, standardLocalQuadraticForm]
  rw [he] at h
  exact (integralIntertwinerRootGroup F n ψ hψ).mul_mem
    ((integralIntertwinerRootGroup F n ψ hψ).mul_mem h.1 h.2) h.1

/-- Unit diagonal Gaussian words retain their exact normalized Weil scalar. -/
theorem integralIntertwinerRootGroup_diagonal (a : Fin n → (Integers F)ˣ) :
    let D := diagonalQuadraticDatum F n (fun i ↦ Units.map (Integers F).val.toMonoidHom (a i))
    localIntertwinerScalar F n ψ hψ
        (localWeilScalar F n ψ hψ D / localWeilScalar F n ψ hψ (standardQuadraticDatum F n)) *
      localIntertwinerLinearChange F n ψ hψ D.polarEquiv.symm ∈
        integralIntertwinerRootGroup F n ψ hψ := by
  classical
  dsimp only
  let H := integralIntertwinerRootGroup F n ψ hψ
  let f := localIntertwinerFourier F n ψ hψ
  let c := localIntertwinerScalar F n ψ hψ
    (localWeilScalar F n ψ hψ (standardQuadraticDatum F n))
  let D := diagonalQuadraticDatum F n (fun i ↦ Units.map (Integers F).val.toMonoidHom (a i))
  let d := localIntertwinerScalar F n ψ hψ (localWeilScalar F n ψ hψ D)
  let u := localIntertwinerUpper F n ψ hψ D.form
  let v := localIntertwinerUpper F n ψ hψ (-D.dualForm)
  let l := localIntertwinerLinearChange F n ψ hψ D.polarEquiv.symm
  have hc (x) : Commute c x := localIntertwinerScalar_central F n ψ hψ _ x
  have hd (x) : Commute d x := localIntertwinerScalar_central F n ψ hψ _ x
  have hw : c * f ∈ H := by
    rw [← canonicalWeyl_eq_scalar_fourier]
    exact integralIntertwinerRootGroup_weyl F n ψ hψ
  have hdiag (b : Fin n → Integers F) :
      localIntertwinerUpper F n ψ hψ (QuadraticMap.weightedSumSquares F (fun i ↦ (b i : F))) ∈ H := by
    have h := (integralIntertwinerRootGroup_symmetric F n ψ hψ
      (Matrix.diagonal b) (Matrix.isSymm_diagonal b)).1
    have he : ((Matrix.diagonal b).map (Integers F).val.toRingHom).toBilin'.toQuadraticMap =
        QuadraticMap.weightedSumSquares F (fun i ↦ (b i : F)) := by
      ext x
      simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply,
        Matrix.diagonal_apply, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rwa [he] at h
  have hu : u ∈ H := hdiag (fun i ↦ (a i : Integers F))
  have hv : v ∈ H := by
    have he : -D.dualForm = QuadraticMap.weightedSumSquares F
        (fun i ↦ ((-((a i)⁻¹ : (Integers F)ˣ) : Integers F) : F)) := by
      ext x
      simp [LocalQuadraticDatum.dualForm, D, diagonalQuadraticDatum,
        QuadraticMap.weightedSumSquares_apply, LinearEquiv.smulOfUnit,
        Units.smul_def, smul_eq_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi := Units.val_inv_eq_inv_val (Units.map (Integers F).val.toMonoidHom (a i))
      change (↑((a i)⁻¹) : F) = (a i : F)⁻¹ at hi
      rw [← hi]
      have he : (a i : F) * (↑((a i)⁻¹) : F) = 1 := by
        exact congrArg (fun z : Integers F ↦ (z : F)) (Units.mul_inv (a i))
      linear_combination -he * (↑((a i)⁻¹) : F) * (x i * x i)
    dsimp only [v]
    rw [he]
    exact hdiag _
  have word {G : Type _} [Group G] (c d f u v l : G)
      (hc : ∀ x, Commute c x) (hd : ∀ x, Commute d x)
      (he : f * u * f = d * v * l * f⁻¹ * v) :
      v⁻¹ * (c * f) * u * (c * f) * v⁻¹ * (c * f) = c ^ 3 * d * l := by
    have pull (x y : G) : x * (c * y) = c * (x * y) := by
      rw [← mul_assoc, (hc x).symm.eq, mul_assoc]
    calc
      _ = c * (c * (c * (v⁻¹ * f * u * f * v⁻¹ * f))) := by
        simp only [pull]
        group
      _ = c ^ 3 * (v⁻¹ * (f * u * f) * v⁻¹ * f) := by
        simp only [pow_succ, pow_zero]
        group
      _ = c ^ 3 * d * l := by
        rw [he]
        have hdc := (hd v⁻¹).symm.eq
        simp only [← mul_assoc, hdc]
        group
  have hm : c ^ 3 * d * l ∈ H := by
    rw [← word c d f u v l hc hd (localIntertwinerFourier_quadratic_bruhat F n ψ hψ D)]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem
      (H.inv_mem hv) hw) hu) hw) (H.inv_mem hv)) hw
  have hf : f ^ 4 = 1 := by
    apply localIntertwinerOperator_injective F ψ hψ n
    rw [map_pow, map_one]
    exact localFourierL2Unitary_pow_four F n ψ hψ
  have hc4 : c ^ 4 ∈ H := by
    have ht := H.pow_mem hw 4
    rwa [(hc f).mul_pow, hf, mul_one] at ht
  have he : (c ^ 4)⁻¹ * (c ^ 3 * d * l) = (d / c) * l := by
    rw [div_eq_mul_inv, (hc d).inv_left.symm.eq]
    simp only [pow_succ, pow_zero]
    group
  have ht := H.mul_mem (H.inv_mem hc4) hm
  rw [he] at ht
  simpa only [d, c, ← map_div] using ht

/-- Positive rank, as stipulated in §1.3: integral root words contain the negative central scalar. -/
theorem integralIntertwinerRootGroup_neg_one (hn : 0 < n) :
    localIntertwinerScalar F n ψ hψ (-1) ∈ integralIntertwinerRootGroup F n ψ hψ := by
  classical
  letI : MeasurableSpace (Fin 1 → F) := borel _
  letI : BorelSpace (Fin 1 → F) := ⟨rfl⟩
  obtain ⟨a, b, hab⟩ := exists_unit_rankOneWeilDefect_neg_one F ψ hψ
  let H := integralIntertwinerRootGroup F n ψ hψ
  let m : (Integers F)ˣ →* Fˣ := Units.map (Integers F).val.toMonoidHom
  let i : Fin n := ⟨0, hn⟩
  let w (t : (Integers F)ˣ) : Fin n → (Integers F)ˣ := Function.update 1 i t
  let wF (t : (Integers F)ˣ) : Fin n → Fˣ := fun j ↦ m (w t j)
  have hw (t : (Integers F)ˣ) : wF t = Function.update (1 : Fin n → Fˣ) i (m t) := by
    ext j
    by_cases hj : j = i <;> simp [wF, w, hj]
  have hwab : wF (a * b) = wF a * wF b := by
    ext j
    by_cases hj : j = i <;> simp [wF, w, hj]
  let γ (t : (Integers F)ˣ) := localWeilScalar F n ψ hψ (diagonalQuadraticDatum F n (wF t))
  let z := localWeilScalar F n ψ hψ (standardQuadraticDatum F n)
  let l (t : (Integers F)ˣ) := localIntertwinerLinearChange F n ψ hψ
    (diagonalQuadraticDatum F n (wF t)).polarEquiv.symm
  let T (t : (Integers F)ˣ) := localIntertwinerScalar F n ψ hψ (γ t / z) * l t
  have hT (t) : T t ∈ H := integralIntertwinerRootGroup_diagonal F n ψ hψ (w t)
  have hl : l (a * b) = l a * l b := by
    dsimp only [l]
    rw [hwab, ← localIntertwinerLinearChange_trans]
    congr 1
    ext x j
    simp [diagonalQuadraticDatum, LinearEquiv.smulOfUnit, Units.smul_def, mul_comm, mul_assoc]
  let c : unitary ℂ := (γ a * γ b) / (γ (a * b) * z)
  have hprod (c d : unitary ℂ) (x y : LocalIntertwiner F n ψ hψ) :
      (localIntertwinerScalar F n ψ hψ c * x) * (localIntertwinerScalar F n ψ hψ d * y) =
        localIntertwinerScalar F n ψ hψ (c * d) * (x * y) := by
    rw [map_mul]
    have hd := (localIntertwinerScalar_central F n ψ hψ d x).symm.eq
    calc
      _ = localIntertwinerScalar F n ψ hψ c * (x * localIntertwinerScalar F n ψ hψ d) * y := by group
      _ = _ := by rw [hd]; group
  have he : localIntertwinerScalar F n ψ hψ c * T (a * b) = T a * T b := by
    dsimp only [T]
    rw [hprod, ← mul_assoc, ← map_mul, hl]
    have scalar_identity (A B AB Z : unitary ℂ) :
        ((A * B) / (AB * Z)) * (AB / Z) = (A / Z) * (B / Z) := by
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    exact congrArg (fun r : unitary ℂ ↦ localIntertwinerScalar F n ψ hψ r * (l a * l b))
      (scalar_identity (γ a) (γ b) (γ (a * b)) z)
  have hmem : localIntertwinerScalar F n ψ hψ c ∈ H := by
    rw [eq_mul_inv_iff_mul_eq.mpr he]
    exact H.mul_mem (H.mul_mem (hT a) (hT b)) (H.inv_mem (hT (a * b)))
  have hz : (z : ℂ) ≠ 0 := norm_ne_zero_iff.mp
    (by change ‖localWeilIndex F n ψ hψ (standardQuadraticDatum F n)‖ ≠ 0
        rw [norm_localWeilIndex]; exact one_ne_zero)
  have hv (t : (Integers F)ˣ) : (γ t : ℂ) / (z : ℂ) =
      normalizedRankOneWeilIndex F ψ hψ (m t) := by
    change localWeilIndex F n ψ hψ (diagonalQuadraticDatum F n (wF t)) / _ = _
    rw [hw]
    exact localWeilIndex_diagonal_single F n ψ hψ i (m t)
  have hc : (c : ℂ) = rankOneWeilDefect F ψ hψ (m a) (m b) := by
    rw [rankOneWeilDefect, ← hv a, ← hv b, ← map_mul, ← hv (a * b)]
    simp only [c, Unitary.coe_div, Submonoid.coe_mul]
    field_simp
  have hc' : c = -1 := Subtype.ext (hc.trans hab)
  rwa [hc'] at hmem

/-- The auxiliary root words are images of the actual canonical integral-root subgroup. -/
theorem integralIntertwinerRootGroup_le_canonical :
    integralIntertwinerRootGroup F n ψ hψ ≤
      (integralCanonicalRootGroup F n ψ hψ).map (integralIntertwinerInclusion F n ψ hψ) := by
  classical
  apply (Subgroup.closure_le _).mpr
  rintro g (h | h | h | h)
  · obtain ⟨i, t, rfl⟩ := h
    refine ⟨integralCanonicalLongRoot F n ψ hψ i t, ?_, rfl⟩
    exact Subgroup.subset_closure (Or.inl ⟨i, t, rfl⟩)
  · obtain ⟨i, j, hij, t, rfl⟩ := h
    refine ⟨integralCanonicalShortRoot F n ψ hψ i j hij t, ?_, rfl⟩
    exact Subgroup.subset_closure (Or.inr (Or.inl ⟨i, j, hij, t, rfl⟩))
  · obtain ⟨i, t, rfl⟩ := h
    refine ⟨integralCanonicalNegativeLongRoot F n ψ hψ i (-t), ?_, ?_⟩
    · exact Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, -t, rfl⟩))))
    · change (integralCanonicalNegativeLongRoot F n ψ hψ i (-t)).val.val = _
      rw [integralCanonicalNegativeLongRoot_val]
      change localIntertwinerLower F n ψ hψ (-(((-t : Integers F) : F) • QuadraticMap.proj i i)) = _
      congr 1
      ext x
      simp
  · obtain ⟨i, j, hij, t, rfl⟩ := h
    refine ⟨integralCanonicalNegativeShortRoot F n ψ hψ i j hij (-t), ?_, ?_⟩
    · exact Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, -t, rfl⟩))))
    · change (integralCanonicalNegativeShortRoot F n ψ hψ i j hij (-t)).val.val = _
      rw [integralCanonicalNegativeShortRoot_val]
      change localIntertwinerLower F n ψ hψ
        (-(((-t : Integers F) : F) • ((2 : F) • QuadraticMap.proj i j))) = _
      congr 1
      ext x
      simp

/-- Integral canonical root lifts generate the entire original metaplectic `K̃`. -/
theorem integralCanonicalRoots_generate (hn : 0 < n) :
    integralCanonicalRootGroup F n ψ hψ = ⊤ := by
  classical
  have criterion {G E B : Type _} [Group G] [Group E] [Group B]
      (H : Subgroup G) (inc : G →* E) (p : E →* B) (ε : E)
      (hi : Function.Injective inc)
      (hk : ∀ g : G, p (inc g) = 1 → inc g = 1 ∨ inc g = ε)
      (hε : ε ∈ H.map inc)
      (hp : ∀ g : G, ∃ s ∈ H, p (inc s) = p (inc g)) : H = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨s, hs, hps⟩ := hp g
    have hker : p (inc (g * s⁻¹)) = 1 := by simp only [map_mul, map_inv, hps, mul_inv_cancel]
    rcases hk (g * s⁻¹) hker with he | he
    · have hg : g = s := by
        apply hi
        exact mul_inv_eq_one.mp (by simpa only [map_mul, map_inv] using he)
      exact hg ▸ hs
    · obtain ⟨t, ht, hte⟩ := hε
      have hg : g = t * s := by
        apply hi
        rw [map_mul]
        apply mul_inv_eq_iff_eq_mul.mp
        simpa only [map_mul, map_inv, hte] using he
      rw [hg]
      exact H.mul_mem ht hs
  let H := integralCanonicalRootGroup F n ψ hψ
  let inc := integralIntertwinerInclusion F n ψ hψ
  apply criterion H inc (localIntertwinerProjection F n ψ hψ)
    (localIntertwinerScalar F n ψ hψ (-1))
  · intro a b h
    exact Subtype.ext (Subtype.ext h)
  · intro g hg
    exact derivedIntertwinerKernel_eq_one_or_neg_one F n ψ hψ g.val hg
  · exact integralIntertwinerRootGroup_le_canonical F n ψ hψ
      (integralIntertwinerRootGroup_neg_one F n ψ hψ hn)
  · intro g
    have hg : ∃ gO : K (Integers F) n,
        symplecticMap n (Integers F).val.toRingHom gO =
          derivedIntertwinerProjection F n ψ hψ g.val := g.property
    obtain ⟨gO, hgO⟩ := hg
    let a := Classical.choose (integralIntertwinerRootGroup_projection_surjective F n ψ hψ gO)
    have ha := (Classical.choose_spec (integralIntertwinerRootGroup_projection_surjective F n ψ hψ gO)).1
    have hpa := (Classical.choose_spec (integralIntertwinerRootGroup_projection_surjective F n ψ hψ gO)).2
    have hs' : ∃ s : metaplecticK F n ψ hψ, s ∈ H ∧ inc s = a :=
      integralIntertwinerRootGroup_le_canonical F n ψ hψ ha
    obtain ⟨s, hs, hsa⟩ := hs'
    refine ⟨s, hs, ?_⟩
    change localIntertwinerProjection F n ψ hψ (inc s) = _
    exact (congrArg (localIntertwinerProjection F n ψ hψ) hsa).trans (hpa.trans hgO)

end IntegralGeneration
end Char2Theta.Dyadic

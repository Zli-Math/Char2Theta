import Char2Theta

/-! Usage checks for the sign, boundary ranks and ring generality. -/

open Char2Theta.Dyadic

example : pairing (O := ℤ) (n := 1) (fun _ => 1, 0) (0, fun _ => 1) = 1 := by
  norm_num [pairing, dotProduct]

example : pairing (O := ℤ) (n := 1) (0, fun _ => 1) (fun _ => 1, 0) = -1 := by
  norm_num [pairing, dotProduct]

example : symplecticAction ℤ 1 (SymplecticGroup.symJ (Fin 1) ℤ) (fun _ => 1, 0) =
    (0, fun _ => 1) := by
  simp [symplecticAction, Matrix.toLinAlgEquiv_apply, symplecticBasis,
    SymplecticGroup.symJ, Matrix.J, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
  funext i
  fin_cases i
  rfl

example {O : Type*} [CommRing O] {n : ℕ} (v : W O n) :
    symplecticAction O n 1 v = v := by
  simp only [map_one, Module.End.one_apply]

example {O : Type*} [CommRing O] {n : ℕ} (g h : K O n) (v : W O n) :
    symplecticAction O n (g * h) v =
      symplecticAction O n g (symplecticAction O n h v) := by
  exact LinearMap.congr_fun ((symplecticAction O n).map_mul g h) v

example (g : K ℤ 0) (v w : W ℤ 0) :
    pairing (symplecticAction ℤ 0 g v) (symplecticAction ℤ 0 g w) = pairing v w :=
  symplecticAction_preserves_pairing g v w

example (g : K (ZMod 2) 2) (v w : W (ZMod 2) 2) :
    pairing (symplecticAction (ZMod 2) 2 g v) (symplecticAction (ZMod 2) 2 g w) = pairing v w :=
  symplecticAction_preserves_pairing g v w

example (g : K (ZMod 4) 1) (v w : W (ZMod 4) 1) :
    pairing (symplecticAction (ZMod 4) 1 g v) (symplecticAction (ZMod 4) 1 g w) = pairing v w :=
  symplecticAction_preserves_pairing g v w

example : LinearMap.toMatrix (symplecticBasis ℤ 1) (symplecticBasis ℤ 1)
    ((2 : ℤ) • LinearMap.id : Module.End ℤ (W ℤ 1)) ∉ K ℤ 1 := by
  rw [← preserves_pairing_iff_matrix]
  intro h
  have hxy := h (fun _ => 1, 0) (0, fun _ => 1)
  norm_num [pairing, dotProduct] at hxy

#print axioms Char2Theta.Dyadic.pairingForm_apply
#print axioms Char2Theta.Dyadic.preserves_pairing_iff_matrix
#print axioms Char2Theta.Dyadic.symplecticAction_matrix
#print axioms Char2Theta.Dyadic.symplecticAction_preserves_pairing

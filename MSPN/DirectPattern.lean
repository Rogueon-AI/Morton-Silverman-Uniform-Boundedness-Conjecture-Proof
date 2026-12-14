import MSPN.GraphExistence

/-!
# Graph words evaluated in a supplied basis

The small system has one coordinate, and there are no wedge constraints.
Consequently the Cramer denominator is the empty determinant. The rows
of the pattern are the given graph evaluations, with no further scaling.
-/

namespace MSPN.GraphPattern
open Matrix
open scoped Classical
noncomputable section

variable {q R s t : ℕ}

private def directCol (q : ℕ) : Fin 1 × Fin (q+1) ≃ Fin 0 ⊕ Fin (q+1) where
  toFun k := Sum.inr k.2
  invFun := Sum.elim Fin.elim0 (fun k => (0,k))
  left_inv k := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv := by
    rintro (k|k)
    · exact Fin.elim0 k
    · rfl

variable (word : Fin s ⊕ Fin t ≃ (Fin R → Fin (q+1) × Fin (q+1)))

/-- Use one label for each coordinate on each side of each graph pair. -/
abbrev direct : GraphPattern (Fintype.card (Fin s × Bool × Fin (q+1))) where
  a := 1
  b := q+1
  q := 0
  h := q+1
  s := s
  t := t
  R := R
  col := directCol q
  first := Fin.elim0
  second := Fin.elim0
  small := Fin.elim0
  large := Fin.elim0
  test := fun _ _ => 0
  target := fun j side k => some (Fintype.equivFin _ (j,side,k))
  word := word

theorem direct_complete : (direct word).Complete := by
  intro a
  exact ⟨word.symm a,Equiv.refl _,word.apply_symm_apply a⟩

variable {X K : Type} [Field K] {G : Set (X × X)} {V : Submodule K (X → K)}
  (T : Fin s → G) (B : Module.Basis (Fin (q+1)) K V)

def directLabels : Fin (Fintype.card (Fin s × Bool × Fin (q+1))) → K :=
  fun i =>
    let z := (Fintype.equivFin (Fin s × Bool × Fin (q+1))).symm i
    (B z.2.2).val (if z.2.1 then (T z.1).val.2 else (T z.1).val.1)

theorem direct_read (j : Fin s) (side : Bool) (k : Fin (q+1)) :
    read (directLabels T B) ((direct word).target j side k) =
      (B k).val (if side then (T j).val.2 else (T j).val.1) := by
  change directLabels T B (Fintype.equivFin _ (j,side,k)) = _
  simp only [directLabels,Equiv.symm_apply_apply]

theorem direct_pivot : ((direct word).wedge (directLabels T B)).toCols₁.det ≠ 0 := by
  rw [Matrix.det_fin_zero]
  exact one_ne_zero

theorem direct_point (j : Fin s) (side : Bool) (z : Fin (q+1)) :
    (direct word).point (directLabels T B) j side z =
      (B z).val (if side then (T j).val.2 else (T j).val.1) := by
  let M := (direct word).wedge (directLabels T B)
  change (∑ k : Fin (q+1), cramerColumns M.toCols₁ M.toCols₂ (.inr k) z *
    read (directLabels T B) ((direct word).target j side k)) = _
  simp [cramerColumns_free,Matrix.det_fin_zero,ite_mul]
  exact direct_read word T B j side z

theorem direct_rows :
    (direct word).rows (directLabels T B) = ((direct word).evaluations G B).submatrix T id := by
  ext j c
  simp only [rows,evaluations,Matrix.of_apply,Matrix.submatrix_apply,id_eq,direct_point,
    Bool.false_eq_true, ite_false, ite_true]

end
end MSPN.GraphPattern

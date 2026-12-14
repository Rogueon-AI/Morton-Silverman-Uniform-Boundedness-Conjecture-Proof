import MSPN.GraphExistence
import MSPN.GraphFrame

/-!
# Graph frames with the pivot columns first

Choose independent graph rows and a nonzero maximal minor of their word
matrix. The permutation in the minor puts its columns in the first block
without changing the rank of the matrix on the entire graph.
-/

namespace MSPN
open Matrix Module
open scoped Classical
noncomputable section

variable {K X : Type} [Field K] {q : ℕ} {V : Submodule K (X → K)}

theorem exists_pivot_words (B : Module.Basis (Fin (q+1)) K V) (G : Set (X × X)) (R : ℕ) :
    ∃ (s t : ℕ) (word : Fin s ⊕ Fin t ≃ (Fin R → Fin (q+1) × Fin (q+1))) (T : Fin s → G),
      let P := GraphPattern.ofWordEquiv word
      finrank K (P.equations G B) = t ∧
        ((P.evaluations G B).submatrix T id).toCols₁.det ≠ 0 := by
  let W := Fin R → Fin (q+1) × Fin (q+1)
  let A : Matrix G W K := Matrix.of fun g a =>
    ∏ r, (B (a r).1).val g.val.1 * (B (a r).2).val g.val.2
  let s := finrank K (LinearMap.range A.mulVecLin)
  let t := finrank K (LinearMap.ker A.mulVecLin)
  have hc : s + t = Fintype.card W := by
    simpa using A.mulVecLin.finrank_range_add_finrank_ker
  have hker (word : Fin s ⊕ Fin t ≃ W) :
      finrank K ((GraphPattern.ofWordEquiv word).equations G B) = t := by
    let M := (GraphPattern.ofWordEquiv word).evaluations G B
    have hcol : Set.range M.col = Set.range A.col := by
      ext f
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨word i,rfl⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨i,rfl⟩ := word.surjective a
        exact ⟨i,rfl⟩
    have hIm : LinearMap.range M.mulVecLin = LinearMap.range A.mulVecLin := by
      rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin,hcol]
    have hr := M.mulVecLin.finrank_range_add_finrank_ker
    rw [hIm] at hr
    have hr' : s + finrank K (LinearMap.ker M.mulVecLin) = s+t := by
      refine hr.trans ?_
      simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_left_cancel hr'
  let w : Fin s ⊕ Fin t ≃ W := Fintype.equivOfCardEq (by simp only
    [Fintype.card_sum,Fintype.card_fin,hc])
  let P := GraphPattern.ofWordEquiv w
  obtain ⟨T,_,hT⟩ := finite_row_frame (P.evaluations G B) (hker w)
  let D := (P.evaluations G B).submatrix T id
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (P.minors_ne_of_span D hT)
  let word := (P.order i).trans w
  refine ⟨s,t,word,T,hker word,?_⟩
  exact right_ne_zero_of_mul (show P.minors D i ≠ 0 from hi)

end
end MSPN

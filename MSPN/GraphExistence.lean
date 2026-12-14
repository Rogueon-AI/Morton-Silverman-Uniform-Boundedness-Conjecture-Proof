import MSPN.BasisChange
import MSPN.WedgeTransport

/-!
# Complete graph frames for arbitrary point sets

Evaluate all words at the chosen pairs. Rank and nullity determine the two
sizes of the coordinate indexing type. This construction concerns only
the simultaneous graph orbit. It does not furnish a multiplier sample.
-/

namespace MSPN
open Matrix Module
open scoped Classical
noncomputable section

namespace GraphPattern

variable {h s t R : ℕ}

/-- A pure graph frame. Its unused column data have a single row and no
constraints, and its target labels are constant. -/
abbrev ofWordEquiv (e : Fin s ⊕ Fin t ≃ (Fin R → Fin h × Fin h)) :
    GraphPattern 0 where
  a := 1
  b := h
  q := 0
  h := h
  s := s
  t := t
  R := R
  col := Fintype.equivOfCardEq (by simp)
  first := fun _ => 0
  second := fun _ => 0
  small := fun _ _ => none
  large := fun _ _ => none
  test := fun _ _ => 0
  target := fun _ _ _ => none
  word := e

theorem ofWordEquiv_complete (e : Fin s ⊕ Fin t ≃ (Fin R → Fin h × Fin h)) :
    (ofWordEquiv e).Complete := by
  intro a
  exact ⟨e.symm a,Equiv.refl _,e.apply_symm_apply a⟩

end GraphPattern

variable {K X : Type} [Field K] {q : ℕ} {V : Submodule K (X → K)}

/-- Any basis and any graph relation admit a complete word frame with
exactly the required nullity. No finiteness of the graph is needed. -/
theorem exists_graph_pattern (B : Module.Basis (Fin (q+1)) K V) (G : Set (X × X)) (R : ℕ) :
    ∃ (P : GraphPattern 0) (e : Fin P.h ≃ Fin (q+1)),
      P.R = R ∧ P.Complete ∧ finrank K (P.equations G (B.reindex e.symm)) = P.t := by
  let W := Fin R → Fin (q+1) × Fin (q+1)
  let A : Matrix G W K := Matrix.of fun g a =>
    ∏ r, (B (a r).1).val g.val.1 * (B (a r).2).val g.val.2
  let s := finrank K (LinearMap.range A.mulVecLin)
  let t := finrank K (LinearMap.ker A.mulVecLin)
  have hc : s + t = Fintype.card W := by
    simpa using A.mulVecLin.finrank_range_add_finrank_ker
  let σ : Fin s ⊕ Fin t ≃ W := Fintype.equivOfCardEq (by simp only
    [Fintype.card_sum,Fintype.card_fin,hc])
  let P := GraphPattern.ofWordEquiv σ
  refine ⟨P,Equiv.refl _,rfl,GraphPattern.ofWordEquiv_complete σ,?_⟩
  change finrank K (P.equations G (B.reindex (Equiv.refl _))) = t
  rw [Module.Basis.reindex_refl]
  let M := P.evaluations G B
  have hcol : Set.range M.col = Set.range A.col := by
    ext f
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨i,rfl⟩ := σ.surjective a
      exact ⟨i,rfl⟩
  have hIm : LinearMap.range M.mulVecLin = LinearMap.range A.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin,hcol]
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  rw [hIm] at hr
  have hr' : s + finrank K (LinearMap.ker M.mulVecLin) = s+t := by
    refine hr.trans ?_
    simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin]
    rfl
  exact Nat.add_left_cancel hr'

end
end MSPN

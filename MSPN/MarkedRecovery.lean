import MSPN.MarkedPair
import MSPN.PairRecovery

namespace MSPN
attribute [local instance] projectiveZariski
variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

theorem PairLift.Marked.raise {E : PairLift C} (h : E.Marked) {R : ℕ} (hR : E.R ≤ R) :
    (E.raise R hR).Marked :=
  ⟨h.on_lift,h.marked,h.embedded,h.chart,h.graph⟩

theorem Core.marked_cutoff (C : Core s) :
    ∃ E : PairLift C, E.Cutoff ∧ E.Marked ∧ E.a = 1 ∧ E.b = E.q+1 ∧ E.P.W = E.P.V := by
  obtain ⟨E,h,a,b,v⟩ := C.marked_pair
  obtain ⟨R,hR,hb⟩ := E.exists_raise
  exact ⟨E.raise R hR,hb,h.raise hR,a,b,v⟩

theorem PairLift.Marked.recovered {E : PairLift C} (h : E.Marked)
    {c : Fin k → LimitField s} {L : Normalized C c} (hc : E.Changed c L) :
    ∃ p : E.P.X → L.T, (∀ x, L.ν (p x).val = E.L.ν (E.P.project x)) ∧
      ∀ x y, (x,y) ∈ E.P.G ↔ L.g (p x).val = (p y).val := by
  obtain ⟨T,H,A,rfl⟩ := hc
  let F := projectivity T
  have hm (x : E.P.X) : F (E.P.project x) ∈ ((E.L.change T H).withField c A).T := by
    refine ⟨Set.mem_image_of_mem F (h.on_lift x),?_⟩
    change E.L.ν (F.symm (F _)) ∈ marksOf s
    rw [F.symm_apply_apply]
    exact h.marked x
  refine ⟨fun x => ⟨_,hm x⟩,?_,?_⟩
  · intro x
    change E.L.ν (F.symm (F _)) = _
    rw [F.symm_apply_apply]
  · intro x y
    change _ ↔ F (E.L.g (F.symm (F _))) = F _
    rw [F.symm_apply_apply,F.injective.eq_iff,h.graph]

end MSPN

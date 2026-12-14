import MSPN.MarkedTensor
import MSPN.ValProducts
import MSPN.ValConstruction

/-! # What a counterexample forces on an actual marked component -/
namespace MSPN
open Valuative
open scoped Classical
noncomputable section
variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c}

theorem PairLift.Marked.linear_test {E : PairLift C} (h : E.Marked)
    (hb : E.b = E.q + 1) (hW : E.P.W = E.P.V) (hc : E.Changed c L) (n : ℕ) :
    Tested L (E.P.systems true) n 1 (3 * (n * (L.q+1))) := by
  obtain ⟨B,e,hB,hall⟩ := h.tensor_family hb hW hc n
  refine ⟨B,hB,?_⟩
  intro l _
  obtain ⟨x,a,ha,hx,ho,he⟩ := hall l
  exact product_certificate e _ _ x a ha hx ho he

namespace PairLift

/-- The cost of every test grows at least linearly, while tests with
a specific linear cost are available for every number of copies. -/
def PositiveCost (E : PairLift C) (L : Normalized C c) : Prop :=
  (∀ n, Tested L (E.P.systems true) n 1 (3 * (n * (L.q+1)))) ∧
  ∃ t : ℝ, 1 ≤ t ∧ ∀ n Q r : ℕ, 0 < n → 0 < Q →
    Tested L (E.P.systems true) n Q r → (n:ℝ) * Q ≤ t * ((Q:ℝ) + r)

theorem positive_cost (E : PairLift C) (hd : 2 ≤ d) (hR : E.Cutoff) (h : E.Marked)
    (ha : E.a = 1) (hb : E.b = E.q + 1) (hW : E.P.W = E.P.V) :
    ∃ (k : ℕ) (c : Fin k → LimitField s) (L : Normalized C c),
      c ≠ 0 ∧ E.IdealChange c L ∧ E.PositiveCost L := by
  by_contra hno
  apply E.test_contradiction hd hR
  intro k c L hc hL t ht
  by_contra hfail
  refine hno ⟨k,c,L,hc,hL,h.linear_test hb hW hL.1,t,ht,?_⟩
  intro n Q r hn hQ htst
  apply le_of_not_gt
  intro hs
  refine hfail ⟨n,Q,r,hn,hQ,hs,?_⟩
  intro side
  cases side
  · exact Or.inl ha
  · exact Or.inr htst

end PairLift

theorem Core.obstruction (C : Core s) (hd : 2 ≤ d) :
    ∃ E : PairLift C, E.Cutoff ∧ E.Marked ∧ E.a = 1 ∧ E.b = E.q+1 ∧ E.P.W = E.P.V ∧
    ∃ (k : ℕ) (c : Fin k → LimitField s) (L : Normalized C c),
      c ≠ 0 ∧ E.IdealChange c L ∧ E.PositiveCost L := by
  obtain ⟨E,hR,h,ha,hb,hW⟩ := C.marked_cutoff
  exact ⟨E,hR,h,ha,hb,hW,E.positive_cost hd hR h ha hb hW⟩

end
end MSPN

import MSPN.PairRecovery
import MSPN.SparseCost
import MSPN.Sparse

/-! # Geometric input after eliminating graph patterns and product sampling -/
namespace MSPN
open Set
open scoped Classical
noncomputable section
variable {N d D : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

namespace PairLift
variable (E : PairLift C)

def HasSpreads : Prop :=
  ∀ {k : ℕ} (c : Fin k → LimitField s) (L : Normalized C c), c ≠ 0 → E.IdealChange c L →
    E.Sparse L

theorem raise_spreads (R : ℕ) (hr : E.R ≤ R) (h : E.HasSpreads) : (E.raise R hr).HasSpreads := by
  rintro k c L hc ⟨⟨T,H,A,he⟩,hI⟩
  obtain ⟨H'⟩ := E.L.forms.change T
  exact h c L hc ⟨⟨T,H',A,he⟩,hI⟩

theorem contradiction (hd : 2 ≤ d) (hD : 1 ≤ D)
    (V : OAI.NumberTheory.Vojta.TruncatedHeightInequality) (hb : E.Cutoff) (h : E.HasSpreads) :
    False := by
  obtain ⟨D',hr,hm⟩ := E.P.uniform_plan E.R
  let U := E.initial D' hr hd
  let P := E.chart D' hr hm hd
  obtain ⟨c,hc,_,cheap⟩ := U.F.choose_code
  obtain ⟨L,hL⟩ := E.ideal_recover D' hr hd hb hc
  obtain ⟨big,R,hR,hbound⟩ := L.specialize hd
  let F := (U.F.P.degree : ℝ) * U.F.J * (2 * ((E.a:ℝ) + E.b))
  obtain ⟨n,m,B,J,hn,ha,hb',prod⟩ := E.sparse_bounds (h c L hc.ne_zero hL)
    F (10 * (D:ℝ)^5 * R) R (by unfold F; positivity) (by positivity) hR
  have wide : P.Enough (E.costs B J) := by
    intro i
    cases i
    · change 2 * (E.a : ℝ) ≤ 2 * ((E.a : ℝ) + E.b)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
    · change 2 * (E.b : ℝ) ≤ 2 * ((E.a : ℝ) + E.b)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)
  let p := charges C U.F.J U.F.P.degree R hR hd (E.costs B J)
  exact impossible_small_product (p := p) (Q := U.F.P) (G := U.F.G) (V := U.F.V)
    (c := c) V hD le_rfl cheap big hn ha hb'
    (P.assemble (L := L) (n := n) (m := m) (fun i => ((prod i).some.tensor hd).some)
      wide hn hd hR hbound)

end PairLift

def SpreadConstruction (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s), ∃ E : PairLift C, E.HasSpreads

theorem uniform_from_spreads (hd : 2 ≤ d) (hD : 1 ≤ D)
    (V : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (construction : SpreadConstruction N d D) : Uniform N d D := by
  apply uniform_of_no_sequence
  intro s
  obtain ⟨C⟩ := extract_core s (by omega)
  obtain ⟨E,h⟩ := construction s C
  obtain ⟨R,hR,hb⟩ := E.exists_raise
  exact (E.raise R hR).contradiction hd hD V hb (E.raise_spreads R hR h)

end
end MSPN

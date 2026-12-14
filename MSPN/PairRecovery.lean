import MSPN.PairLift
import MSPN.IdealRecovery

/-!
# Recovering the ideal with the adjacent graph code

A degree chosen on the original support before picking a pattern suffices
for every subsequent coordinate change.
-/
namespace MSPN
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

namespace PairLift

variable (E : PairLift C)

def IdealChange {k : ℕ} (c : Fin k → LimitField s) (L : Normalized C c) : Prop :=
  E.Changed c L ∧
    ∃ A : Finset (MvPolynomial (Fin (L.q+1)) (Subfield.closure (codeRatios limitFilter (codeAt c)))),
      Ideal.map (MvPolynomial.map (Subfield.closure (codeRatios limitFilter (codeAt c))).subtype)
        (Ideal.span (↑A : Set _)) = Ideal.span (supportEquations L.X)

def Cutoff : Prop :=
  Ideal.span (equationsThrough E.L.X E.R) = Ideal.span (supportEquations E.L.X)

/-- Only the bound on the degrees changes. The markings, graph, systems,
and the equations realizing the lift are the original ones. -/
def raise (R : ℕ) (hR : E.R ≤ R) : PairLift C :=
  ⟨E.a, E.b, E.q, R,
    ⟨E.L.X, E.L.g, E.L.ν, E.L.closed, E.L.irreducible, E.L.lift, E.L.graph, E.L.finite,
      E.L.comm, ⟨E.L.forms.t, E.L.forms.b, E.L.forms.P, E.L.forms.J,
        E.L.forms.hP, E.L.forms.hJ, fun i => (E.L.forms.hb i).trans hR,
        E.L.forms.hn, E.L.forms.he, E.L.forms.ha, E.L.forms.hm⟩⟩,
    E.P, E.degree.trans hR, E.graph, E.dense⟩

theorem exists_raise : ∃ R, ∃ hR : E.R ≤ R, (E.raise R hR).Cutoff := by
  obtain ⟨r,hr⟩ := exists_support_cutoff E.L.X
  exact ⟨max E.R r, le_max_left _ _, hr _ (le_max_right _ _)⟩

theorem enlarge : ∃ E' : PairLift C, E.R ≤ E'.R ∧ E'.Cutoff ∧
    E'.a = E.a ∧ E'.b = E.b ∧ E'.q = E.q ∧ HEq E'.P E.P ∧
    HEq E'.L.X E.L.X ∧ HEq E'.L.g E.L.g ∧ HEq E'.L.ν E.L.ν := by
  obtain ⟨R,hR,h⟩ := E.exists_raise
  exact ⟨E.raise R hR,hR,h,rfl,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

theorem ideal_recover (D' : AdjacentPlan E.a E.b (E.q+1) E.R)
    (hr : E.P.Rank D') (hd : 2 ≤ d) (hb : E.Cutoff)
    {c : Fin (E.initial D' hr hd).F.P.size → LimitField s}
    (hc : (E.initial D' hr hd).F.P.IsGraphCode
      (E.initial D' hr hd).F.G (E.initial D' hr hd).F.b c) :
    ∃ L : Normalized C c, E.IdealChange c L := by
  obtain ⟨L,hL⟩ := (E.initial D' hr hd).recover_strict hc
  refine ⟨L,hL.recovered,?_⟩
  obtain ⟨T,H,A,rfl,law⟩ := hL
  obtain ⟨B,_,he,_⟩ := law.descend_support (support_cutoff_change T hb)
  exact ⟨B,he⟩

end PairLift
end
end MSPN

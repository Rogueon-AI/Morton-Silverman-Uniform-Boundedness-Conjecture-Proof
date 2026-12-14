import MSPN.Family
import MSPN.DivisorHeight

/-!
# From section evaluations on the family to the uniform height comparison

The input specifies sheaf isomorphisms and the values of sections.
The additive error is obtained from the height machine uniformly over
all specializations of the chosen model.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry CategoryTheory
open scoped Classical
noncomputable section

variable {N d D k n m : ℕ} {s : ∀ i, Large N d D i}
  {C : Core s} {c : Fin k → LimitField s} {L : Normalized C c}
  {a : Costs} {Y : TotalSpace}

def EvaluatedFamily (L : Normalized C c) (a : Costs) (n m : ℕ) (Y : TotalSpace)
    (y : Y.X) {α : Type} [Finite α] (w : α → LimitField s) : Prop :=
  ∃ (t : MarkedTuple L n m) (b : ℕ) (e : Fin (b+1) ≃ Fin k) (hc : c ∘ e ≠ 0)
      (M : AffineModel limitFilter (fun i => (s i).K) y),
    PointField.Birational
      (joined (Projectivization.mk _ (c ∘ e) hc)
        (fun j => upoint limitFilter (t.original j))) (fun j => M.r (M.a j)) ∧
    ∃ (Q j : ℕ) (S : SectionHeight.Decomposition Y n b L.q Q j α),
      (Q : ℝ) = (↑(d ^ C.period : ℕ) : ℝ)^m ∧ 0 < Q ∧
      (S.rA : ℝ) ≤ a.base ∧ (S.rK : ℝ) ≤ Q * a.base ∧ (j : ℝ) ≤ a.adj ∧
      ∀ x : ℕ → AlgPt Y.π, M.Realizes x →
        ∀ᶠ i in limitFilter,
          ∃ (r : sp (s i).K ⟶ Y.X) (hz : codeAt c i ∘ e ≠ 0),
            supp r = supp (x i).val ∧
            S.Realizes r (Projectivization.mk _ _ hz) (fun j => t.original j i)
              (fun j => t.image j i) (fun j => Ultrafield.rep (w j) i)

theorem EvaluatedFamily.onFamily {α : Type} [Finite α] {w : α → LimitField s} {y : Y.X}
    (h : EvaluatedFamily L a n m Y y w) : OnFamily L a n m Y y w := by
  obtain ⟨t,b,e,hc,M,hbir,Q,j,S,hQ,hpos,ha,hk,hj,hr⟩ := h
  obtain ⟨E,hE⟩ := S.estimate a _ m hQ hpos ha hk hj
  refine ⟨t,b,e,hc,M,hbir,fun x hx => ⟨E,?_⟩⟩
  filter_upwards [hr x hx] with i hi
  obtain ⟨r,hz,hs,hdata⟩ := hi
  refine hE (x i) r _ _ _ _ _ hs hdata ?_
  rw [normalizedProjectiveHeight, Projectivization.logHeight_mk,
    Height.logHeight_comp_equiv, scaleOf, ht, NumberField.totalWeight_eq_finrank]
  exact le_add_of_nonneg_left zero_le_one

end
end MSPN

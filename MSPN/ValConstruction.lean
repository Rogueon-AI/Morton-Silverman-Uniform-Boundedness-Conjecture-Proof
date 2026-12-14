import MSPN.ValTest
import MSPN.RatioPrice
import MSPN.MarkedRecovery

/-! # A second reduction, using valuation rings of function fields -/
namespace MSPN
open Filter Valuative OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D k n Q r : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c}

namespace Valuative

theorem charge_small {F R t : ℝ} (hF : 0 ≤ F) (hR : 1 ≤ R)
    (ht : F * ((10 * (D:ℝ)^5 + 1) * R + 1) ≤ t)
    (hQ : 0 < Q) (h : t * ((Q:ℝ) + r) < n * (Q:ℝ)) :
    F * charge D r Q R < n := by
  have hh := (mul_le_mul_of_nonneg_right ht
    (show (0:ℝ) ≤ Q + (r:ℝ) by positivity)).trans_lt h
  rw [charge]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (Q:ℝ) by positivity)
  rw [show F * (((r:ℝ) / Q + 10 * (D:ℝ)^5 + 1) * R + 1) * Q =
    F * (((r:ℝ) + (10 * (D:ℝ)^5 + 1) * Q) * R + Q) by
      have : 0 < (Q:ℝ) := by exact_mod_cast hQ
      field_simp
      ring]
  linarith only [hh,show 0 ≤ F * 10 * (D:ℝ)^5 * R * (r:ℝ) by positivity,
    show 0 ≤ F * (r:ℝ) by positivity]

theorem trivial_price {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {S : LinearSystem X (LimitField s)} (h : S.dim = 1) (n : ℕ)
    (c : Fin k → LimitField s) {T : ℝ} (ht : 0 ≤ T) :
    ∃ B : Matrix (S.Axis n) (S.Axis n) (LimitField s), B.det ≠ 0 ∧
      @Generically _ (slices (Fin n) X) (Copies n Set.univ) (fun z =>
        ∀ᶠ i in limitFilter, MSPN.ht (fun j => Ultrafield.rep (S.tensor B z j) i)
          ≤ T * scaleOf c i) := by
  have : Subsingleton (Fin S.dim) := by rw [h]; infer_instance
  have : Subsingleton (S.Axis n) := inferInstance
  let _ := slices (Fin n) X
  refine ⟨1,by simp,Set.univ,isOpen_univ,Set.univ_nonempty,fun _ _ _ => ?_⟩
  apply Eventually.of_forall
  intro i
  rw [MSPN.ht,Height.logHeight_eq_zero_of_subsingleton,zero_div]
  exact mul_nonneg ht (zero_le_one.trans (scaleOf_ge c i))

end Valuative

namespace PairLift
variable (E : PairLift C)

/-- The only costs here are numbers of coordinate pairs and powers.
There is no input estimate on specialized values. -/
def HasTests : Prop :=
  ∀ {k : ℕ} (c : Fin k → LimitField s) (L : Normalized C c), c ≠ 0 → E.IdealChange c L →
    ∀ t : ℝ, 1 ≤ t → ∃ n Q r : ℕ, 0 < n ∧ 0 < Q ∧ t * ((Q:ℝ) + r) < n * (Q:ℝ) ∧
      ∀ side, (E.P.systems side).dim = 1 ∨ Tested L (E.P.systems side) n Q r

theorem test_contradiction (hd : 2 ≤ d) (hb : E.Cutoff) (h : E.HasTests) : False := by
  obtain ⟨D',hr,hm⟩ := E.P.uniform_plan E.R
  let U := E.initial D' hr hd
  let P := E.chart D' hr hm hd
  obtain ⟨c,hc,_,cheap⟩ := U.F.choose_code
  obtain ⟨L,hL⟩ := E.ideal_recover D' hr hd hb hc
  obtain ⟨big,R,hR,hbound⟩ := L.specialize hd
  let width := 2 * ((E.a:ℝ) + E.b)
  let F := (U.F.P.degree : ℝ) * U.F.J * width
  let t := max 1 (F * ((10 * (D:ℝ)^5 + 1) * R + 1))
  obtain ⟨n,Q,r,hn,hQ,hs,prod⟩ := h c L hc.ne_zero hL t (le_max_left _ _)
  have ht : 0 ≤ charge D r Q R := by unfold charge; positivity
  have wide (i) : 2 * ((P.S i).dim : ℝ) ≤ width := by
    cases i
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg E.b)) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg E.a)) (by norm_num)
  have hl : F * charge D r Q R < n := charge_small
    (by unfold F width; positivity) hR (le_max_right _ _) hQ hs
  apply P.price_contradiction cheap big hn wide ht hl
  intro i
  rcases prod i with hi|hi
  · exact trivial_price hi n c ht
  · exact hi.bound hQ big hR hbound

end PairLift

def DifferentialConstruction (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s), ∃ E : PairLift C, E.Cutoff ∧ E.HasTests

theorem uniform_from_tests (hd : 2 ≤ d) (h : DifferentialConstruction N d D) :
    Uniform N d D := by
  apply uniform_of_no_sequence
  intro s
  obtain ⟨C⟩ := extract_core s (by omega)
  obtain ⟨E,hb,hh⟩ := h s C
  exact E.test_contradiction hd hb hh

end
end MSPN

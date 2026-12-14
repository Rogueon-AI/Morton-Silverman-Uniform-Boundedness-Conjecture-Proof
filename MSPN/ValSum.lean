import MSPN.Valuative
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GlobalCost
import OAI.NumberTheory.Vojta.Geometry.Height.WeilHeight

/-! # Summing local Jacobian bounds over all normalized places -/
namespace MSPN.Valuative
open Function OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith ArithmeticJacobian
open scoped Classical
noncomputable section

theorem sum_bound {K A T W U : Type} [Field K] [NumberField K]
    [Finite A] [Finite T] [Finite W] [Finite U]
    (w : W → K) (a : U → K) (Q : ℕ)
    (f : A → T → K) (hf : ∀ x i, f x i ≠ 0) (J : A → K) (P : PlaceBound)
    (sel : Place K → A)
    (h : ∀ v : Place K, (Q : ℝ) * Real.log (v.abvMax w) ≤ Real.log (v.abvMax a) +
      Q * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v))) + P v.base) :
    (Q : ℝ) * ht w ≤ ht a + Q * income f J sel + (∑ᶠ b, P b) := by
  have sums {g : Place K → ℝ} (hg : HasFiniteSupport g) :=
    hasSum_finsum (hg.mul_right Place.weight)
  have hw := sums (Place.hasFiniteSupport_log_abvMax (Set.finite_range w))
  have ha := sums (Place.hasFiniteSupport_log_abvMax (Set.finite_range a))
  have hi := sums ((finiteSupport_log J sel).sub (finiteSupport_penalty hf sel))
  have hp := sums (Place.hasFiniteSupport_base (K := K) P.hasFiniteSupport)
  unfold ht income
  rw [NumberField.totalWeight_eq_finrank,Place.logHeight_eq w (Set.finite_range w),
    Place.logHeight_eq a (Set.finite_range a),← Place.weighted_base K P.hasFiniteSupport]
  refine hasSum_le (fun v => ?_) (hw.mul_left (Q : ℝ))
    ((ha.add (hi.mul_left (Q : ℝ))).add hp)
  dsimp only [Pi.mul_apply,Pi.sub_apply]
  simpa only [mul_add, mul_left_comm (Q : ℝ) v.weight] using
    mul_le_mul_of_nonneg_left (h v) v.weight_pos.le

end
end MSPN.Valuative

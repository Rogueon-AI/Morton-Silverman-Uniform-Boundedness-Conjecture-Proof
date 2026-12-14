import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute heights for a tensor followed by a linear map. -/
namespace MSPN
open Height
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable {I J O : Type} [Fintype I] [Fintype J] [Fintype O]

/-- Normalize Mathlib's logarithmic height by the total archimedean weight. -/
def ht {A : Type} [Finite A] (x : A → K) : ℝ := logHeight x / (totalWeight K : ℝ)

lemma weight_pos (K : Type) [Field K] [NumberField K] : (0:ℝ) < totalWeight K := by
  exact_mod_cast NumberField.totalWeight_pos K

lemma ht_nonneg {A : Type} [Finite A] (x : A → K) : 0 ≤ ht x :=
  div_nonneg (logHeight_nonneg _) (weight_pos K).le

lemma ht_rescale {A : Type} [Finite A] (x : A → K) {c : K} (hc : c ≠ 0) :
    ht (c • x) = ht x := by
  unfold ht
  rw [logHeight_smul_eq_logHeight _ hc]

lemma ht_pow {A : Type} [Finite A] (x : A → K) (r : ℕ) :
    ht (x ^ r) = r * ht x := by
  unfold ht
  rw [logHeight_pow, mul_div_assoc]

def box (x : I → J → K) (u : I → J) : K := ∏ i, x i (u i)

omit [NumberField K] in
lemma box_nonzero {x : I → J → K} (hx : ∀ i, x i ≠ 0) : box x ≠ 0 := by
  classical
  have h : ∀ i, ∃ j, x i j ≠ 0 := by
    intro i
    by_contra! h
    exact hx i (funext h)
  choose f hf using h
  intro h0
  have hh : box x f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf i
  exact hh (congrFun h0 f)

lemma ht_box {x : I → J → K} (hx : ∀ i, x i ≠ 0) :
    ht (box x) = ∑ i, ht (x i) := by
  classical
  unfold ht box
  rw [logHeight_fun_prod_eq (ι := fun _ : I => J) hx, Finset.sum_div]

/-- A joint linear expression applied to every Cartesian product monomial. -/
def combine (A : O × (I → J) → K) (x : I → J → K) (o : O) : K :=
  ∑ u : I → J, A (o,u) * box x u

lemma ht_combine (A : O × (I → J) → K) {x : I → J → K}
    (hx : ∀ i, x i ≠ 0) :
    ht (combine A x) ≤ Real.log (Nat.card (I → J)) + ht A + ∑ i, ht (x i) := by
  classical
  rw [← ht_box hx]
  have p := weight_pos K
  have hu := div_le_div_of_nonneg_right
    (logHeight_linearMap_apply_le A (box x)) p.le
  rw [add_div, add_div, mul_comm (totalWeight K : ℝ), mul_div_cancel_right₀ _ p.ne'] at hu
  exact hu

/-- Every monomial uses each input column exactly once. The same scalar
    must rescale the whole output. No upper bound on that scalar is used. -/
theorem encoded_bound (A : O × (I → J) → K) {x : I → J → K}
    (hx : ∀ i, x i ≠ 0) {y : O → K} {c : K} (hc : c ≠ 0)
    {r : ℕ} (he : combine A x = c • (y ^ r)) :
    (r : ℝ) * ht y ≤ Real.log (Nat.card (I → J)) + ht A + ∑ i, ht (x i) := by
  have h := ht_combine A hx
  rw [he,ht_rescale _ hc,ht_pow] at h
  exact h

/-- Joint degree bound after repeating a whole list of pairs r times.
    Includes multihomogeneous expressions padded with common factors. -/
theorem reconstruction_bound {r : ℕ} (A : O × (Fin r × I → J) → K)
    {x : I → J → K} (hx : ∀ i, x i ≠ 0) {y : O → K} {c : K} (hc : c ≠ 0)
    (he : combine A (fun t => x t.2) = c • y) :
    ht y ≤ Real.log (Nat.card (Fin r × I → J)) + ht A + r * ∑ i, ht (x i) := by
  classical
  have h := ht_combine A (x := fun t => x t.2) (fun t => hx t.2)
  rw [he,ht_rescale _ hc,Fintype.sum_prod_type] at h
  simpa using h

/-- One coefficient in a vertical rounding error, including negative input. -/
theorem vertical_rounding (x : ℝ) {m : ℝ} (hm : 1 ≤ m) :
    0 ≤ (⌈x⌉ : ℝ) - x ∧ (⌈x⌉ : ℝ) - x ≤ m := by
  exact ⟨sub_nonneg.mpr (Int.le_ceil x), by linarith [Int.ceil_lt_add_one x]⟩

end
end MSPN

import MSPN.Tensor

/-!
# A fixed integer coefficient tuple over varying number fields

Each entry of a tuple occurs in the tensor of the two-entry columns
consisting of that entry and 1. This gives a sum of scalar heights. For an
integer, summing copies of 1 makes the field weight cancel on normalization.
-/

namespace MSPN

open Height

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

/-- The normalized projective height is at most the sum of the normalized
scalar heights, even for tuples containing zero coordinates. -/
theorem ht_le_sum_scalar (x : ι → K) :
    ht x ≤ ∑ i, logHeight₁ (x i) / (totalWeight K : ℝ) := by
  classical
  let y (i : ι) : Fin 2 → K := ![x i, 1]
  have hy (i : ι) : y i ≠ 0 := by simp [y]
  let f (i j : ι) : Fin 2 := if j = i then 0 else 1
  have select : box y ∘ f = x := by
    funext i
    rw [Function.comp_apply, box, Finset.prod_eq_single i]
    · simp [f, y]
    · intro j _ hji
      simp [f, y, hji]
    · simp
  have h := div_le_div_of_nonneg_right (logHeight_comp_le f (box y)) (weight_pos K).le
  rw [select] at h
  calc
    ht x ≤ ht (box y) := h
    _ = ∑ i, logHeight₁ (x i) / (totalWeight K : ℝ) := by
      rw [ht_box hy]
      simp only [ht, y, logHeight₁_eq_logHeight]

/-- The height of a column is bounded by the sum for its scalar ratios to
one nonzero entry. The ratio of that entry to itself has height zero. -/
theorem ht_le_sum_ratios [DecidableEq ι] (x : ι → K) {j : ι} (hj : x j ≠ 0) :
    ht x ≤ ∑ i ∈ Finset.univ.erase j, logHeight₁ (x i / x j) / (totalWeight K : ℝ) := by
  have he : (fun i => x i / x j) = (x j)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have h := ht_le_sum_scalar (fun i => x i / x j)
  rw [he, ht_rescale _ (inv_ne_zero hj)] at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at h
  simpa [hj] using h

/-- The convention for the real logarithm at zero includes the zero entry. -/
theorem normalized_integer_height_le (z : ℤ) :
    logHeight₁ (z : K) / (totalWeight K : ℝ) ≤ Real.log (z.natAbs : ℝ) := by
  have hn (n : ℕ) : logHeight₁ (n : K) ≤ (totalWeight K : ℝ) * Real.log n := by
    simpa using logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  rw [div_le_iff₀' (weight_pos K)]
  cases z with
  | ofNat n => simpa using hn n
  | negSucc n =>
    rw [Int.cast_negSucc, logHeight₁_neg, Int.natAbs_negSucc]
    exact hn (n + 1)

/-- A single explicit coefficient cost works in every number field. -/
theorem ht_integer_bound {ι : Type} [Fintype ι] (A : ι → ℤ) :
    ∃ B : ℝ, ∀ (K : Type) [Field K] [NumberField K], ht (fun i => (A i : K)) ≤ B := by
  refine ⟨∑ i, Real.log ((A i).natAbs : ℝ), ?_⟩
  intro K _ _
  exact (ht_le_sum_scalar _).trans (Finset.sum_le_sum fun i _ =>
    normalized_integer_height_le (K := K) (A i))

end MSPN

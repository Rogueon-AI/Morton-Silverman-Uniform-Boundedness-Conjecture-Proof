import MSPN.Tensor
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Integer tensors for reconstruction on a polynomial chart

Each input coordinate is paired with 1 and repeated r times. For each
monomial the first dⱼ occurrences of coordinate j contribute xⱼ, and
the remaining occurrences contribute 1. Both the index selection and
the integer coefficients are independent of the field of evaluation.
-/

namespace MSPN
open Finset MvPolynomial
noncomputable section

variable {J k r : ℕ}

/-- Select a single tensor entry for the monomial of exponent vector d. -/
def chartIndex (r : ℕ) (d : Fin J →₀ ℕ) (t : Fin r × Fin J) : Fin 2 :=
  if t.1.val < d t.2 then 0 else 1

/-- A simultaneous integer coefficient array for all coordinate polynomials.
The evaluations are restored by `combine_chartTensor` when r bounds the degrees. -/
def chartTensor (r : ℕ) (P : Fin k → MvPolynomial (Fin J) ℤ)
    (t : Fin k × (Fin r × Fin J → Fin 2)) : ℤ :=
  ∑ d ∈ (P t.1).support with chartIndex r d = t.2, (P t.1).coeff d

variable {K : Type} [Field K]

lemma box_chartIndex (x : Fin J → K) (d : Fin J →₀ ℕ) (hd : ∀ j, d j ≤ r) :
    box (fun t : Fin r × Fin J => ![x t.2, 1]) (chartIndex r d) =
      ∏ j, x j ^ d j := by
  unfold box
  rw [Fintype.prod_prod_type_right]
  refine prod_congr rfl fun j _ => ?_
  calc
    _ = ∏ i : Fin r, if i.val < d j then x j else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i.val < d j <;> simp [chartIndex, h]
    _ = _ := by rw [← prod_filter, prod_const, Fin.card_filter_val_lt, min_eq_right (hd j)]

/-- Bounding each individual variable degree suffices, even when the
total degree exceeds the number of repetitions. -/
theorem combine_chartTensor_degreeOf (P : Fin k → MvPolynomial (Fin J) ℤ)
    (hr : ∀ i j, (P i).degreeOf j ≤ r) (x : Fin J → K) :
    combine (fun t => (chartTensor r P t : K)) (fun t => ![x t.2, 1]) =
      fun i => (P i).eval₂ (Int.castRingHom K) x := by
  funext i
  unfold combine
  rw [eval₂_eq']
  refine Eq.trans ?_ ((sum_fiberwise (P i).support (chartIndex r)
    (fun d => Int.castRingHom K ((P i).coeff d) * ∏ j, x j ^ d j)))
  refine sum_congr (by ext; simp) fun u _ => ?_
  simp only [chartTensor, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hm,hu⟩ := mem_filter.mp hd
  rw [← hu, box_chartIndex x d (fun j => (monomial_le_degreeOf j hm).trans (hr i j))]
  rfl

/-- A total degree bound gives one integer tensor for the whole chart. -/
theorem combine_chartTensor (P : Fin k → MvPolynomial (Fin J) ℤ)
    (hr : ∀ i, (P i).totalDegree ≤ r) (x : Fin J → K) :
    combine (fun t => (chartTensor r P t : K)) (fun t => ![x t.2, 1]) =
      fun i => (P i).eval₂ (Int.castRingHom K) x :=
  combine_chartTensor_degreeOf P (fun i j => (degreeOf_le_totalDegree _ j).trans (hr i)) x

/-- In particular both r and the integer tensor can be fixed before
varying the field, including over all number fields of bounded degree. -/
theorem exists_chartTensor (P : Fin k → MvPolynomial (Fin J) ℤ) :
    ∃ (r : ℕ) (A : Fin k × (Fin r × Fin J → Fin 2) → ℤ),
      ∀ (K : Type) [Field K] (x : Fin J → K),
        combine (fun t => (A t : K)) (fun t => ![x t.2, 1]) =
          fun i => (P i).eval₂ (Int.castRingHom K) x := by
  let r := univ.sup fun i => (P i).totalDegree
  refine ⟨r, chartTensor r P, ?_⟩
  intro K _ x
  exact combine_chartTensor P (fun i => le_sup (f := fun j => (P j).totalDegree) (mem_univ i)) x

/-- Independent rescalings of the input pairs produce a *single* scalar
on every output. This holds for any coefficient array of this shape. -/
theorem combine_repeated_smul (A : Fin k × (Fin r × Fin J → Fin 2) → K)
    (v : Fin J → Fin 2 → K) (c : Fin J → K) :
    combine A (fun t => c t.2 • v t.2) =
      (∏ j, c j) ^ r • combine A (fun t => v t.2) := by
  have hp : (∏ t : Fin r × Fin J, c t.2) = (∏ j, c j) ^ r := by
    rw [Fintype.prod_prod_type]
    simp
  funext i
  simp only [combine, box, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, hp, mul_sum]
  exact sum_congr rfl fun u _ => mul_left_comm _ _ _

/-- Evaluating on homogeneous pairs clears the same denominator in
every polynomial, including constant and lower degree outputs. -/
theorem combine_chartTensor_pairs (P : Fin k → MvPolynomial (Fin J) ℤ)
    (hr : ∀ i, (P i).totalDegree ≤ r) (v : Fin J → Fin 2 → K)
    (hv : ∀ j, v j 1 ≠ 0) :
    combine (fun t => (chartTensor r P t : K)) (fun t => v t.2) =
      (∏ j, v j 1) ^ r •
        (fun i => (P i).eval₂ (Int.castRingHom K) (fun j => v j 0 / v j 1)) := by
  let x := fun j => v j 0 / v j 1
  have he (j : Fin J) : v j 1 • ![x j, 1] = v j := by
    funext b
    fin_cases b
    · exact mul_div_cancel₀ (v j 0) (hv j)
    · exact mul_one (v j 1)
  rw [← combine_chartTensor P hr x,
    ← combine_repeated_smul _ (fun j => ![x j, 1]) (fun j => v j 1)]
  simp only [he]

/-- A projective reconstruction identity on the chart induces a tensor
identity with a common nonzero scalar, as used in `reconstruction_bound`. -/
theorem combine_chartTensor_code (P : Fin k → MvPolynomial (Fin J) ℤ)
    (hr : ∀ i, (P i).totalDegree ≤ r) (v : Fin J → Fin 2 → K)
    (hv : ∀ j, v j 1 ≠ 0) {y : Fin k → K} {c : K} (hc : c ≠ 0)
    (h : (fun i => (P i).eval₂ (Int.castRingHom K) (fun j => v j 0 / v j 1)) = c • y) :
    ∃ b : K, b ≠ 0 ∧
      combine (fun t => (chartTensor r P t : K)) (fun t => v t.2) = b • y := by
  refine ⟨(∏ j, v j 1)^r * c, mul_ne_zero (pow_ne_zero _
    (prod_ne_zero_iff.mpr fun j _ => hv j)) hc, ?_⟩
  rw [combine_chartTensor_pairs P hr v hv, h, mul_smul]

end
end MSPN

import MS.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin

/-! Relate the homogeneous bivariate polynomials in `Presented` to the
coefficient convention of the projective-line theorem. -/

namespace MSPN
open Finset MvPolynomial

/-- In a homogeneous polynomial of two variables, the exponent of the
first variable determines the entire exponent vector. -/
lemma binary_degree {d : ℕ} {K : Type} [Field K]
    {p : MvPolynomial (Fin 2) K} (hp : p.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) :
    d = m 0 + m 1 := by
  calc
    d = ∑ i ∈ m.support, m i := hp.degree_eq_sum_deg_support hm
    _ = ∑ i, m i := sum_subset (subset_univ _) fun i _ hi => by
      simpa only [Finsupp.mem_support_iff, not_not] using hi
    _ = _ := Fin.sum_univ_two _

/-- Collect the coefficients over the base field, in increasing powers
of the first variable. The same list works under every field map and at
every input, including the point at infinity. -/
theorem binary_expansion {d : ℕ} {K : Type} [Field K]
    (p : MvPolynomial (Fin 2) K) (hp : p.IsHomogeneous d) :
    ∃ a : ℕ → K, ∀ (L : Type) [Field L] (φ : K →+* L) (v : Fin 2 → L),
      p.eval₂ φ v = MortBasis.comb d (φ ∘ a) (v 0, v 1) := by
  refine ⟨fun i => ∑ m ∈ p.support with m 0 = i, p.coeff m, ?_⟩
  intro L _ φ v
  have h : ∀ m ∈ p.support, m 0 ∈ range (d + 1) := by
    intro m hm
    rw [mem_range, binary_degree hp hm]
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  rw [eval₂_eq', ← sum_fiberwise_of_maps_to (g := fun m : Fin 2 →₀ ℕ => m 0) h,
    MortBasis.comb]
  refine sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, map_sum, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hs, hi⟩ := mem_filter.mp hm
  rw [Fin.prod_univ_two, MortBasis.mono, ← hi, binary_degree hp hs, Nat.add_sub_cancel_left]

end MSPN

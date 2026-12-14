import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogeneous evaluations and scalar extension. -/

namespace MSPN
open MvPolynomial
variable {K L σ : Type*} [Field K] [Field L] {d : ℕ}
  {P : MvPolynomial σ K}

/-- Scaling after an arbitrary homomorphism of coefficient fields. -/
theorem eval₂_homogeneous_smul (hp : P.IsHomogeneous d) (φ : K →+* L)
    (x : σ → L) (a : L) :
    eval₂ φ (a • x) P = a ^ d * eval₂ φ x P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hp.degree_eq_sum_deg_support hm]
  exact mul_left_comm _ _ _

theorem eval_homogeneous_smul (hp : P.IsHomogeneous d) (x : σ → K) (a : K) :
    eval (a • x) P = a ^ d * eval x P :=
  eval₂_homogeneous_smul hp (RingHom.id _) x a

end MSPN

import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
import MS.Polynomial

/-! Specialization of Theorem B. The uniform additive constant absorbs the
fixed cost of the rational field. No field discriminant occurs in it. -/
namespace Morton
open MortPolynomial OAI.NumberTheory.Vojta.Unbounded
noncomputable section

variable {K : Type} [Field K] [NumberField K] {m n D : ℕ}

lemma eval_coeff (Q : MvPolynomial (Fin n) ℚ) (x : Fin n → K) :
    evalRat Q.coeff x = MvPolynomial.aeval x Q := by
  change _ = MvPolynomial.eval₂ (algebraMap ℚ K) x Q
  unfold evalRat MvPolynomial.eval₂
  rfl

lemma degree_coeff (Q : MvPolynomial (Fin n) ℚ) (hh : Q.IsHomogeneous Q.totalDegree) :
    Homogeneous Q.coeff.support Q.totalDegree := by
  apply (homogeneous_iff _).mpr
  intro a ha
  have he : a.degree = Q.totalDegree := by
    by_contra hn
    exact ha (hh.coeff_eq_zero hn)
  simpa only [Finsupp.degree_apply, Finsupp.sum] using he

lemma ratio_bound (hK : Module.finrank ℚ K ≤ D) (a : Fin n → K) :
    Module.finrank ℚ (ratioField ℚ a) ≤ D :=
  le_trans (LinearMap.finrank_le_finrank_of_injective
    (f := (ratioField ℚ a).val.toLinearMap) (ratioField ℚ a).val.injective) hK

/-- Only the two numerical comparisons between the two normalizations of the
height and radical are required on the finite support of the tuple. -/
theorem specialize (abc : SharpHigherAbc) (hD : 1 ≤ D) (hm : 1 ≤ m) :
    ∃ e : ℕ, ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E ≤ D → ∃ Q : Equation E m e,
      ∀ {ν : Type} (M : Places E ℝ ν) (covered : List E → Prop),
      (∀ a : Fin (m+2) → E, (∀ i, a i ≠ 0) → covered (List.ofFn a) →
        M.ht (List.ofFn a) ≤ tupleHeight a ∧ radical a ≤ M.rad (List.ofFn a)) →
      M.Sharp Q covered (charge ℚ E) C := by
  obtain ⟨P,hP,hh,_,hu⟩ := abc (m+1) (by omega) 1 one_pos D hD
  obtain ⟨C,hC⟩ := hu 1 one_pos
  have hne : P.coeff ≠ 0 := by
    intro h
    exact hP (MvPolynomial.ext P 0 fun a => by rw [h, AddMonoidAlgebra.coeff_zero])
  refine ⟨P.totalDegree, C * cost 1 ℚ, ?_⟩
  intro E _ _ hE
  refine ⟨ofRat E P.coeff hne (degree_coeff P hh), ?_⟩
  intro ν M covered hc
  apply sharp_of_tuple
  intro a ha hn hv hcov
  rw [eval_coeff] at hv
  have habc := hC ℚ E a ha hn hv (ratio_bound hE a)
  rw [one_add_one_eq_two] at habc
  obtain ⟨ht,hr⟩ := hc a hn hcov
  exact ht.trans (habc.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_left hr _) two_pos.le) _))

end
end Morton

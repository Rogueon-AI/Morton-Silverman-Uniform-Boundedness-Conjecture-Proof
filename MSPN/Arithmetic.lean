import MSPN.Tensor
import MS.Discriminant

/-! The point field in Section 10. The ambient discriminant need not be small. -/
namespace MSPN
open Height Module
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]

/-- A generator obtained from any two coordinates of a point of bounded height. -/
def RatioBound (X : ℝ) (z : K) : Prop :=
  ∃ (k : ℕ) (v : Fin k → K) (a b : Fin k), v b ≠ 0 ∧ z = v a / v b ∧ ht v ≤ X

theorem ratio_height {X : ℝ} {z : K} (h : RatioBound X z) :
    logHeight₁ z / (finrank ℚ K : ℝ) ≤ X := by
  obtain ⟨k,v,a,b,_,rfl,hv⟩ := h
  rw [logHeight₁_div_eq_logHeight, ← NumberField.totalWeight_eq_finrank]
  refine le_trans ?_ hv
  apply div_le_div_of_nonneg_right _ (weight_pos K).le
  have eq : ![v a, v b] = v ∘ ![a,b] := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  exact logHeight_comp_le _ _

/-- Exact generated field, as opposed to an arbitrary overfield of bounded degree. -/
theorem point_discriminant {D : ℕ} (hD : finrank ℚ K ≤ D)
    (G : Finset K) (E : IntermediateField ℚ K)
    (hE : E = IntermediateField.adjoin ℚ (G : Set K))
    {X : ℝ} (hX : 1 ≤ X) (hG : ∀ z ∈ G, RatioBound X z) :
    Real.log (NumberField.discr E).natAbs ≤ 10 * (D:ℝ)^5 * X := by
  obtain ⟨H,gen,im⟩ := MortGenerators.generators_adjoin G E hE
  have hd : finrank ℚ E ≤ D :=
    (Nat.le_of_dvd Module.finrank_pos (Module.finrank_dvd_finrank_right ℚ E K)).trans hD
  refine MortDiscriminant.log_discriminant hd hX ?_ gen
  intro y hy
  rw [← MortGenerators.normalized_logHeight₁_map E.val.toRingHom y]
  apply ratio_height
  exact hG _ (im.subset ⟨y,hy,rfl⟩)

theorem normalized_point_discriminant {D : ℕ} (hD : finrank ℚ K ≤ D)
    (G : Finset K) (E : IntermediateField ℚ K)
    (hE : E = IntermediateField.adjoin ℚ (G : Set K))
    {X : ℝ} (hX : 1 ≤ X) (hG : ∀ z ∈ G, RatioBound X z) :
    Real.log (NumberField.discr E).natAbs / (finrank ℚ E : ℝ) ≤ 10 * (D:ℝ)^5 * X := by
  have hf : (1:ℝ) ≤ finrank ℚ E := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E))
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hf)]
  exact (point_discriminant hD G E hE hX hG).trans
    (le_mul_of_one_le_right (by have hx := zero_le_one.trans hX; positivity) hf)

/-- The Nullstellensatz identities only need to hold at x. -/
theorem orbit_height_lower {ι : Type} [Fintype ι] {r d : ℕ}
    (A : ι × ι → MvPolynomial ι K) (p : ι → MvPolynomial ι K)
    (ha : ∀ t, (A t).IsHomogeneous r) (x : ι → K)
    (eq : ∀ k, ∑ j, (A (k,j)).eval x * (p j).eval x = (x k)^(r+d)) :
    (d:ℝ) * ht x -
       Real.log (Nat.card ι ^ totalWeight K * max (mulHeightBound A) 1) / totalWeight K
       ≤ ht (fun j => (p j).eval x) := by
  have h := div_le_div_of_nonneg_right (logHeight_eval_ge ha p eq) (weight_pos K).le
  unfold ht
  rw [add_div,neg_div,mul_div_assoc] at h
  rw [sub_eq_add_neg,add_comm]
  exact h

end
end MSPN

import OAI.NumberTheory.Vojta.Unbounded.FieldTerms
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace MortCharge
open NumberField IsDedekindDomain Finset OAI.NumberTheory.Vojta.Unbounded
noncomputable section
open scoped Classical
variable {E : Type} [Field E] [NumberField E]

abbrev PrimeOf (E : Type) [Field E] [NumberField E] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 E)

/-- The different includes the tame contribution even in wild residue characteristic. -/
lemma prime_power (v : PrimeOf E) :
    v.asIdeal ^ (v.asIdeal.ramificationIdx (𝓞 ℚ) - 1) ∣ differentIdeal (𝓞 ℚ) (𝓞 E) := by
  have hp := Ideal.under_ne_bot (𝓞 ℚ) v.ne_bot
  have hm : Ideal.map (algebraMap (𝓞 ℚ) (𝓞 E)) (v.asIdeal.under (𝓞 ℚ)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.mpr hp
  apply pow_sub_one_dvd_differentIdeal_aux (𝓞 ℚ) ℚ E v.asIdeal hp
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hm]
  exact pow_multiplicity_dvd _ _

theorem different_dvd_discr (E : Type) [Field E] [NumberField E] :
    Ideal.absNorm (differentIdeal (𝓞 ℚ) (𝓞 E)) ∣ (discr E).natAbs :=
  ⟨_, natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ (𝓞 ℚ) E (𝓞 E)⟩

lemma different_ne_zero (E : Type) [Field E] [NumberField E] :
    differentIdeal (𝓞 ℚ) (𝓞 E) ≠ 0 := by
  intro h
  have hh := different_dvd_discr E
  rw [h, map_zero, zero_dvd_iff] at hh
  exact (Int.natAbs_pos.mpr (discr_ne_zero E)).ne' hh

theorem norm_product_dvd (T : Finset (PrimeOf E)) :
    (∏ v ∈ T, v.asIdeal.absNorm ^ (v.asIdeal.ramificationIdx (𝓞 ℚ) - 1)) ∣ (discr E).natAbs := by
  have hd : (∏ v ∈ T, v.asIdeal ^ (v.asIdeal.ramificationIdx (𝓞 ℚ) - 1)) ∣
      differentIdeal (𝓞 ℚ) (𝓞 E) := by
    apply Finset.prod_dvd_of_coprime _ (fun v _ => prime_power v)
    intro v hv w hw hne
    exact (Ideal.isCoprime_of_isMaximal
      (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.ne hne)).pow
  have h := (map_dvd Ideal.absNorm hd).trans (different_dvd_discr E)
  simpa only [map_prod, map_pow] using h

def term (v : PrimeOf E) : ℝ :=
  ((v.asIdeal.ramificationIdx (𝓞 ℚ) : ℝ) - 1) * Real.log v.asIdeal.absNorm

lemma sum_le (T : Finset (PrimeOf E)) : ∑ v ∈ T, term v ≤ Real.log |(discr E : ℝ)| := by
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero E)) (norm_product_dvd T)
  have hpos := Nat.pos_of_dvd_of_pos (norm_product_dvd T) (Int.natAbs_pos.mpr (discr_ne_zero E))
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr h)
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_prod, Real.log_prod] at hlog
  · apply le_trans _ hlog
    apply le_of_eq
    apply sum_congr rfl
    intro v hv
    simp only [term, Nat.cast_pow, Real.log_pow,
      Nat.cast_sub (Ideal.ramificationIdx_pos (𝓞 ℚ) v.asIdeal), Nat.cast_one]
  · intro v hv
    exact (Nat.cast_pos.mpr (pow_pos (lt_trans Nat.zero_lt_one
      (NumberField.HeightOneSpectrum.one_lt_absNorm v)) _)).ne'

/-- The relative ramification charge over the rationals is at most the
normalized logarithmic absolute discriminant. -/
theorem charge_le_discriminant (E : Type) [Field E] [NumberField E] :
    charge ℚ E ≤ OAI.NumberTheory.Vojta.normalizedLogDiscriminant E := by
  let hf := Ideal.finite_factors (different_ne_zero E)
  have hs : Function.support (term (E := E)) ⊆ ↑hf.toFinset := by
    intro v hv
    have hn : v.asIdeal.ramificationIdx (𝓞 ℚ) ≠ 1 := by
      intro h
      exact hv (by simp [term, h])
    have hp := v.asIdeal.ramificationIdx_pos (𝓞 ℚ)
    apply hf.mem_toFinset.mpr
    have h := (pow_dvd_pow v.asIdeal
      (by omega : 1 ≤ v.asIdeal.ramificationIdx (𝓞 ℚ) - 1)).trans (prime_power v)
    rwa [pow_one] at h
  unfold charge OAI.NumberTheory.Vojta.normalizedLogDiscriminant
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change (∑ᶠ v : PrimeOf E, term v) ≤ _
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact sum_le _

theorem charge_le_log_abs_discr (E : Type) [Field E] [NumberField E] :
    charge ℚ E ≤ Real.log |(discr E : ℝ)| := by
  apply (charge_le_discriminant E).trans
  unfold OAI.NumberTheory.Vojta.normalizedLogDiscriminant
  apply div_le_self
  · apply Real.log_nonneg
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero E)
  · exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)

end
end MortCharge

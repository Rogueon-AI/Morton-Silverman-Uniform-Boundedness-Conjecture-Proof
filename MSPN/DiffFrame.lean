import MSPN.ValLocal

/-!
# Local unit frames for a differential basis

In each projective line take the integral affine coordinate and translate
by one if necessary. This produces logarithmic coordinates that are units
and accounts for the square of the change of chart.
-/
namespace MSPN.Valuative
open Module OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {T K : Type} [Field K] [CharZero K]

private theorem translate_unit (R : ValuationSubring K) (x : K) (hx : x ∈ R) :
    ∃ u : K, u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R ∧
      KaehlerDifferential.D ℚ K u = KaehlerDifferential.D ℚ K x := by
  let y : R := ⟨x,hx⟩
  have H : ∃ z : R, IsUnit z ∧ KaehlerDifferential.D ℚ K (z : K) =
      KaehlerDifferential.D ℚ K x := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-y) with h|h
    · exact ⟨y,by simpa using h,rfl⟩
    · refine ⟨1 - (-y),h,?_⟩
      change KaehlerDifferential.D ℚ K (1 - -x) = _
      simp
  obtain ⟨z,hz,he⟩ := H
  obtain ⟨w,hw⟩ := hz.exists_left_inv
  have hw' : (w : K) * z = 1 := congrArg Subtype.val hw
  exact ⟨z,(hz.map R.subtype).ne_zero,z.property,by rw [← eq_inv_of_mul_eq_one_left hw']; exact w.property,he⟩

private theorem one_frame (R : ValuationSubring K) (x : K) :
    ∃ (u : K) (p : Fin 2) (c : K), u ≠ 0 ∧ (u ∈ R ∧ u⁻¹ ∈ R) ∧
      ![x,1] p ≠ 0 ∧ c ≠ 0 ∧ dlog ℚ u = c • KaehlerDifferential.D ℚ K x ∧
      (c * (![x,1] p)^2)⁻¹ ∈ R := by
  by_cases hx : x ∈ R
  · obtain ⟨u,hu,hm,hi,hd⟩ := translate_unit R x hx
    refine ⟨u,1,u⁻¹,hu,⟨hm,hi⟩,one_ne_zero,inv_ne_zero hu,?_,?_⟩
    · rw [dlog,hd]
    · simpa using hm
  · have hz : x ≠ 0 := fun h => hx (h.symm ▸ R.zero_mem)
    obtain ⟨u,hu,hm,hi,hd⟩ := translate_unit R x⁻¹ ((R.mem_or_inv_mem x).resolve_left hx)
    refine ⟨u,0,u⁻¹ * (-x⁻¹ ^ 2),hu,⟨hm,hi⟩,hz,?_,?_,?_⟩
    · exact mul_ne_zero (inv_ne_zero hu) (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hz)))
    · rw [dlog,hd,Derivation.leibniz_inv,mul_smul]
    · change (u⁻¹ * (-x⁻¹ ^ 2) * x^2)⁻¹ ∈ R
      rw [mul_assoc,neg_mul,← mul_pow,inv_mul_cancel₀ hz]
      simpa using R.neg_mem u hm

variable [Fintype T] [DecidableEq T]

/-- The product of the chart denominators squared clears the poles
of the reciprocal logarithmic Jacobian at the given valuation. -/
theorem exists_diff_frame (b : Basis T K Ω[K⁄ℚ]) (x : T → K)
    (hb : ∀ t, b t = KaehlerDifferential.D ℚ K (x t)) (R : ValuationSubring K) :
    ∃ (r : Frame b) (choice : T → Fin 2),
      (∀ j, r.f j ∈ R ∧ (r.f j)⁻¹ ∈ R) ∧
      (∏ t, ![x t,1] (choice t)) ≠ 0 ∧
      (r.J b * (∏ t, ![x t,1] (choice t))^2)⁻¹ ∈ R := by
  choose u p c hu hm hp hc hd hi using fun t => one_frame R (x t)
  have he : b.det (fun t => dlog ℚ (u t)) = ∏ t, c t := by
    rw [show (fun t => dlog ℚ (u t)) = (fun t => c t • b t)
      from funext fun t => by rw [hb,hd], AlternatingMap.map_smul_univ,
      b.det_self, smul_eq_mul,mul_one]
  let r : Frame b := ⟨u,hu,he.trans_ne (Finset.prod_ne_zero_iff.mpr (fun t _ => hc t))⟩
  refine ⟨r,p,hm,Finset.prod_ne_zero_iff.mpr (fun t _ => hp t),?_⟩
  have hj : r.J b = ∏ t, c t := he
  rw [hj,← Finset.prod_pow,← Finset.prod_mul_distrib,← Finset.prod_inv_distrib]
  exact prod_mem fun t _ => hi t

end
end MSPN.Valuative

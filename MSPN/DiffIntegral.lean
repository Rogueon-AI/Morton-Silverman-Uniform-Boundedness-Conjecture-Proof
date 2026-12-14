import MSPN.DiffFrame

/-!
# Integral and logarithmic differential frames

Translating integral coordinates by constants preserves their differential
determinant. For units the logarithmic determinant differs by a unit.
-/
namespace MSPN.Valuative
open Module OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {T K : Type} [Field K] [CharZero K]

private theorem unit_translate (R : ValuationSubring K) (x : K) (hx : x ∈ R) :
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

variable [Fintype T] [DecidableEq T] (b : Basis T K Ω[K⁄ℚ]) (R : ValuationSubring K)

theorem integral_frame (x : T → K) (hx : ∀ j, x j ∈ R)
    (h : b.det (fun j => KaehlerDifferential.D ℚ K (x j)) ≠ 0) :
    ∃ r : Frame b, (∀ j, r.f j ∈ R ∧ (r.f j)⁻¹ ∈ R) ∧
      b.det (fun j => KaehlerDifferential.D ℚ K (x j)) / r.J b ∈ R := by
  choose f hn hf hi hd using fun j => unit_translate R (x j) (hx j)
  have he : b.det (fun j => KaehlerDifferential.D ℚ K (x j)) =
      (∏ j, f j) * b.det (fun j => dlog ℚ (f j)) := by
    rw [show (fun j => KaehlerDifferential.D ℚ K (x j)) =
      (fun j => f j • dlog ℚ (f j)) from
      funext fun j => (hd j).symm.trans (self_smul_dlog ℚ (f j)).symm,
      AlternatingMap.map_smul_univ,smul_eq_mul]
  have hj : b.det (fun j => dlog ℚ (f j)) ≠ 0 := fun hz => h (by rw [he,hz,mul_zero])
  let r : Frame b := ⟨f,hn,hj⟩
  refine ⟨r,fun j => ⟨hf j,hi j⟩,?_⟩
  rw [show b.det (fun j => KaehlerDifferential.D ℚ K (x j)) / r.J b = ∏ j, f j
    from (div_eq_iff hj).mpr he]
  exact prod_mem fun j _ => hf j

theorem frame_integral (r : Frame b) (hu : ∀ j, r.f j ∈ R ∧ (r.f j)⁻¹ ∈ R) :
    b.det (fun j => KaehlerDifferential.D ℚ K (r.f j)) ≠ 0 ∧
      r.J b / b.det (fun j => KaehlerDifferential.D ℚ K (r.f j)) ∈ R := by
  have he : r.J b = (∏ j, (r.f j)⁻¹) * b.det (fun j => KaehlerDifferential.D ℚ K (r.f j)) := by
    rw [Frame.J]
    simp only [dlog, AlternatingMap.map_smul_univ, smul_eq_mul]
  have hd : b.det (fun j => KaehlerDifferential.D ℚ K (r.f j)) ≠ 0 := by
    intro hz
    have h : r.J b ≠ 0 := r.jac
    exact h (by rw [he,hz,mul_zero])
  refine ⟨hd,?_⟩
  rw [(div_eq_iff hd).mpr he]
  exact prod_mem fun j _ => (hu j).2

end
end MSPN.Valuative

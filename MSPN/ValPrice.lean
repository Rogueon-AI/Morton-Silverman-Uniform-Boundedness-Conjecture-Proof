import MSPN.ValCertificate

namespace MSPN.Valuative
open Filter Module OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith ArithmeticJacobian
open scoped Classical
noncomputable section
variable {I W : Type} [Finite W] {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter I} {X : I → ℝ} {pool : Set (Ultrafield u F)} {Q r D : ℕ}

/-- Ground-field generators pay a single discriminant cost, regardless of how many
of them occur. Each additional pair in the denominator costs at most X / Q. -/
theorem Certificate.price (v : ∀ i, W → F i)
    (h : Certificate pool (fun j => Ultrafield.mk (u := u) (fun i => v i j)) Q r)
    (hQ : 0 < Q) (hd : ∀ i, finrank ℚ (F i) ≤ D) (hX : Tendsto X u atTop)
    (hp : ∀ z ∈ pool, ∀ᶠ i in u, RatioBound (X i) (Ultrafield.rep z i)) :
    ∃ E : ℝ, ∀ᶠ i in u, ht (v i) ≤
      ((r : ℝ) / Q + 10 * (D:ℝ)^5 + 1) * X i + E := by
  obtain ⟨G,hfin,hsub,d,b,w,c,z,hw,hc,hv,hz,hcov⟩ := h
  have hG := fun y (hy : y ∈ G) => hp y (hsub hy)
  have hge := hX.eventually (eventually_ge_atTop 1)
  obtain ⟨e,he,hr,hh⟩ := Small.exists_eval hge hG
  have : Algebra.EssFiniteType ℚ ↥(Subfield.closure G) := Small.essFiniteType hfin
  have hD (i : I) : finrank ℚ (Small (F i) (X i)) ≤ D :=
    (Nat.le_of_dvd Module.finrank_pos (Module.finrank_dvd_finrank_right ℚ _ _)).trans (hd i)
  obtain ⟨E,hE⟩ := hcov.height_bound hw he ⟨D,hD⟩ hX hh (show (0:ℝ)<1 by norm_num)
  refine ⟨E / Q,?_⟩
  filter_upwards [scaled e hr hc v hv,pair_bound e hr hG z hz,hE,hge] with i hi ha hj hx
  rw [hi,one_mul] at hj
  have hdisc := Small.normalized_discriminant (hd i) hx
  have hdabs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [hdabs] at hj
  have hq : (0:ℝ) < Q := by positivity
  apply le_of_mul_le_mul_left _ hq
  refine hj.trans ((add_le_add (add_le_add ha
    (mul_le_mul_of_nonneg_left (add_le_add hdisc le_rfl) hq.le)) le_rfl).trans ?_)
  apply le_of_eq
  field_simp
  ring

end
end MSPN.Valuative

import MSPN.ValLocal

/-! # A single generator dominates a finite family over a valuation ring -/
namespace MSPN.Valuative

/-- The generating set need not be finite. A largest value among the
given coordinates is already attained or exceeded by some generator. -/
theorem span_dominates {K W : Type} [Field K] [Finite W]
    (R : ValuationSubring K) (s : Set K) (x : W → K) (hn : x ≠ 0)
    (hm : ∀ j, x j ∈ Submodule.span R s) :
    ∃ d ∈ s, d ≠ 0 ∧ ∀ j, x j / d ∈ R := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change x i ≠ 0 at hi
  have hs : s.Nonempty := by
    by_contra h
    have h0 := hm i
    rw [Set.not_nonempty_iff_eq_empty.mp h,Submodule.span_empty,Submodule.mem_bot] at h0
    exact hi h0
  have bound (a : K) (ha : a ∈ Submodule.span R s) :
      ∃ d ∈ s, R.valuation a ≤ R.valuation d := by
    induction ha using Submodule.span_induction with
    | mem a ha => exact ⟨a,ha,le_rfl⟩
    | zero =>
      obtain ⟨d,hd⟩ := hs
      exact ⟨d,hd,(R.valuation_le_iff _ _).mpr ⟨0,by simp⟩⟩
    | add a b _ _ ha hb =>
      obtain ⟨d,hd,hda⟩ := ha
      obtain ⟨e,he,heb⟩ := hb
      rcases le_total (R.valuation d) (R.valuation e) with h|h
      · exact ⟨e,he,(R.valuation.map_add a b).trans (max_le (hda.trans h) heb)⟩
      · exact ⟨d,hd,(R.valuation.map_add a b).trans (max_le hda (heb.trans h))⟩
    | smul r a _ ha =>
      obtain ⟨d,hd,hda⟩ := ha
      exact ⟨d,hd,((R.valuation_le_iff _ _).mpr ⟨r,rfl⟩).trans hda⟩
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := Set.exists_max_image (Set.range x) R.valuation
    (Set.finite_range x) ⟨_,Set.mem_range_self i⟩
  obtain ⟨d,hd,hdk⟩ := bound _ (hm k)
  have h (j : W) : ∃ r : R, (r : K) * d = x j :=
    (R.valuation_le_iff _ _).mp ((hk _ (Set.mem_range_self j)).trans hdk)
  have hne : d ≠ 0 := by
    obtain ⟨r,hr⟩ := h i
    exact fun hz => hi (hr.symm.trans (by rw [hz,mul_zero]))
  refine ⟨d,hd,hne,?_⟩
  intro j
  obtain ⟨r,hr⟩ := h j
  rw [← hr,mul_div_cancel_right₀ _ hne]
  exact r.property

end MSPN.Valuative

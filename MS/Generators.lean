import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace MortGenerators

open NumberField Height OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Absolute logarithmic height of a scalar is unchanged by a number field embedding. -/
theorem normalized_logHeight₁_map {L : Type} [Field L] [NumberField L]
    (i : K →+* L) (x : K) :
    logHeight₁ (i x) / Module.finrank ℚ L = logHeight₁ x / Module.finrank ℚ K := by
  have he : i ∘ ![x, 1] = ![i x, 1] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← he]
  exact Place.normalized_logHeight_comp i (Set.finite_range _)

/-- The original generators, viewed inside the field they generate, still generate it.
The image identity records the full correspondence, including the empty family. -/
theorem generators_adjoin (G : Finset K) (E : IntermediateField ℚ K)
    (hE : E = IntermediateField.adjoin ℚ (G : Set K)) :
    ∃ H : Finset E, IntermediateField.adjoin ℚ (H : Set E) = ⊤ ∧
      Subtype.val '' (H : Set E) = (G : Set K) := by
  have hm (x : K) (hx : x ∈ G) : x ∈ E := by
    rw [hE]
    exact IntermediateField.subset_adjoin ℚ (G : Set K) hx
  let incl : G → E := fun x => ⟨x.val, hm x.val x.property⟩
  let H := G.attach.image incl
  have hi : Subtype.val '' (H : Set E) = (G : Set K) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
      exact z.property
    · intro hx
      let z : G := ⟨x, hx⟩
      exact ⟨incl z, Finset.mem_image.mpr ⟨z, Finset.mem_attach G z, rfl⟩, rfl⟩
  refine ⟨H, ?_, hi⟩
  apply IntermediateField.lift_injective E
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, hi]
  exact hE.symm

/-- Descend a finite set to its field of definition without changing its height budget. -/
theorem exists_generated_field (G : Finset K) {X : ℝ}
    (hG : ∀ x ∈ G, logHeight₁ x / Module.finrank ℚ K ≤ X) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E),
      (∀ x ∈ G, x ∈ E) ∧ Module.finrank ℚ E ≤ Module.finrank ℚ K ∧
      ∃ H : Finset E, IntermediateField.adjoin ℚ (H : Set E) = ⊤ ∧
        (∀ y ∈ H, (y : K) ∈ G) ∧
        (∀ y ∈ H, logHeight₁ y / Module.finrank ℚ E ≤ X) := by
  let E := IntermediateField.adjoin ℚ (G : Set K)
  obtain ⟨H, htop, hi⟩ := generators_adjoin G E rfl
  have hm (y : E) (hy : y ∈ H) : (y : K) ∈ G :=
    hi.subset ⟨y, hy, rfl⟩
  refine ⟨E, inferInstance, fun _ hx => IntermediateField.subset_adjoin ℚ (G : Set K) hx,
    Nat.le_of_dvd Module.finrank_pos (Module.finrank_dvd_finrank_right ℚ E K),
    H, htop, hm, ?_⟩
  intro y hy
  rw [← normalized_logHeight₁_map E.val.toRingHom y]
  exact hG _ (hm y hy)

end MortGenerators

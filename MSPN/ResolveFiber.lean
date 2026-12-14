import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus

/-!
# Resolution preserving a prescribed generic fiber

Resolve the complement of a smooth open of a projective scheme. Whenever
this open comes from the base, the original geometric generic fiber still
represents the fiber of the resolution, with its scheme structure.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {X B Z : Scheme.{0}} [IsIntegral X] [IsIntegral B]

theorem resolve_on_open (π : X ⟶ Sp ℚ) [IsProjective π] (V : X.Opens)
    (hne : (V : Set X).Nonempty) (hs : Smooth (V.ι ≫ π)) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X),
      Resolves π (V : Set X)ᶜ f ∧ IsIso (f ∣_ V) := by
  have := IsProjective.isProper π
  have hD := V.isOpen.isClosed_compl
  have hne' : (V : Set X)ᶜ ≠ Set.univ := Set.nonempty_compl.mp (by
    rw [compl_compl]
    exact hne)
  obtain ⟨Y,f,hf,hi⟩ := exists_resolves_projective π hD hne'
  have hv : V.ι ⁻¹ᵁ π.smoothLocus = ⊤ := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top_iff]
    exact hs
  refine ⟨Y,f,hf,isIso_restrict_iff.mpr ?_⟩
  apply le_trans _ (isIso_restrict_iff.mp hi)
  intro x hx
  refine ⟨?_,not_not.mpr hx⟩
  change (⟨x,hx⟩ : V) ∈ V.ι ⁻¹ᵁ π.smoothLocus
  rw [hv]
  exact trivial

variable (π : X ⟶ Sp ℚ) [IsProjective π] (p : X ⟶ B) [IsDominant p]
  (U : B.Opens) (hne : (U : Set B).Nonempty) (hs : Smooth ((p ⁻¹ᵁ U).ι ≫ π))
  {K : Type} [Field K] {i : Z ⟶ X} {r : Z ⟶ Sp K} {w : Sp K ⟶ B}
  (generic : ∀ t, w t = genericPoint B) (sq : IsPullback i r p w)
include hne hs generic sq

theorem resolve_fiber_open :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (l : Z ⟶ Y),
      Resolves π (p ⁻¹' (U : Set B)ᶜ) f ∧ IsIso (f ∣_ (p ⁻¹ᵁ U)) ∧
      l ≫ f = i ∧ IsPullback l r (f ≫ p) w := by
  have hn : ((p ⁻¹ᵁ U) : Set X).Nonempty := p.denseRange.exists_mem_open U.isOpen hne
  obtain ⟨Y,f,hf,hi⟩ := resolve_on_open π _ hn hs
  have hu : genericPoint B ∈ U := by
    obtain ⟨b,hb⟩ := hne
    exact (genericPoint_specializes b).mem_open U.isOpen hb
  have hr : Set.range i ⊆ isoLocus f := by
    rintro _ ⟨z,rfl⟩
    apply isIso_restrict_iff.mp hi
    change p (i z) ∈ U
    rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,generic]
    exact hu
  obtain ⟨l,hl⟩ := exists_isPullback_lift_of_range_subset_isoLocus i hr
  refine ⟨Y,f,l,hf,hi,hl.w.trans (Category.id_comp _),?_⟩
  simpa only [Category.id_comp] using hl.paste_vert sq

theorem resolve_fiber :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (l : Z ⟶ Y),
      Resolves π (p ⁻¹' (U : Set B)ᶜ) f ∧
      l ≫ f = i ∧ IsPullback l r (f ≫ p) w := by
  obtain ⟨Y,f,l,hf,_,he,h⟩ := resolve_fiber_open π p U hne hs generic sq
  exact ⟨Y,f,l,hf,he,h⟩

end
end MSPN

import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The closure of an integral family over an open base

The closure is taken inside the given ambient scheme by the
scheme-theoretic image of the open immersion. Its kernel ideal can
also be computed using the generic point, avoiding a quasi-compactness
condition on the chosen open.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {X B Y Z S : Scheme.{0}}

/-- The scheme-theoretic image of an integral scheme is integral even
when the map to the target has no quasi-compactness hypothesis. -/
theorem integral_image_of_generic (t : X ⟶ Y) [IsIntegral X] :
    IsIntegral t.image := by
  have := IsSchemeTheoreticallyDominant.of_isDominant X.ptFn.hom
  have hk : (X.ptFn.hom ≫ t).ker = t.ker := by
    rw [Scheme.Hom.ker_comp,X.ptFn.hom.ker_eq_bot,Scheme.IdealSheafData.map_bot]
  have : QuasiCompact (X.ptFn.hom ≫ t) := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  change IsIntegral t.ker.subscheme
  rw [← hk]
  exact isIntegral_image _

/-- No new points or scheme structure are introduced on the original open. -/
theorem iso_image_over_open (V : X.Opens) : IsIso (V.ι.imageι ∣_ V) := by
  have h := isPullback_morphismRestrict V.ι.imageι V
  obtain ⟨s,hs,_⟩ := h.exists_lift (𝟙 _) V.ι.toImage
    (by rw [Category.id_comp, Scheme.Hom.toImage_imageι])
  have := h.mono_fst_of_mono
  refine ⟨s,?_,hs⟩
  rw [← cancel_mono (V.ι.imageι ∣_ V),Category.assoc,hs,Category.comp_id,Category.id_comp]

theorem main_closure (p : X ⟶ B) (U : B.Opens)
    (h : IsIntegral (p ⁻¹ᵁ U).toScheme) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion f ∧
      IsIso (f ∣_ (p ⁻¹ᵁ U)) :=
  ⟨_,(p ⁻¹ᵁ U).ι.imageι,integral_image_of_generic _,inferInstance,iso_image_over_open _⟩

theorem projective_main_closure (p : X ⟶ B) [IsProjective p] (U : B.Opens)
    (h : IsIntegral (p ⁻¹ᵁ U).toScheme) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion f ∧
      IsIso (f ∣_ (p ⁻¹ᵁ U)) ∧ IsProjective (f ≫ p) := by
  obtain ⟨Y,f,hy,hf,hi⟩ := main_closure p U h
  exact ⟨Y,f,hy,hf,hi,IsProjective.comp_isClosedImmersion _ _⟩

theorem lift_main_fiber {p : X ⟶ B} {U : B.Opens} {f : Y ⟶ X}
    (hi : IsIso (f ∣_ (p ⁻¹ᵁ U))) {T : Scheme.{0}}
    {w : T ⟶ B} (hw : Set.range w ⊆ (U : Set B))
    {i : Z ⟶ X} {r : Z ⟶ T} (sq : IsPullback i r p w) :
    ∃ l : Z ⟶ Y, l ≫ f = i ∧ IsPullback l r (f ≫ p) w := by
  have hr : Set.range i ⊆ isoLocus f := by
    rintro _ ⟨z,rfl⟩
    apply isIso_restrict_iff.mp hi
    change p (i z) ∈ U
    rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply]
    exact hw (Set.mem_range_self _)
  obtain ⟨l,hl⟩ := exists_isPullback_lift_of_range_subset_isoLocus i hr
  refine ⟨l,hl.w.trans (Category.id_comp _),?_⟩
  simpa only [Category.id_comp] using hl.paste_vert sq

theorem smooth_main_restrict {p : X ⟶ B} {U : B.Opens} {f : Y ⟶ X}
    (hi : IsIso (f ∣_ (p ⁻¹ᵁ U))) (hs : Smooth (p ∣_ U)) :
    Smooth ((f ≫ p) ∣_ U) := by
  rw [morphismRestrict_comp]
  exact inferInstanceAs (Smooth ((f ∣_ p ⁻¹ᵁ U) ≫ (p ∣_ U)))

theorem smooth_main {p : X ⟶ B} {U : B.Opens} {f : Y ⟶ X}
    (hi : IsIso (f ∣_ (p ⁻¹ᵁ U))) (hs : Smooth (p ∣_ U))
    {b : B ⟶ S} (hb : Smooth (U.ι ≫ b)) :
    Smooth (((f ≫ p) ⁻¹ᵁ U).ι ≫ (f ≫ p) ≫ b) := by
  have := smooth_main_restrict hi hs
  rw [← Category.assoc,← morphismRestrict_ι,Category.assoc]
  infer_instance

end
end MSPN

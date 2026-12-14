import MSPN.SpreadIso

/-!
# Spreading generic monicity to a nonempty open

On the test scheme, a monomorphism over the scheme-theoretic image
recovers the entire function field by tensor descent. The function-field
map of the intervening dominant morphism is injective, so recovery
descends to the proper model.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry

variable {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z]

/-- A dominant test morphism with monic composite forces birationality
onto the image. The test morphism may be of infinite type. -/
theorem birat_image_of_dominant_mono (i : Z ⟶ X) [IsDominant i]
    (h : X ⟶ Y) [IsProper h] [Mono (i ≫ h)] : Birat h.toImage := by
  have := isIntegral_image h
  have : IsProper (h.toImage ≫ h.imageι) := by rw [h.toImage_imageι]; infer_instance
  have := IsProper.of_comp h.toImage h.imageι
  have : Mono ((i ≫ h.toImage) ≫ h.imageι) := by
    rw [Category.assoc,h.toImage_imageι]
    infer_instance
  have := mono_of_mono (i ≫ h.toImage) h.imageι
  apply birat_iff_bijective_mapFn.mpr
  refine ⟨h.toImage.mapFn.injective,fun x => ?_⟩
  obtain ⟨a,ha⟩ := surjective_mapFn_of_mono (i ≫ h.toImage) (i.mapFn x)
  rw [Scheme.Hom.mapFn_comp,RingHom.comp_apply] at ha
  exact ⟨a,i.mapFn.injective ha⟩

/-- The only condition on the test map itself is dominance. -/
theorem mono_spread_of_dominant (i : Z ⟶ X) [IsDominant i]
    (h : X ⟶ Y) [IsProper h] (W : Z.Opens) (hw : (W : Set Z).Nonempty)
    [Mono (W.ι ≫ i ≫ h)] :
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ Mono (U.ι ≫ h) := by
  have : Nonempty W := hw.to_subtype
  have := isIntegral_of_isOpenImmersion W.ι
  have := Opens.isDominant_ι (W.isOpen.dense hw)
  have : Mono ((W.ι ≫ i) ≫ h) := by rw [Category.assoc]; infer_instance
  have hb := birat_image_of_dominant_mono (W.ι ≫ i) h
  have : IsProper (h.toImage ≫ h.imageι) := by rw [h.toImage_imageι]; infer_instance
  have := IsProper.of_comp h.toImage h.imageι
  refine ⟨h.toImage ⁻¹ᵁ isoLocus h.toImage,hb.dense_preimage_isoLocus.nonempty,?_⟩
  have hm : Mono ((h.toImage ⁻¹ᵁ isoLocus h.toImage).ι ≫ h.toImage ≫ h.imageι) := by
    rw [← Category.assoc,← morphismRestrict_ι, Category.assoc]
    infer_instance
  rwa [h.toImage_imageι] at hm

/-- Specialization for a test map inducing an isomorphism of function fields. -/
theorem mono_spread (i : Z ⟶ X) [Mono i] [IsDominant i]
    (_hi : Function.Surjective i.mapFn) (h : X ⟶ Y) [IsProper h]
    (W : Z.Opens) (hw : (W : Set Z).Nonempty) [Mono (W.ι ≫ i ≫ h)] :
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ Mono (U.ι ≫ h) :=
  mono_spread_of_dominant i h W hw

end MSPN

import MSPN.MainClosure

/-!
# Closing a graph over a dense open

The first projection is projective and unchanged over the chosen open.
The second projection extends the given morphism to projective space.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {X Y : Scheme.{0}}

/-- The generic point detects density in the image, even for an open
that is not quasi-compact. -/
theorem dominant_image_of_integral [IsIntegral X] (m : X ⟶ Y) :
    IsDominant m.toImage := by
  have := IsSchemeTheoreticallyDominant.of_isDominant X.ptFn.hom
  have : QuasiCompact (X.ptFn.hom ≫ m.toImage) :=
    ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  exact IsDominant.of_comp X.ptFn.hom m.toImage

theorem graph_extension [IsIntegral X] {ι : Type} [Finite ι] (U : X.Opens)
    (hne : (U : Set X).Nonempty) (g : U.toScheme ⟶ PSpace ι) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (t : Y ⟶ PSpace ι),
      IsIntegral Y ∧ IsProjective f ∧ IsIso (f ∣_ U) ∧
      (f ⁻¹ᵁ U).ι ≫ t = (f ∣_ U) ≫ g := by
  have : Nonempty U := hne.to_subtype
  let m := prod.lift U.ι g
  let f : m.image ⟶ X := m.imageι ≫ prod.fst
  let t : m.image ⟶ PSpace ι := m.imageι ≫ prod.snd
  have hs := integral_image_of_generic m
  have hd := dominant_image_of_integral m
  have hf : IsProjective f := by
    refine ⟨ι,inferInstance,t,?_⟩
    have he : prod.lift f t = m.imageι := prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)
    rw [he]
    infer_instance
  have := IsProjective.isProper f
  have h₁ : m.toImage ≫ f = U.ι := by
    rw [show f = m.imageι ≫ prod.fst from rfl,← Category.assoc,m.toImage_imageι]
    exact prod.lift_fst ..
  have h₂ : m.toImage ≫ t = g := by
    rw [show t = m.imageι ≫ prod.snd from rfl,← Category.assoc,m.toImage_imageι]
    exact prod.lift_snd ..
  have hi : IsIso (f ∣_ U) := by
    apply isIso_restrict_iff.mpr
    have h := range_subset_isoLocus_of_dominant_section h₁
    rw [Scheme.Opens.range_ι] at h
    exact h
  obtain ⟨u,hu,hq⟩ := (isPullback_of_dominant_section h₁).exists_lift _ _
    (morphismRestrict_ι f U).symm
  rw [Category.comp_id] at hq
  refine ⟨_,f,t,hs,hf,hi,?_⟩
  rw [← hu,Category.assoc,h₂,hq]

end
end MSPN

import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The scheme-theoretic image after a birational modification

A schematically dominant precomposition leaves the kernel ideal unchanged.
The resulting isomorphism of images intertwines the two maps to the image.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {X Y T : Scheme.{0}}

private theorem subscheme_iso {I J : T.IdealSheafData} (h : I = J) :
    ∃ e : I.subscheme ≅ J.subscheme, e.hom ≫ J.subschemeι = I.subschemeι := by
  subst J
  exact ⟨Iso.refl _,Category.id_comp _⟩

theorem image_iso_of_dominant (f : Y ⟶ X) (g : X ⟶ T)
    [IsSchemeTheoreticallyDominant f] :
    ∃ e : g.image ≅ (f ≫ g).image,
      e.hom ≫ (f ≫ g).imageι = g.imageι ∧
      (f ≫ g).toImage = (f ≫ g.toImage) ≫ e.hom := by
  have h : g.ker = (f ≫ g).ker := by
    rw [Scheme.Hom.ker_comp,f.ker_eq_bot,Scheme.IdealSheafData.map_bot]
  obtain ⟨e,he⟩ := subscheme_iso h
  change e.hom ≫ (f ≫ g).imageι = g.imageι at he
  refine ⟨e,he,?_⟩
  rw [← cancel_mono (f ≫ g).imageι,Scheme.Hom.toImage_imageι,
    Category.assoc,he,Category.assoc,Scheme.Hom.toImage_imageι]

theorem birat_image_comp_of_reduced [AlgebraicGeometry.IsReduced X]
    {f : Y ⟶ X} {g : X ⟶ T}
    (hf : Birat f) (hg : Birat g.toImage) : Birat (f ≫ g).toImage := by
  have := hf.isDominant
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  obtain ⟨e,_,he⟩ := image_iso_of_dominant f g
  rw [he]
  exact (hf.comp hg).comp (.of_isIso e.hom)

theorem birat_image_comp [IsIntegral X] [IsIntegral Y]
    {f : Y ⟶ X} {g : X ⟶ T} [QuasiCompact f] [QuasiCompact g]
    (hf : Birat f) (hg : Birat g.toImage) : Birat (f ≫ g).toImage :=
  birat_image_comp_of_reduced hf hg

end
end MSPN

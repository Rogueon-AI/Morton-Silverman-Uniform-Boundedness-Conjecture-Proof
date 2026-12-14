import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Dominant morphisms monic on a nonempty open

Apply cancellation to the two maps from the tensor square of the source
function field over the target function field. Faithful flatness over a
field then identifies the two function fields.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
noncomputable section

namespace TupleBirat

theorem field_surj {K L : Type} [Field K] [Field L] (i : K →+* L)
    (cancel : ∀ {A : Type} [CommRing A] (a b : L →+* A), a.comp i = b.comp i → a = b) :
    Function.Surjective i := by
  let := i.toAlgebra
  let a : L →+* L ⊗[K] L := Algebra.TensorProduct.includeLeftRingHom
  let b : L →+* L ⊗[K] L := Algebra.TensorProduct.includeRight.toRingHom
  have e : a = b := cancel a b Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  intro x
  change x ∈ Set.range (algebraMap K L)
  rw [← (Algebra.IsEffective.of_faithfullyFlat K L).eqLocus_includeLeft_includeRight]
  exact RingHom.congr_fun e x

variable {X Y : Scheme.{0}} [IsIntegral X]

theorem birat_mono [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    [LocallyOfFiniteType f] [IsSeparated f] [Mono f] : Birat f := by
  apply birat_iff_bijective_mapFn.mpr
  refine ⟨f.mapFn.injective,field_surj f.mapFn ?_⟩
  intro A inst a b h
  apply X.ptFn_map_injective
  apply Scheme.pt.ext
  rw [← cancel_mono f]
  change (f.pt (X.ptFn.map a)).hom = (f.pt (X.ptFn.map b)).hom
  rw [Scheme.pt.pt_map, Scheme.pt.pt_map, f.pt_ptFn, Scheme.pt.map_map,
    Scheme.pt.map_map,h]

theorem birat_open_mono [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    [LocallyOfFiniteType f] [IsSeparated f] (V : X.Opens) (hv : (V : Set X).Nonempty)
    [Mono (V.ι ≫ f)] : Birat f := by
  have : Nonempty V := hv.to_subtype
  have := isIntegral_of_isOpenImmersion V.ι
  have := Opens.isDominant_ι (V.isOpen.dense hv)
  exact (Birat.of_isOpenImmersion V.ι).cancel_left (birat_mono (V.ι ≫ f))

theorem birat_image (f : X ⟶ Y) [IsProper f] (V : X.Opens)
    (hv : (V : Set X).Nonempty) [Mono (V.ι ≫ f)] : Birat f.toImage := by
  have := isIntegral_image f
  have : IsProper (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have := IsProper.of_comp f.toImage f.imageι
  have : Mono ((V.ι ≫ f.toImage) ≫ f.imageι) := by
    rw [Category.assoc,f.toImage_imageι]
    infer_instance
  have := mono_of_mono (V.ι ≫ f.toImage) f.imageι
  exact birat_open_mono f.toImage V hv

end TupleBirat
end
end MSPN

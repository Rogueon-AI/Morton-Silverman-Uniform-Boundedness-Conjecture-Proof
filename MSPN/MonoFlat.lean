import OAI.NumberTheory.Transcendence.Geo.Point.Local
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-! # Flat monomorphisms induce isomorphisms of local rings -/
namespace MSPN
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

/-- A flat local epimorphism is faithfully flat. The two maps to its
tensor square coincide by epimorphy, so descent supplies surjectivity. -/
theorem bijective_flat_local_epi {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (flat : f.Flat)
    (cancel : ∀ {A : Type} [CommRing A] (a b : S →+* A), a.comp f = b.comp f → a = b) :
    Function.Bijective f := by
  let := f.toAlgebra
  have : Module.Flat R S := flat
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom f)
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨FaithfulSMul.algebraMap_injective R S,?_⟩
  let a : S →+* S ⊗[R] S := Algebra.TensorProduct.includeLeftRingHom
  let b : S →+* S ⊗[R] S := Algebra.TensorProduct.includeRight.toRingHom
  have e : a = b := cancel a b Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  intro s
  change s ∈ Set.range (algebraMap R S)
  rw [← (Algebra.IsEffective.of_faithfullyFlat R S).eqLocus_includeLeft_includeRight]
  exact RingHom.congr_fun e s

variable {Z X : Scheme.{0}}

/-- Only flatness at the chosen source point is needed. -/
theorem bijective_mapOs_of_mono_flat_at (i : Z ⟶ X) [Mono i] (z : Z)
    (flat : (i.mapOs z).Flat) : Function.Bijective (i.mapOs z) := by
  apply bijective_flat_local_epi _ flat
  intro A inst a b he
  apply Scheme.ptOs_map_injective z
  apply Scheme.pt.ext
  rw [← cancel_mono i]
  change (i.pt ((Z.ptOs z).map a)).hom = (i.pt ((Z.ptOs z).map b)).hom
  rw [Scheme.pt.pt_map, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map,
    Scheme.pt.map_map, he]

/-- No finite presentation assumption is needed for the stalk statement. -/
theorem bijective_mapOs_of_mono_flat (i : Z ⟶ X) [Mono i] [Flat i] (z : Z) :
    Function.Bijective (i.mapOs z) :=
  bijective_mapOs_of_mono_flat_at i z (Flat.stalkMap i z)

end MSPN

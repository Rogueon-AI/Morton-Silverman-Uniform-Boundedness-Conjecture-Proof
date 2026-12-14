import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.Flat

/-!
# Descent of regular local rings

Bound projective dimension by descending a finite free presentation one
syzygy at a time. In degree zero descend flatness and use finite freeness
over a local ring. Apply the resulting bound to the residue field.
-/
namespace MSPN
open Module IsLocalRing
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]

/-- The projective dimension bound for a finite module descends under
faithfully flat extension of the Noetherian local base. -/
theorem pdLE_of_faithfullyFlat [IsLocalRing R] [IsNoetherianRing R]
    [Algebra R S] [FaithfullyFlat R S] {M : Type} [AddCommGroup M]
    [Module R M] [Module.Finite R M] {n : ℕ}
    (h : PdLE S (S ⊗[R] M) n) : PdLE R M n := by
  induction n generalizing M with
  | zero =>
    have := pdLE_zero.mp h
    have := Flat.of_flat_tensorProduct R M S
    exact pdLE_zero_iff_free.mpr free_of_flat_of_isLocalRing
  | succ n ih =>
    obtain ⟨P,_,_,_,_,g,hg⟩ := exists_finite_presentation R M
    apply (pdLE_ker g hg n).mpr
    apply ih
    exact (pdLE_shift ((LinearMap.ker g).subtype.baseChange S) (g.baseChange S)
      (Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
      (Flat.lTensor_exact S g.exact_subtype_ker_map)
      (LinearMap.lTensor_surjective S hg) n).mp h

/-- Regularity descends along a flat local ring homomorphism. -/
theorem regular_of_flat_local [IsLocalRing R] [IsNoetherianRing R]
    [IsRegularLocalRing S] (f : R →+* S) [IsLocalHom f] (hf : f.Flat) :
    IsRegularLocalRing R := by
  let := f.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom f)
  have : Flat R S := hf
  have : FaithfullyFlat R S := FaithfullyFlat.of_flat_of_isLocalHom
  exact IsRegularLocalRing.of_pdLE_residue
    (pdLE_of_faithfullyFlat (S := S) pdLE_of_regularLocal)

end MSPN

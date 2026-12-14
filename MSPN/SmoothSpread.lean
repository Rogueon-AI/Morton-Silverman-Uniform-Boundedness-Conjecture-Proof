import MSPN.GenericFlat
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# A smooth common open from a smooth geometric generic fiber

Regularity descends along the flat local maps into the geometric fiber.
The generic fiber is therefore contained in the smooth locus. Properness
allows the whole nonsmooth locus to be discarded on the base.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
noncomputable section

variable {B X Z : Scheme.{0}} [IsIntegral B] {K : Type} [Field K]

theorem smooth_spread
    (reg : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing S] (f : R →+* S) [IsLocalHom f],
      f.Flat → IsRegularLocalRing R)
    (b : B ⟶ Sp ℚ) [IsProjective b] (p : X ⟶ B) [IsProjective p]
    {i : Z ⟶ X} {r : Z ⟶ Sp K} [Smooth r] {w : Sp K ⟶ B}
    (generic : ∀ t, w t = genericPoint B) (sq : IsPullback i r p w) :
    ∃ U : B.Opens, genericPoint B ∈ U ∧ Smooth (p ∣_ U) ∧ Smooth (U.ι ≫ b) := by
  have := IsProjective.isProper b
  have := IsProjective.isProper p
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have regular (x : X) (hx : p x = genericPoint B) : IsRegularLocalRing (X.Os x) := by
    let t : PrimeSpectrum K := ⊥
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq x t
      (hx.trans (generic t).symm)
    have hs := sq.localizedPushout_mapOs' z x (r z) (genericPoint B) hz rfl hx (generic _)
    have := r.isRegularLocalRing z
    exact reg (i.mapOs' z x hz) (flat_localized_pushout hs
      (RingHom.Flat.of_isField (Field.toIsField B.functionField) _))
  have good (x : X) (hx : p x = genericPoint B) : x ∈ p.smoothLocus := by
    have hfield : IsField (B.Os (p x)) := by rw [hx]; exact Field.toIsField B.functionField
    let := hfield.toField
    let := (b.pt (B.ptOs (p x))).toRingHom.toAlgebra
    have := charZero_of_injective_algebraMap (algebraMap ℚ (B.Os (p x))).injective
    have := regular x hx
    have hm : p.SmoothAt x := ⟨p.fpAt x,.of_regular (p.fpAt x).essFiniteType⟩
    exact Scheme.Hom.mem_smoothLocus.mpr hm.formal
  let bad := (p.smoothLocus : Set X)ᶜ
  let V : B.Opens := ⟨(p '' bad)ᶜ,(p.isClosedMap _ p.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩
  let U := V ⊓ b.smoothLocus
  have hu : genericPoint B ∈ V := by
    rintro ⟨x,hx,he⟩
    exact hx (good x he)
  refine ⟨U,⟨hu,b.genericPoint_mem_smoothLocus_of_perfectField⟩,?_,?_⟩
  · apply Scheme.Hom.smooth_iff_forall_smoothAt.mpr
    intro y
    apply Scheme.Hom.SmoothAt.baseChange (isPullback_morphismRestrict p U).flip
    refine ⟨p.fpAt _,Scheme.Hom.mem_smoothLocus.mp ?_⟩
    by_contra h
    exact y.property.1 ⟨y.val,h,rfl⟩
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun y _ => y.property.2

end
end MSPN

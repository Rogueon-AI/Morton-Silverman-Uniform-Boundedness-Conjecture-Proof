import MSPN.SheafCuts
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Restriction at a Cartier cut

The two maps in a twisted restriction sequence can be checked in local frames.
Injectivity comes from regularity of the equation. The cokernel is its quotient.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
noncomputable section

variable {X : Scheme.{0}} {M N P : X.Modules}

instance underlying_faithful (X : Scheme.{0}) : (underlying X).Faithful :=
  inferInstanceAs (SheafOfModules.toSheaf.{0} X.ringCatSheaf).Faithful

abbrev stalkArrow (f : M ⟶ N) (x : X) : M.presheaf.stalk x ⟶ N.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map f.mapPresheaf

theorem hom_zero_of_stalks (f : M ⟶ N) (h : ∀ x, stalkArrow f x = 0) : f = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext t
  change f.app U t = 0
  apply TopCat.Presheaf.section_ext ((underlying X).obj N) U
  intro x hx
  change N.presheaf.germ U x hx (f.mapPresheaf.app (op U) t) = N.presheaf.germ U x hx 0
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply, map_zero]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (h x)) _

theorem shortExact_of_stalks (f : M ⟶ N) (g : N ⟶ P)
    (hi : ∀ x, Function.Injective (stalkArrow f x))
    (he : ∀ x, Function.Exact (stalkArrow f x) (stalkArrow g x))
    (hs : ∀ x, Function.Surjective (stalkArrow g x)) :
    ∃ hz : f ≫ g = 0, (ShortComplex.mk f g hz).ShortExact := by
  have hz : f ≫ g = 0 := by
    apply hom_zero_of_stalks
    intro x
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (f.mapPresheaf ≫ g.mapPresheaf) = 0
    rw [Functor.map_comp]
    ext t
    exact (he x _).mpr ⟨t, rfl⟩
  refine ⟨hz, ShortExact.reflects_shortExact_of_faithful (underlying X) ?_⟩
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
    intro x
    exact (ShortComplex.ab_exact_iff_function_exact _).mpr (he x)
  · apply (TopCat.Presheaf.mono_iff_stalk_mono _).mpr
    intro x
    exact (AddCommGrpCat.mono_iff_injective _).mpr (hi x)
  · apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr hs

theorem stalkArrow_germ (f : M ⟶ N) {x : X} {U : X.Opens}
    (hx : x ∈ U) (s : Γ(M,U)) :
    stalkArrow f x (germ M s x hx) = germ N (f.app U s) x hx :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.mapPresheaf s

theorem stalkArrow_smul (f : M ⟶ N) (x : X) (r : O x) (v : stalk M x) :
    stalkArrow f x (r • v) = r • (stalkArrow f x v : stalk N x) := by
  obtain ⟨U,hx,s,rfl⟩ := M.presheaf.exists_germ_eq v
  obtain ⟨V,i,hy,t,rfl⟩ := X.presheaf.exists_le_germ_eq r hx
  rw [← M.presheaf.germ_res_apply (homOfLE i) x hy s]
  generalize M.presheaf.map _ s = z
  change stalkArrow f x (X.presheaf.germ V x hy t • germ M z x hy) =
    X.presheaf.germ V x hy t • (stalkArrow f x (germ M z x hy) : stalk N x)
  have aux (L : X.Modules) (w : Γ(L,V)) :
      X.presheaf.germ V x hy t • germ L w x hy = germ L (t • w) x hy :=
    (PresheafOfModules.germ_smul (presheaf L) x V hy t w).symm
  rw [aux,stalkArrow_germ,stalkArrow_germ,aux,f.app_smul]

variable {Z : Scheme.{0}} (i : Z ⟶ X) (L : Z.Modules)

abbrev atImage (z : Z) :
    ((Scheme.Modules.pushforward i).obj L).presheaf.stalk (i z) ⟶ L.presheaf.stalk z :=
  L.presheaf.stalkPushforward AddCommGrpCat i.base z

theorem atImage_bijective [IsClosedImmersion i] (z : Z) :
    Function.Bijective (atImage i L z) := by
  have h := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    AddCommGrpCat (f := i.base) i.isClosedEmbedding.isInducing L.presheaf z
  exact ConcreteCategory.bijective_of_isIso (L.presheaf.stalkPushforward AddCommGrpCat i.base z)

theorem atImage_germ (z : Z) {U : X.Opens} (hz : i z ∈ U)
    (s : Γ((Scheme.Modules.pushforward i).obj L,U)) :
    atImage i L z (germ _ s (i z) hz) = germ L (U := i ⁻¹ᵁ U) s z hz :=
  TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat i.base L.presheaf U z hz s

theorem atImage_smul (z : Z) (r : O (i z))
    (v : stalk ((Scheme.Modules.pushforward i).obj L) (i z)) :
    atImage i L z (r • v) = (i.stalkMap z r : O z) • (atImage i L z v : stalk L z) := by
  let A := (Scheme.Modules.pushforward i).obj L
  obtain ⟨U,hx,s,rfl⟩ := A.presheaf.exists_germ_eq v
  obtain ⟨V,j,hy,t,rfl⟩ := X.presheaf.exists_le_germ_eq r hx
  rw [← A.presheaf.germ_res_apply (homOfLE j) (i z) hy s]
  generalize A.presheaf.map _ s = w
  have aux : X.presheaf.germ V (i z) hy t • germ A w (i z) hy = germ A (t • w) (i z) hy :=
    (PresheafOfModules.germ_smul (presheaf A) _ V hy t w).symm
  rw [aux,atImage_germ,atImage_germ,i.germ_stalkMap_apply]
  exact PresheafOfModules.germ_smul (presheaf L) z (i ⁻¹ᵁ V) hy (i.app V t) w

theorem offImage [IsClosedImmersion i] (x : X) (h : x ∉ Set.range i) :
    Subsingleton (stalk ((Scheme.Modules.pushforward i).obj L) x) := by
  let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let A := (Scheme.Modules.pushforward i).obj L
  have he (t : stalk A x) : t = 0 := by
    obtain ⟨V,j,hy,s,rfl⟩ := A.presheaf.exists_le_germ_eq t (show x ∈ U from h)
    have hs : s = 0 := by
      apply TopCat.Presheaf.section_ext ((underlying Z).obj L) (i ⁻¹ᵁ V)
      intro z hz
      exact False.elim (j hz ⟨z,rfl⟩)
    rw [hs,map_zero]
  exact ⟨fun s t => (he s).trans (he t).symm⟩

/-- The two descriptions of a Cartier restriction in frames.
Here M is the line before twisting, N the twist by the cutting line and
L its restriction to Z. Multiplication and restriction are specified
only on a single generator of each free rank-one stalk. -/
structure CartierRestriction (M N : X.Modules) (g : N ⟶ (Scheme.Modules.pushforward i).obj L) where
  f : M ⟶ N
  u : StalkCoordinates M
  v : StalkCoordinates N
  w : StalkCoordinates L
  a : ∀ x : X, O x
  regular : ∀ x, a x ∈ (O x)⁰
  off : ∀ x, x ∉ Set.range i → IsUnit (a x)
  on : ∀ z, RingHom.ker (i.stalkMap z).hom = Ideal.span {a (i z)}
  mul : ∀ x, v x (stalkArrow f x ((u x).symm 1)) = a x
  res : ∀ z, w z (atImage i L z (stalkArrow g (i z) ((v (i z)).symm 1))) = 1

variable {i L} {g : N ⟶ (Scheme.Modules.pushforward i).obj L}

private theorem frame_smul {x : X} (u : stalk M x ≃ₗ[O x] O x) (s : stalk M x) :
    u s • u.symm 1 = s := by
  apply u.injective
  rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]

namespace CartierRestriction

variable (c : CartierRestriction i L M N g)

theorem mul_apply (x : X) (s : stalk M x) :
    c.v x (stalkArrow c.f x s) = c.u x s * c.a x := by
  calc
    _ = c.v x (stalkArrow c.f x (c.u x s • (c.u x).symm 1)) := by rw [frame_smul]
    _ = _ := by rw [stalkArrow_smul,map_smul,c.mul,smul_eq_mul]

theorem res_apply (z : Z) (t : stalk N (i z)) :
    c.w z (atImage i L z (stalkArrow g (i z) t)) = i.stalkMap z (c.v (i z) t) := by
  calc
    _ = c.w z (atImage i L z (stalkArrow g (i z)
          (c.v (i z) t • (c.v (i z)).symm 1))) := by rw [frame_smul]
    _ = _ := by rw [stalkArrow_smul,atImage_smul,map_smul,c.res,smul_eq_mul,mul_one]

theorem mem_range (x : X) (t : stalk N x) :
    t ∈ Set.range (stalkArrow c.f x) ↔ c.v x t ∈ Ideal.span {c.a x} := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨c.u x s,(c.mul_apply x s).symm⟩
  · rintro ⟨r,hr⟩
    refine ⟨(c.u x).symm r,(c.v x).injective ?_⟩
    rw [c.mul_apply,LinearEquiv.apply_symm_apply,hr]

theorem shortExact [IsClosedImmersion i] :
    ∃ hz : c.f ≫ g = 0, (ShortComplex.mk c.f g hz).ShortExact := by
  apply shortExact_of_stalks
  · intro x s t h
    apply (c.u x).injective
    apply (mul_cancel_right_mem_nonZeroDivisors (c.regular x)).mp
    rw [← c.mul_apply,← c.mul_apply,h]
  · intro x t
    rw [c.mem_range]
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := hx
      rw [← c.on, RingHom.mem_ker]
      change _ ↔ i.stalkMap z (c.v (i z) t) = 0
      rw [← c.res_apply]
      exact ⟨fun h => by rw [h,map_zero,map_zero],fun h =>
        (atImage_bijective i L z).1 ((c.w z).injective (by rw [h,map_zero,map_zero]))⟩
    · rw [Ideal.span_singleton_eq_top.mpr (c.off x hx)]
      exact iff_of_true ((offImage i L x hx).elim _ _) Submodule.mem_top
  · intro x t
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := hx
      obtain ⟨r,hr⟩ := i.stalkMap_surjective z (c.w z (atImage i L z t))
      refine ⟨(c.v (i z)).symm r, (atImage_bijective i L z).1 ((c.w z).injective ?_)⟩
      rw [c.res_apply,LinearEquiv.apply_symm_apply,hr]
    · exact ⟨0,(offImage i L x hx).elim _ _⟩

include c in
theorem row [IsClosedImmersion i] : Row M g := ⟨c.f,c.shortExact⟩

end CartierRestriction

end
end MSPN.SheafCuts

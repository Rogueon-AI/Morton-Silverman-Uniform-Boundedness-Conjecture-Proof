import MSPN.CartierCuts

/-!
# A flag from a chain of closed immersions

Push each twisted restriction sequence forward to the original ambient
scheme. Exactness on the right uses closedness of the image.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section

variable {X Z : Scheme.{0}} (i : Z ⟶ X)
variable {M N P : Z.Modules} {g : N ⟶ P}

theorem atImage_natural (g : N ⟶ P) (z : Z)
    (s : stalk ((Scheme.Modules.pushforward i).obj N) (i z)) :
    atImage i P z (stalkArrow ((Scheme.Modules.pushforward i).map g) (i z) s) =
      stalkArrow g z (atImage i N z s) := by
  obtain ⟨U,hx,v,rfl⟩ := ((Scheme.Modules.pushforward i).obj N).presheaf.exists_germ_eq s
  rw [stalkArrow_germ,atImage_germ,atImage_germ]
  exact (stalkArrow_germ g (x := z) (U := i ⁻¹ᵁ U) hx v).symm

attribute [local instance] underlying_preservesFiniteColimits

theorem closed_pushforward_epi [IsClosedImmersion i] (g : N ⟶ P) [Epi g] :
    Epi ((Scheme.Modules.pushforward i).map g) := by
  have h : Epi ((underlying Z).map g) := inferInstance
  have hs := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr h)
  apply Functor.epi_of_epi_map (underlying X)
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr
  intro x t
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z,rfl⟩ := hx
    obtain ⟨s,hs⟩ := hs z (atImage i P z t)
    obtain ⟨w,hw⟩ := (atImage_bijective i N z).2 s
    refine ⟨w,(atImage_bijective i P z).1 ?_⟩
    change atImage i P z (stalkArrow ((Scheme.Modules.pushforward i).map g) (i z) w) = _
    rw [atImage_natural,hw]
    exact hs
  · exact ⟨0,(offImage i P x hx).elim _ _⟩

theorem Row.pushforward [IsClosedImmersion i] (h : Row M g) :
    Row ((Scheme.Modules.pushforward i).obj M) ((Scheme.Modules.pushforward i).map g) := by
  obtain ⟨f,hz,hs⟩ := h
  let F := Scheme.Modules.pushforward i
  have hm : Mono f := hs.mono_f
  have he : Epi g := hs.epi_g
  exact ⟨F.map f, ((ShortComplex.mk f g hz).map F).zero, ShortComplex.ShortExact.mk'
    (hs.exact.map_of_mono_of_preservesKernel F hm inferInstance)
      (Functor.map_mono F f) (closed_pushforward_epi i g)⟩

theorem Row.postIso {Q : Z.Modules} (h : Row M g) (e : P ≅ Q) :
    Row M (g ≫ e.hom) := by
  obtain ⟨f,hz,hs⟩ := h
  refine ⟨f,by rw [← Category.assoc,hz,zero_comp],?_⟩
  refine ShortComplex.shortExact_of_iso ?_ hs
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)

open Scheme.Modules

/-- Successive cuts j k in their respective ambient spaces. The sheaf
L k t on the kth cut is the t-th twist to be used in the descending
argument. A local equation and maps on frames are required only in the
triangular range needed by cohomological descent. -/
structure CartierFlag (X : Scheme.{0}) (b : ℕ) where
  Z : ℕ → Scheme.{0}
  i : ∀ k, Z k ⟶ X
  closed : ∀ k, IsClosedImmersion (i k)
  j : ∀ k, Z (k+1) ⟶ Z k
  cut : ∀ k, IsClosedImmersion (j k)
  comp : ∀ k, j k ≫ i k = i (k+1)
  L : ∀ k, ℕ → (Z k).Modules
  g : ∀ k t, L k t ⟶ (pushforward (j k)).obj (L (k+1) t)
  cartier : ∀ k t, k+t < b →
    CartierRestriction (j k) (L (k+1) t) (L k (t+1)) (L k t) (g k t)

namespace CartierFlag

variable {b : ℕ} (D : CartierFlag X b)

def pushIso (k t : ℕ) :
    (pushforward (D.i k)).obj ((pushforward (D.j k)).obj (D.L (k+1) t)) ≅
      (pushforward (D.i (k+1))).obj (D.L (k+1) t) :=
  ((pushforwardComp (D.j k) (D.i k)) ≪≫ pushforwardCongr (D.comp k)).app _

def toFlag : Flag X b where
  F k t := (pushforward (D.i k)).obj (D.L k t)
  res k t := (pushforward (D.i k)).map (D.g k t) ≫ (D.pushIso k t).hom
  row k t h := by
    have := D.closed k
    have := D.cut k
    exact ((D.cartier k t h).row.pushforward (D.i k)).postIso (D.pushIso k t)

theorem surjective (hv : D.toFlag.Vanishing) {k : ℕ} (hk : k ≤ b) :
    Function.Surjective ((D.toFlag.restriction k).app ⊤) :=
  D.toFlag.surjective hv hk

end CartierFlag

end
end MSPN.SheafCuts

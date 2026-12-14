import MSPN.FlagQuotient
import MSPN.IdealAt
import OAI.NumberTheory.Vojta.Comparison.LineBundle

/-!
# The quotient at a closed immersion is actual pullback

The comparison with the sheaf of the pulled-back line is fixed by
the adjunction and the stalk formula. This specifies the map on
sections, including its normalization in local coordinates.
-/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf trivialization eval)
open scoped Classical RingSh.Realization
noncomputable section

variable {X Z : Scheme.{0}} (i : Z ⟶ X) (L : X.Line)

def closedMap : sheaf L ⟶ (Scheme.Modules.pushforward i).obj (sheaf (i.lineMap L)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (lineMeaning.pullback i L).choose.hom

theorem closedMap_eval (U : X.Opens) (s : Γ(sheaf L,U)) (z : Z) (h : i z ∈ U) :
    eval (i.lineMap L) (U := i ⁻¹ᵁ U) ((closedMap i L).app U s) z h =
      i.stalkMap z (eval L s (i z) h) :=
  (lineMeaning.pullback i L).choose_spec U s z h

theorem closedMap_stalk (z : Z) (s : stalk (sheaf L) (i z)) :
    trivialization (i.lineMap L) z
      (atImage i _ z (stalkArrow (closedMap i L) (i z) s)) =
    i.stalkMap z (trivialization L (i z) s) := by
  obtain ⟨U,h,v,rfl⟩ := (sheaf L).presheaf.exists_germ_eq s
  rw [stalkArrow_germ,atImage_germ]
  exact closedMap_eval i L U v z h

theorem closedMap_epi [IsClosedImmersion i] : Epi (closedMap i L) := by
  apply epi_of_onto
  intro x t
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z,rfl⟩ := hx
    obtain ⟨r,hr⟩ := i.stalkMap_surjective z
      (trivialization (i.lineMap L) z (atImage i _ z t))
    refine ⟨(trivialization L (i z)).symm r, (atImage_bijective i _ z).1
      ((trivialization _ _).injective ?_)⟩
    rw [closedMap_stalk]
    exact (congrArg (fun a : X.Os (i z) => i.stalkMap z a)
      ((trivialization L (i z)).apply_symm_apply r)).trans hr
  · exact ⟨0,(offImage i _ x hx).elim _ _⟩

theorem closedMap_ker [IsClosedImmersion i] (z : Z) (s : stalk (sheaf L) (i z)) :
    stalkArrow (closedMap i L) (i z) s = 0 ↔
      trivialization L (i z) s ∈ RingHom.ker (i.stalkMap z).hom := by
  change _ ↔ i.stalkMap z (trivialization L (i z) s) = 0
  rw [← closedMap_stalk]
  constructor
  · intro h
    rw [h,map_zero,map_zero]
    rfl
  · intro h
    apply (atImage_bijective i _ z).1
    apply (trivialization (i.lineMap L) z).injective
    rw [h,map_zero,map_zero]
    rfl

def closedQuotient (D : X.IdealSheafData) :
    LocalQuotient (M := sheaf L) (fun x => trivialization L x) (idealAt D) where
  obj := (Scheme.Modules.pushforward D.subschemeι).obj (sheaf (D.subschemeι.lineMap L))
  π := closedMap D.subschemeι L
  epi := closedMap_epi _ _
  kill x s := by
    by_cases hx : x ∈ Set.range D.subschemeι
    · obtain ⟨z,rfl⟩ := hx
      rw [idealAt_image]
      exact closedMap_ker _ _ _ _
    · have h : idealAt D x = ⊤ := (idealAt_top_iff _ _).mpr (by
        rw [← D.range_subschemeι]; exact hx)
      rw [h]
      exact iff_of_true ((offImage D.subschemeι _ x hx).elim _ _) Submodule.mem_top

end
end MSPN.SheafCuts

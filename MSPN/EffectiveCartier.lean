import MSPN.IdealAt
import Mathlib.RingTheory.Flat.Localization

/-!
# Effective Cartier divisors and regular stalk equations

A nonzerodivisor on an affine chart stays regular on the stalk, and
any generator of the resulting principal ideal is again regular.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
noncomputable section

variable {X : Scheme.{0}} (D : X.IdealSheafData)

theorem germs_eq_of_le {U V : X.affineOpens} (h : U ≤ V)
    (x : X) (hx : x ∈ U.1) :
    (D.ideal U).map (X.presheaf.germ U x hx).hom =
      (D.ideal V).map (X.presheaf.germ V x (h hx)).hom := by
  rw [← D.map_ideal h,Ideal.map_map,← CommRingCat.hom_comp]
  exact congrArg (fun f : Γ(X,V) ⟶ X.presheaf.stalk x => (D.ideal V).map f.hom)
    (X.presheaf.germ_res (homOfLE (show U.1 ≤ V.1 from h)) x hx)

theorem idealAt_affine (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    idealAt D x = (D.ideal U).map (X.presheaf.germ U x hx).hom := by
  unfold idealAt
  apply le_antisymm
  · apply iSup₂_le
    intro V hy
    obtain ⟨_,⟨A,ha,rfl⟩,hz,hA : A ≤ U.1 ⊓ V.1⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ U.1 ⊓ V.1 from ⟨hx,hy⟩) (U.1 ⊓ V.1).2
    exact ((germs_eq_of_le D (U := ⟨A,ha⟩) (V := V) (hA.trans inf_le_right) x hz).symm.trans
      (germs_eq_of_le D (U := ⟨A,ha⟩) (V := U) (hA.trans inf_le_left) x hz)).le
  · apply le_iSup_of_le U
    apply le_iSup_of_le hx
    exact le_rfl

theorem germ_regular (U : X.affineOpens) (x : X) (hx : x ∈ U.1)
    {a : Γ(X,U)} (ha : a ∈ (Γ(X,U))⁰) :
    X.presheaf.germ U x hx a ∈ (O x)⁰ := by
  let y : U.1 := ⟨x,hx⟩
  let := X.presheaf.algebra_section_stalk y
  have := U.2.isLocalization_stalk y
  have hr : IsSMulRegular Γ(X,U) a := fun _ _ h => (mul_cancel_left_mem_nonZeroDivisors ha).mp h
  have hi := IsSMulRegular.of_isLocalization (X.presheaf.stalk x)
    (U.2.primeIdealOf y).asIdeal.primeCompl hr
  apply mem_nonZeroDivisors_iff_left.mpr
  intro t ht
  apply hi
  exact ht.trans (mul_zero _).symm

variable {D}

theorem effective_regular (h : IsEffectiveCartier D) (x : X) {r : O x}
    (hr : idealAt D x = Ideal.span {r}) : r ∈ (O x)⁰ := by
  obtain ⟨U,hx,a,ha,he⟩ := h x
  rw [idealAt_affine D U x hx,he,Ideal.map_span,Set.image_singleton] at hr
  have hmem : X.presheaf.germ U x hx a ∈ Ideal.span {r} := by
    rw [← hr]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton'.mp hmem
  have hreg := germ_regular U x hx ha
  rw [← ht] at hreg
  exact (mul_mem_nonZeroDivisors.mp hreg).2

/-- It is enough to identify the image ideal of multiplication and to
check a restriction on one frame at each point. No section cutting out
the divisor or regularity of the stalk maps is required as input. -/
def restriction_of_effective (h : IsEffectiveCartier D)
    {M N : X.Modules} {P : D.subscheme.Modules}
    {g : N ⟶ (Scheme.Modules.pushforward D.subschemeι).obj P}
    (f : M ⟶ N) (u : StalkCoordinates M) (v : StalkCoordinates N) (w : StalkCoordinates P)
    (hm : ∀ x, idealAt D x = Ideal.span {v x (stalkArrow f x ((u x).symm 1))})
    (hr : ∀ z, w z (atImage D.subschemeι P z
      (stalkArrow g (D.subschemeι z) ((v (D.subschemeι z)).symm 1))) = 1) :
    CartierRestriction D.subschemeι P M N g where
  f := f
  u := u
  v := v
  w := w
  a x := v x (stalkArrow f x ((u x).symm 1))
  regular x := effective_regular h x (hm x)
  off x hx := by
    rw [← Ideal.span_singleton_eq_top,← hm,idealAt_top_iff,← D.range_subschemeι]
    exact hx
  on z := by rw [← hm,idealAt_image]
  mul _ := rfl
  res := hr

end
end MSPN.SheafCuts

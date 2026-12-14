import MSPN.EffectiveCartier
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Canonical maps in a section cut

Construct the map from the structure sheaf defined by a global section.
For a principal Cartier divisor both maps are canonical.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section

variable {X Z : Scheme.{0}} {L : X.Modules}

abbrev structureLine (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def oneGerm (x : X) : stalk (structureLine X) x :=
  germ (structureLine X) (U := ⊤) (1 : Γ(X,⊤)) x trivial

theorem smul_oneGerm {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(X,U)) :
    X.presheaf.germ U x hx s • oneGerm x =
      germ (structureLine X) (U := U) s x hx := by
  let M := structureLine X
  have he : oneGerm x = germ M (U := U) (1 : Γ(X,U)) x hx := by
    have h := M.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) x hx (1 : Γ(X,⊤))
    have hm : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(X,⊤)) = (1 : Γ(X,U)) :=
      map_one (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    rw [hm] at h
    exact h.symm
  rw [he]
  have h := PresheafOfModules.germ_smul (presheaf M) x U hx s (1 : Γ(X,U))
  exact h.symm.trans (congrArg (fun t : Γ(X,U) => germ M (U := U) t x hx) (mul_one s))

theorem oneGerm_bijective (x : X) :
    Function.Bijective (LinearMap.toSpanSingleton (O x) (stalk (structureLine X) x) (oneGerm x)) := by
  let M := structureLine X
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    obtain ⟨U,hx,s,rfl⟩ := X.presheaf.exists_germ_eq t
    rw [LinearMap.toSpanSingleton_apply,smul_oneGerm] at ht
    obtain ⟨W,hw,k,l,h⟩ := M.presheaf.germ_eq x hx hx s 0 (by rw [map_zero]; exact ht)
    rw [map_zero] at h
    change X.presheaf.map k.op s = 0 at h
    rw [← X.presheaf.germ_res_apply k x hw s,h,map_zero]
  · intro t
    obtain ⟨U,hx,s,rfl⟩ := M.presheaf.exists_germ_eq t
    exact ⟨X.presheaf.germ U x hx s,smul_oneGerm x hx s⟩

def structureFrame (X : Scheme.{0}) : StalkCoordinates (structureLine X) :=
  fun x => (LinearEquiv.ofBijective _ (oneGerm_bijective x)).symm

theorem structureFrame_one (x : X) : (structureFrame X x).symm 1 = oneGerm x :=
  LinearMap.toSpanSingleton_apply_one _ _ _

def sectionFamily (s : Γ(L,⊤)) : SheafOfModules.sections L :=
  PresheafOfModules.sectionsMk (M := L.val)
    (fun U => L.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op s)
    (by
      intro U V f
      change L.presheaf.map f (L.presheaf.map _ s) = L.presheaf.map _ s
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
      congr 2)

def sectionArrow (s : Γ(L,⊤)) : structureLine X ⟶ L :=
  (SheafOfModules.unitHomEquiv L).symm (sectionFamily s)

theorem sectionArrow_germ (s : Γ(L,⊤)) (x : X) :
    stalkArrow (sectionArrow s) x ((structureFrame X x).symm 1) = germ L s x trivial := by
  rw [structureFrame_one]
  unfold oneGerm
  rw [stalkArrow_germ (sectionArrow s) (U := ⊤) (x := x) trivial (1 : Γ(X,⊤))]
  have h := congrArg (fun t : SheafOfModules.sections L => t.val (op ⊤))
    ((SheafOfModules.unitHomEquiv L).apply_symm_apply (sectionFamily s))
  change (sectionArrow s).app ⊤ (1 : Γ(X,⊤)) =
    L.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op s at h
  rw [h]
  exact L.presheaf.germ_res_apply _ _ _ _

def structureRestriction (i : Z ⟶ X) :
    structureLine X ⟶ (Scheme.Modules.pushforward i).obj (structureLine Z) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

theorem structureRestriction_frame (i : Z ⟶ X) (z : Z) :
    structureFrame Z z (atImage i (structureLine Z) z
      (stalkArrow (structureRestriction i) (i z) ((structureFrame X (i z)).symm 1))) = 1 := by
  apply (structureFrame Z z).symm.injective
  rw [LinearEquiv.symm_apply_apply,structureFrame_one,structureFrame_one]
  unfold oneGerm
  rw [stalkArrow_germ (structureRestriction i) (U := ⊤) (x := i z) trivial (1 : Γ(X,⊤)),
    atImage_germ i (structureLine Z) z (U := ⊤) trivial
      ((structureRestriction i).app ⊤ (1 : Γ(X,⊤)))]
  have h : (structureRestriction i).app ⊤ (1 : Γ(X,⊤)) = (1 : Γ(Z,i ⁻¹ᵁ ⊤)) :=
    map_one (i.app ⊤).hom
  rw [h]
  rfl

variable {D : X.IdealSheafData}

def CartierEquation.sectionCut (E : CartierEquation D L)
    {P : D.subscheme.Modules} {g : L ⟶ (Scheme.Modules.pushforward D.subschemeι).obj P}
    (w : StalkCoordinates P)
    (hr : ∀ z, w z (atImage D.subschemeι P z
      (stalkArrow g (D.subschemeι z) ((E.e (D.subschemeι z)).symm 1))) = 1) :
    CartierRestriction D.subschemeι P (structureLine X) L g :=
  E.toRestriction (sectionArrow E.s) (structureFrame X) E.e w
    (fun x => congrArg (E.e x) (sectionArrow_germ E.s x)) hr

/-- The canonical twisted sequence of a principal Cartier divisor. -/
theorem principal_shortExact (h : IsEffectiveCartier D) (s : Γ(X,⊤))
    (hs : ∀ x : X, idealAt D x = Ideal.span {X.presheaf.germ ⊤ x trivial s}) :
    let f := sectionArrow (L := structureLine X) s
    let g := structureRestriction D.subschemeι
    ∃ hz : f ≫ g = 0, (ShortComplex.mk f g hz).ShortExact := by
  intro f g
  have hm (x : X) : idealAt D x =
      Ideal.span {structureFrame X x (stalkArrow f x ((structureFrame X x).symm 1))} := by
    have he : structureFrame X x (germ (structureLine X) (U := ⊤) s x trivial) =
        X.presheaf.germ ⊤ x trivial s := by
      apply (structureFrame X x).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact (smul_oneGerm (U := ⊤) x trivial s).symm
    unfold f
    rw [sectionArrow_germ (L := structureLine X) s,he,hs]
  exact (restriction_of_effective h f (structureFrame X) (structureFrame X)
    (structureFrame D.subscheme) hm (structureRestriction_frame D.subschemeι)).shortExact

end
end MSPN.SheafCuts

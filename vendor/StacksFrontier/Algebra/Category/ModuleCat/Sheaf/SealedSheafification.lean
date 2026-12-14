module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# The sealed sheafification of presheaves of modules

Let `R` be a sheaf of commutative rings on a site and `ringSheaf R` its underlying sheaf of rings.
Mathlib's sheafification of presheaves of modules, `PresheafOfModules.sheafification` along the
identity of `(ringSheaf R).obj`, is a transparent definition: wherever two spellings of a
sheafified presheaf of modules meet under projection or abbreviation heads, the elaborator and
the kernel unfold it, down to the sheafification of the underlying presheaf of abelian groups.
`Stacks.SheafOfModules.Tensor.sheafification R` is the same functor sealed with
`irreducible_def`, so that it is compared by its arguments only.

The sealed functor is the last factor of the tensor product of sheaves of modules
`Stacks.SheafOfModules.Tensor.sheafTensor` and of extension of scalars for sheaves of modules
`Stacks.Sheaves.RingedToposModules.extendScalars`. This small module holds it, with the API that
computes with it, below both of them in the import graph, so that the two constructions share
one seal.

## Main definitions

* `Stacks.SheafOfModules.Tensor.sheafification`: the sealed sheafification, with defining equation
  `Stacks.SheafOfModules.Tensor.sheafification_def`.
* `Stacks.SheafOfModules.Tensor.sheafificationAdjunction`: its adjunction with the forgetful
  functor followed by restriction of scalars along the identity, Mathlib's adjunction transported
  along the defining equation.
* `Stacks.SheafOfModules.Tensor.sheafificationIso`: the comparison of Mathlib's sheafification
  with the sealed one, sealed as well.
* `Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction`: the adjunction with the plain
  forgetful functor, whose unit lands in the underlying presheaf of modules `.val`.
* `Stacks.SheafOfModules.Tensor.sheafificationCompToSheaf`: the sealed sheafification commutes
  with the functors to sheaves of abelian groups.

## Main results

* `Stacks.SheafOfModules.Tensor.homEquiv_sheafificationIso_hom_app`,
  `unit_comp_sheafificationIso_hom_app`, `unit_comp_sheafificationIso_inv_app` and
  `sheafificationIso_hom_app_counit`: the characterisations of `sheafificationIso` through the two
  adjunctions, which replace its body.
* `Stacks.SheafOfModules.Tensor.isIso_sheafification_map_iff`: the sealed sheafification inverts a
  morphism exactly when Mathlib's does.
* `Stacks.SheafOfModules.Tensor.isLocallyInjective_sheafificationForgetAdjunction_unit_app`,
  `isLocallySurjective_sheafificationForgetAdjunction_unit_app` and
  `W_sheafificationForgetAdjunction_unit_app`: the unit of `sheafificationForgetAdjunction` is
  locally bijective, hence a local isomorphism.
* `Stacks.SheafOfModules.Tensor.sheafification_hom_ext` and `unit_naturality_apply`: morphisms out
  of the sealed sheafification are determined along the unit, and the unit is natural on
  sections.
* `PresheafOfModules.sheafification_hom_ext` and `PresheafOfModules.unit_naturality_apply`: the
  same two facts for Mathlib's sheafification, along an arbitrary locally bijective morphism of
  presheaves of rings.
* `SheafOfModules.val_app_val_app_eq_of_comp_eq`: an equation `f ≫ g = h` of morphisms of sheaves
  of modules, read on a local section.

## Implementation notes

Code should compute with the sealed functor through the adjunctions and the characterisations
above, not through `Stacks.SheafOfModules.Tensor.sheafification_def`: rewriting with the defining
equation brings Mathlib's transparent sheafification back. The comparison
`Stacks.SheafOfModules.Tensor.sheafificationIso` is sealed too: its body,
`CategoryTheory.Adjunction.leftAdjointUniq`, is built from `CategoryTheory.mateEquiv`, which the
elaborator and the kernel would otherwise unfold wherever a section of a tensor sheaf is compared
in two spellings. `sheafificationIso_eq_eqToIso` is the bridge for constructions that still carry
`eqToIso (sheafification_def R).symm`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w z

namespace PresheafOfModules

universe sheafSite sheafHom sheafRing sheafModule

variable {C : Type sheafSite} [Category.{sheafHom} C] {J : GrothendieckTopology C}
  {coefficientPresheaf : Cᵒᵖ ⥤ RingCat.{sheafRing}} (ring : Sheaf J RingCat.{sheafRing})
  (scalarMap : coefficientPresheaf ⟶ ring.obj)
  [Presheaf.IsLocallyInjective J scalarMap] [Presheaf.IsLocallySurjective J scalarMap]
  [J.WEqualsLocallyBijective AddCommGrpCat.{sheafModule}]
  [HasWeakSheafify J AddCommGrpCat.{sheafModule}]

/-- Module sheafification inverts its adjunction unit. -/
instance sheafification_map_unit_isIso
    (presheaf : PresheafOfModules.{sheafModule} coefficientPresheaf) :
    IsIso ((sheafification (R := ring) scalarMap).map
      ((sheafificationAdjunction (R := ring) scalarMap).unit.app presheaf)) := by
  have inverseEquation : (sheafification (R := ring) scalarMap).map
        ((sheafificationAdjunction (R := ring) scalarMap).unit.app presheaf) =
      inv ((sheafificationAdjunction (R := ring) scalarMap).counit.app
        ((sheafification (R := ring) scalarMap).obj presheaf)) := by
    rw [← cancel_mono ((sheafificationAdjunction (R := ring) scalarMap).counit.app
        ((sheafification (R := ring) scalarMap).obj presheaf)), IsIso.inv_hom_id]
    exact (sheafificationAdjunction (R := ring) scalarMap).left_triangle_components presheaf
  rw [inverseEquation]
  infer_instance

end PresheafOfModules

namespace Stacks.SheafOfModules.Tensor

universe siteUniverse morphismUniverse coefficientUniverse

variable {C : Type siteUniverse} [Category.{morphismUniverse} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{coefficientUniverse})

section Sheafification

universe moduleUniverse

variable [J.WEqualsLocallyBijective AddCommGrpCat.{moduleUniverse}]
  [HasWeakSheafify J AddCommGrpCat.{moduleUniverse}]

/-- Sheafification of presheaves of modules over `ringSheaf R`: Mathlib's
`PresheafOfModules.sheafification` along the identity of `(ringSheaf R).obj`, the last factor of
`sheafTensor`. It is sealed with `irreducible_def`; `sheafification_def` is the defining
equation. -/
noncomputable irreducible_def sheafification :
    PresheafOfModules.{moduleUniverse} (ringSheaf R).obj ⥤
      SheafOfModules.{moduleUniverse} (ringSheaf R) :=
  PresheafOfModules.sheafification (𝟙 (ringSheaf R).obj)

/-- The sheafification adjunction of `sheafification R`: Mathlib's
`PresheafOfModules.sheafificationAdjunction` along the identity of `(ringSheaf R).obj`,
transported along `sheafification_def`. -/
noncomputable def sheafificationAdjunction :
    sheafification R ⊣ SheafOfModules.forget.{moduleUniverse} (ringSheaf R) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringSheaf R).obj) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)).ofNatIsoLeft
    (eqToIso (sheafification_def R).symm)

end Sheafification

end Stacks.SheafOfModules.Tensor

namespace PresheafOfModules

section Unit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]

/-- An equation between morphisms of presheaves of modules, read on sections. -/
lemma hom_congr_apply' {R' : Cᵒᵖ ⥤ RingCat.{w}} {M N : PresheafOfModules.{z} R'}
    {φ ψ : M ⟶ N} (h : φ = ψ) (X : Cᵒᵖ) (x : M.obj X) :
    Hom.app φ X x = Hom.app ψ X x := by rw [h]

/-- The unit of the sheafification adjunction for presheaves of modules is the canonical
morphism `PresheafOfModules.toSheafify`. -/
lemma sheafificationAdjunction_unit_app_eq (M : PresheafOfModules.{z} R₀) :
    (sheafificationAdjunction α).unit.app M =
      toSheafify α (CategoryTheory.toSheafify J M.presheaf) :=
  (toPresheaf _).map_injective rfl

/-- The unit of the sheafification adjunction for presheaves of modules is locally
surjective. -/
instance isLocallySurjective_sheafificationAdjunction_unit_app (M : PresheafOfModules.{z} R₀) :
    IsLocallySurjective J ((sheafificationAdjunction α).unit.app M) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J M.presheaf))

/-- The unit of the sheafification adjunction for presheaves of modules is locally
injective. -/
instance isLocallyInjective_sheafificationAdjunction_unit_app (M : PresheafOfModules.{z} R₀) :
    IsLocallyInjective J ((sheafificationAdjunction α).unit.app M) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J M.presheaf))

/-- The defining property of the morphism out of a sheafification associated with a morphism
out of the presheaf. -/
lemma sheafificationAdjunction_unit_comp_homEquiv_symm {M : PresheafOfModules.{z} R₀}
    {N : SheafOfModules.{z} R}
    (φ : M ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj N) :
    (sheafificationAdjunction α).unit.app M ≫ (SheafOfModules.forget R ⋙ restrictScalars α).map
        (((sheafificationAdjunction α).homEquiv M N).symm φ) = φ := by
  have h := ((sheafificationAdjunction α).homEquiv M N).apply_symm_apply φ
  rw [Adjunction.homEquiv_unit] at h
  exact h

variable {α}

/-- Two morphisms out of the sheafification of a presheaf of modules are equal as soon as
their composites with the unit of the sheafification adjunction agree. -/
lemma sheafification_hom_ext {M : PresheafOfModules.{z} R₀} {N : SheafOfModules.{z} R}
    {f g : (sheafification α).obj M ⟶ N}
    (h : (sheafificationAdjunction α).unit.app M ≫
          (SheafOfModules.forget R ⋙ restrictScalars α).map f =
        (sheafificationAdjunction α).unit.app M ≫
          (SheafOfModules.forget R ⋙ restrictScalars α).map g) :
    f = g := by
  refine ((sheafificationAdjunction α).homEquiv M N).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

/-- Naturality of the unit of the sheafification adjunction. -/
lemma unit_comp_map {M N : PresheafOfModules.{z} R₀} (φ : M ⟶ N) :
    (sheafificationAdjunction α).unit.app M ≫
        (SheafOfModules.forget R ⋙ restrictScalars α).map ((sheafification α).map φ) =
      φ ≫ (sheafificationAdjunction α).unit.app N :=
  ((sheafificationAdjunction α).unit.naturality φ).symm

/-- Naturality of the unit of the sheafification adjunction, on sections. -/
lemma unit_naturality_apply {M N : PresheafOfModules.{z} R₀} (φ : M ⟶ N) (X : Cᵒᵖ)
    (x : M.obj X) :
    Hom.app ((sheafification α).map φ).val X
        (Hom.app ((sheafificationAdjunction α).unit.app M) X x) =
      Hom.app ((sheafificationAdjunction α).unit.app N) X (Hom.app φ X x) :=
  hom_congr_apply' (unit_comp_map φ) X x

/-- Composition of morphisms of presheaves of modules, on sections. -/
lemma comp_app_apply {R' : Cᵒᵖ ⥤ RingCat.{w}} {M N P : PresheafOfModules.{z} R'}
    (φ : M ⟶ N) (ψ : N ⟶ P) (X : Cᵒᵖ) (x : M.obj X) :
    Hom.app (φ ≫ ψ) X x = Hom.app ψ X (Hom.app φ X x) := rfl

end Unit

end PresheafOfModules

namespace SheafOfModules

/-- **A composite of morphisms of sheaves of modules on a local section**, read off an equation
`f ≫ g = h` of morphisms: `g (f x) = h x`. Stated for variables, so that at concrete morphisms the
equation is matched as an equation of morphisms and the composite is never unfolded on sections. -/
theorem val_app_val_app_eq_of_comp_eq {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {L N M : SheafOfModules.{u} R} {f : L ⟶ N} {g : N ⟶ M}
    {h : L ⟶ M} (H : f ≫ g = h) (U : Cᵒᵖ) (x : L.val.obj U) :
    g.val.app U (f.val.app U x) = h.val.app U x := by
  subst H
  rfl

end SheafOfModules

namespace Stacks.SheafOfModules.Tensor

section SealedSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]

/-- Mathlib's sheafification of presheaves of modules along the identity of `(ringSheaf R).obj` is
the sealed `sheafification R`: the canonical isomorphism of two left adjoints of one functor.

It is sealed as well, with `sheafificationIso_def`, and is used through the characterisations
below instead of its body. -/
noncomputable irreducible_def sheafificationIso :
    PresheafOfModules.sheafification.{z} (𝟙 (ringSheaf R).obj) ≅ sheafification.{_, _, _, z} R :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)).leftAdjointUniq
    (sheafificationAdjunction R)

/-- Read through Mathlib's sheafification adjunction, `sheafificationIso R` is the unit of
`sheafificationAdjunction R`. -/
lemma homEquiv_sheafificationIso_hom_app (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)).homEquiv M _
        ((sheafificationIso R).hom.app M) =
      (sheafificationAdjunction R).unit.app M := by
  rw [sheafificationIso_def]
  exact Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ M

/-- `sheafificationIso R` is the isomorphism of the defining equation `sheafification_def` of the
seal: the sealed adjunction is Mathlib's, transported along that equation. This is the bridge for
constructions that still carry `eqToIso (sheafification_def R).symm`; new code should use
`sheafificationIso` and its characterisations directly. -/
lemma sheafificationIso_eq_eqToIso :
    sheafificationIso.{_, _, _, z} R = eqToIso (sheafification_def R).symm := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ?_))
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)).homEquiv _ _).injective
  rw [homEquiv_sheafificationIso_hom_app, Adjunction.homEquiv_unit]
  rfl

/-- The unit of `sheafificationAdjunction R` is Mathlib's sheafification unit followed by
`sheafificationIso R`. -/
lemma unit_comp_sheafificationIso_hom_app (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)).unit.app M ≫
        (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).map
          ((sheafificationIso R).hom.app M) =
      (sheafificationAdjunction R).unit.app M := by
  rw [sheafificationIso_def]
  exact Adjunction.unit_leftAdjointUniq_hom_app _ _ M

/-- Mathlib's sheafification unit is the unit of `sheafificationAdjunction R` followed by the
inverse of `sheafificationIso R`. -/
lemma unit_comp_sheafificationIso_inv_app (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    (sheafificationAdjunction R).unit.app M ≫
        (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).map
          ((sheafificationIso R).inv.app M) =
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)).unit.app M := by
  rw [sheafificationIso_def, Adjunction.leftAdjointUniq_inv_app]
  exact Adjunction.unit_leftAdjointUniq_hom_app _ _ M

/-- `sheafificationIso R` followed by the counit of `sheafificationAdjunction R` is the counit of
Mathlib's sheafification adjunction. -/
lemma sheafificationIso_hom_app_counit (N : SheafOfModules.{z} (ringSheaf R)) :
    (sheafificationIso R).hom.app
        ((SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).obj N) ≫
        (sheafificationAdjunction R).counit.app N =
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)).counit.app N := by
  rw [sheafificationIso_def]
  exact Adjunction.leftAdjointUniq_hom_app_counit _ _ N

/-- The sealed sheafification is a left adjoint, by `sheafificationAdjunction R`. -/
instance sheafification_isLeftAdjoint : (sheafification.{_, _, _, z} R).IsLeftAdjoint :=
  (sheafificationAdjunction R).isLeftAdjoint

/-- The counit of `sheafificationAdjunction R` is an isomorphism, as the counit of Mathlib's
sheafification adjunction is. -/
instance isIso_sheafificationAdjunction_counit :
    IsIso (sheafificationAdjunction.{_, _, _, z} R).counit :=
  inferInstanceAs (IsIso ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf R).obj)).ofNatIsoLeft (eqToIso (sheafification_def R).symm)).counit)

/-- The unit of the sealed sheafification is locally surjective. -/
instance isLocallySurjective_sheafificationAdjunction_unit_app
    (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    PresheafOfModules.IsLocallySurjective J ((sheafificationAdjunction R).unit.app M) := by
  rw [← unit_comp_sheafificationIso_hom_app, PresheafOfModules.IsLocallySurjective,
    Functor.map_comp]
  infer_instance

/-- The unit of the sealed sheafification is locally injective. -/
instance isLocallyInjective_sheafificationAdjunction_unit_app
    (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    PresheafOfModules.IsLocallyInjective J ((sheafificationAdjunction R).unit.app M) := by
  rw [← unit_comp_sheafificationIso_hom_app, PresheafOfModules.IsLocallyInjective,
    Functor.map_comp]
  infer_instance

/-- The sealed sheafification inverts its unit. -/
instance sheafification_map_unit_isIso (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    IsIso ((sheafification R).map ((sheafificationAdjunction R).unit.app M)) := by
  have inverseEquation : (sheafification R).map ((sheafificationAdjunction R).unit.app M) =
      inv ((sheafificationAdjunction R).counit.app ((sheafification R).obj M)) := by
    rw [← cancel_mono ((sheafificationAdjunction R).counit.app ((sheafification R).obj M)),
      IsIso.inv_hom_id]
    exact (sheafificationAdjunction R).left_triangle_components M
  rw [inverseEquation]
  infer_instance

/-- Forgetting that a sheaf of modules over `ringSheaf R` is a sheaf and restricting scalars along
the identity of `(ringSheaf R).obj` is the forgetful functor. -/
noncomputable def forgetCompRestrictScalarsIdIso :
    SheafOfModules.forget.{z} (ringSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringSheaf R).obj) ≅
      SheafOfModules.forget (ringSheaf R) :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk
      (fun X ↦ ModuleCat.restrictScalarsId'App _ rfl (M.val.obj X))
      (fun {_ _} _ ↦ by ext x; rfl))
    (fun _ ↦ by ext X x; rfl)

/-- The sealed sheafification is left adjoint to the forgetful functor from sheaves of modules to
presheaves of modules. -/
noncomputable def sheafificationForgetAdjunction :
    sheafification.{_, _, _, z} R ⊣ SheafOfModules.forget (ringSheaf R) :=
  (sheafificationAdjunction R).ofNatIsoRight (forgetCompRestrictScalarsIdIso R)

/-- The unit of `sheafificationForgetAdjunction R` is the unit of `sheafificationAdjunction R`
followed by `forgetCompRestrictScalarsIdIso R`. -/
lemma sheafificationForgetAdjunction_unit_app (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    (sheafificationForgetAdjunction R).unit.app M =
      (sheafificationAdjunction R).unit.app M ≫
        (forgetCompRestrictScalarsIdIso R).hom.app ((sheafification R).obj M) := by
  rw [← Adjunction.homEquiv_id, sheafificationForgetAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]

/-- The unit of `sheafificationForgetAdjunction R` is locally injective: it is the unit of
`sheafificationAdjunction R` followed by an isomorphism. -/
instance (priority := 100) isLocallyInjective_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    PresheafOfModules.IsLocallyInjective J ((sheafificationForgetAdjunction R).unit.app M) := by
  rw [sheafificationForgetAdjunction_unit_app, PresheafOfModules.IsLocallyInjective,
    Functor.map_comp]
  infer_instance

/-- The unit of `sheafificationForgetAdjunction R` is locally surjective: it is the unit of
`sheafificationAdjunction R` followed by an isomorphism. -/
instance (priority := 100) isLocallySurjective_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    PresheafOfModules.IsLocallySurjective J ((sheafificationForgetAdjunction R).unit.app M) := by
  rw [sheafificationForgetAdjunction_unit_app, PresheafOfModules.IsLocallySurjective,
    Functor.map_comp]
  infer_instance

/-- The unit of `sheafificationForgetAdjunction R` is a local isomorphism of the underlying
presheaves of abelian groups: it is locally injective and locally surjective. -/
theorem W_sheafificationForgetAdjunction_unit_app (M : PresheafOfModules.{z} (ringSheaf R).obj) :
    J.W ((PresheafOfModules.toPresheaf (ringSheaf R).obj).map
      ((sheafificationForgetAdjunction R).unit.app M)) :=
  J.W_of_isLocallyBijective _

/-- On sections, the unit of `sheafificationForgetAdjunction R` is that of
`sheafificationAdjunction R`. -/
lemma sheafificationForgetAdjunction_unit_app_app_apply
    (M : PresheafOfModules.{z} (ringSheaf R).obj) (X : Cᵒᵖ) (x : M.obj X) :
    PresheafOfModules.Hom.app ((sheafificationForgetAdjunction R).unit.app M) X x =
      PresheafOfModules.Hom.app ((sheafificationAdjunction R).unit.app M) X x := by
  rw [sheafificationForgetAdjunction_unit_app]
  rfl

/-- The sealed sheafification commutes with the functors to sheaves of abelian groups. -/
noncomputable def sheafificationCompToSheaf :
    sheafification.{_, _, _, z} R ⋙ SheafOfModules.toSheaf (ringSheaf R) ≅
      PresheafOfModules.toPresheaf (ringSheaf R).obj ⋙ presheafToSheaf J AddCommGrpCat :=
  Functor.isoWhiskerRight (sheafificationIso R).symm _ ≪≫
    PresheafOfModules.sheafificationCompToSheaf (𝟙 (ringSheaf R).obj)

variable {R} in
/-- A morphism of presheaves of modules becomes an isomorphism under the sealed sheafification iff
it does under Mathlib's sheafification. -/
lemma isIso_sheafification_map_iff {M N : PresheafOfModules.{z} (ringSheaf R).obj} (f : M ⟶ N) :
    IsIso ((sheafification R).map f) ↔
      IsIso ((PresheafOfModules.sheafification (𝟙 (ringSheaf R).obj)).map f) :=
  (NatIso.isIso_map_iff (sheafificationIso R) f).symm

variable {R}

/-- The defining property of the morphism out of the sealed sheafification associated with a
morphism out of the presheaf. -/
lemma sheafificationAdjunction_unit_comp_homEquiv_symm
    {M : PresheafOfModules.{z} (ringSheaf R).obj} {N : SheafOfModules.{z} (ringSheaf R)}
    (φ : M ⟶
      (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).obj N) :
    (sheafificationAdjunction R).unit.app M ≫
        (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).map
          (((sheafificationAdjunction R).homEquiv M N).symm φ) = φ := by
  have h := ((sheafificationAdjunction R).homEquiv M N).apply_symm_apply φ
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- Two morphisms out of the sealed sheafification of a presheaf of modules are equal as soon as
their composites with the unit agree. -/
lemma sheafification_hom_ext {M : PresheafOfModules.{z} (ringSheaf R).obj}
    {N : SheafOfModules.{z} (ringSheaf R)} {f g : (sheafification R).obj M ⟶ N}
    (h : (sheafificationAdjunction R).unit.app M ≫
          (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).map f =
        (sheafificationAdjunction R).unit.app M ≫
          (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).map g) :
    f = g := by
  refine ((sheafificationAdjunction R).homEquiv M N).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

/-- Naturality of the unit of the sealed sheafification. -/
lemma unit_comp_map {M N : PresheafOfModules.{z} (ringSheaf R).obj} (φ : M ⟶ N) :
    (sheafificationAdjunction R).unit.app M ≫
        (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).map
          ((sheafification R).map φ) =
      φ ≫ (sheafificationAdjunction R).unit.app N :=
  ((sheafificationAdjunction R).unit.naturality φ).symm

/-- Naturality of the unit of the sealed sheafification, on sections. -/
lemma unit_naturality_apply {M N : PresheafOfModules.{z} (ringSheaf R).obj} (φ : M ⟶ N)
    (X : Cᵒᵖ) (x : M.obj X) :
    PresheafOfModules.Hom.app ((sheafification R).map φ).val X
        (PresheafOfModules.Hom.app ((sheafificationAdjunction R).unit.app M) X x) =
      PresheafOfModules.Hom.app ((sheafificationAdjunction R).unit.app N) X
        (PresheafOfModules.Hom.app φ X x) :=
  PresheafOfModules.hom_congr_apply' (unit_comp_map φ) X x

end SealedSheafification

end Stacks.SheafOfModules.Tensor

end

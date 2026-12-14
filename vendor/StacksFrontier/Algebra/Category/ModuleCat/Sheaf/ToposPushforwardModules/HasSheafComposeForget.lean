module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.RingTheory.FreeRing

/-!
# The forgetful functors of rings preserve the sheaf condition, on any site

`CategoryTheory.GrothendieckTopology.HasSheafCompose (forget₂ CommRingCat RingCat)` is assumed
as a hypothesis throughout this development's topos-level ring theory —
`Stacks.forgetCommRingSheaf`, `Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf`,
`AlgebraicGeometry.RingedToposHom` and `AlgebraicGeometry.ClosedRingedImmersion` all carry it.
The implementation notes of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean` say it is assumed because
deriving it would need a size hypothesis relating the site's hom universe to the universe of
sections.

That is not so, and the repository already contains the reason why:
`AlgebraicGeometry.preservesLimitsOfSize_forget₂_commRingCat_ringCat` proves that
`forget₂ CommRingCat RingCat` preserves limits of *every* size, because it creates them and a
limit of commutative rings exists exactly when the limit of the underlying types does. Feeding
that to `CategoryTheory.hasSheafCompose_of_preservesLimitsOfSize` discharges the hypothesis for
an arbitrary site with no size condition at all.

The existing universe-general limit-preservation proof and canonical
`Stacks.SheafOfModules.Tensor.ringSheaf` constructor also live here. This keeps their
single implementations below ringed sites and derived tensor products in the import graph.

The same holds for `forget RingCat`, which Mathlib's family of corepresentability results for the
forgetful functors of the algebraic categories misses: it is corepresented by the free ring on one
generator, so it preserves limits of every size and the sheaf condition on an arbitrary site.

## Main results

* `Stacks.hasSheafCompose_forget₂_commRingCat`: on any site, and for any universe of sections,
  `forget₂ CommRingCat RingCat` preserves the sheaf condition.
* `RingCat.forgetCorepresentableBy` and `RingCat.forget_isCorepresentable`: the free ring
  `FreeRing PUnit` corepresents `forget RingCat`.
* `Stacks.instHasSheafComposeForgetRingCat`: hence, on any site and for any universe of sections,
  `forget RingCat` preserves the sheaf condition.

## Implementation notes

It is a global `instance`: the class is a `Prop`, so a second witness in scope (a structure
field such as `AlgebraicGeometry.ClosedRingedImmersion.hasSheafComposeForget₂Source`, or a
hypothesis) is definitionally equal to it by proof irrelevance, and instance search never meets
`synthesized instance is not definitionally equal to expression inferred by typing rules`
for it. It replaces the per-site copies that were registered as instances.

It is the general form of `AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat`: that
theorem is this one at `J := X.J` for a ringed site `X`.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe t s u v w

/-- The forgetful functor from commutative rings to rings preserves limits of every size: it
creates limits, and a limit of commutative rings exists exactly when the limit of the
underlying types does. -/
theorem preservesLimitsOfSize_forget₂_commRingCat_ringCat :
    PreservesLimitsOfSize.{t, s} (forget₂ CommRingCat.{w} RingCat.{w}) :=
  { preservesLimitsOfShape := fun {J} _ ↦
      { preservesLimit := fun {F} ↦
          { preserves := fun {c} hc ↦ by
              have : HasLimit (F ⋙ forget CommRingCat.{w}) :=
                ⟨_, isLimitOfPreserves (forget CommRingCat.{w}) hc⟩
              have : Small.{w} (F ⋙ forget CommRingCat.{w}).sections :=
                (Types.hasLimit_iff_small_sections _).mp inferInstance
              have : Small.{w} ((F ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ⋙
                  forget RingCat.{w}).sections :=
                ‹Small.{w} (F ⋙ forget CommRingCat.{w}).sections›
              have : HasLimit (F ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := inferInstance
              exact (preservesLimit_of_createsLimit_and_hasLimit F
                (forget₂ CommRingCat.{w} RingCat.{w})).preserves hc } } }

end AlgebraicGeometry

namespace Stacks

universe w v u

/-- On any site, and for any universe of sections, the sheaf condition for `CommRingCat`-valued
presheaves is preserved by `forget₂ CommRingCat RingCat`. No size hypothesis relating the site
to the universe of sections is needed: the forgetful functor creates limits and preserves them
in every size.

It is a global instance; see the module's implementation
notes. -/
instance hasSheafCompose_forget₂_commRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) :=
  letI : PreservesLimitsOfSize.{v, max u v} (forget₂ CommRingCat.{w} RingCat.{w}) :=
    AlgebraicGeometry.preservesLimitsOfSize_forget₂_commRingCat_ringCat
  hasSheafCompose_of_preservesLimitsOfSize J

end Stacks

namespace Stacks.SheafOfModules.Tensor

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})

/-- The underlying sheaf of (not necessarily commutative) rings of the ringed
site, obtained from the sheaf of commutative rings `O = R`.  `Mod(O)` is
`SheafOfModules (ringSheaf R)`.

The universe `w` of the sections is independent of the two site universes `u` and
`v`: supplying `HasSheafCompose` from `Stacks.hasSheafCompose_forget₂_commRingCat` in the local
context, rather than letting instance search find Mathlib's size-restricted
`hasSheafCompose_of_preservesMulticospan`, is what keeps `w` free. -/
def ringSheaf : Sheaf J RingCat.{w} :=
  letI := Stacks.hasSheafCompose_forget₂_commRingCat.{w, v, u} J
  ⟨R.obj ⋙ forget₂ CommRingCat RingCat,
    ((sheafCompose J (forget₂ CommRingCat RingCat)).obj R).property⟩

/-- The commutative structure of a canonical section ring extends its bundled ring structure. -/
instance ringSheafSectionCommRing (siteObject : Cᵒᵖ) :
    CommRing ((ringSheaf R).obj.obj siteObject) :=
  { ((ringSheaf R).obj.obj siteObject).ring with
    mul_comm := (R.obj.obj siteObject).commRing.mul_comm }

universe moduleUniverse

/-- A module over a canonical section ring retains its action over the commutative sections. -/
instance ringSheafSectionModule (siteObject : Cᵒᵖ)
    (sectionModule : ModuleCat.{moduleUniverse} ((ringSheaf R).obj.obj siteObject)) :
    Module (R.obj.obj siteObject) sectionModule :=
  sectionModule.isModule

/-- A module over the commutative sections retains its action over the canonical section ring. -/
instance ringSheafSectionModuleOfCommRing (siteObject : Cᵒᵖ)
    (sectionModule : ModuleCat.{moduleUniverse} (R.obj.obj siteObject)) :
    Module ((ringSheaf R).obj.obj siteObject) sectionModule :=
  sectionModule.isModule

/-- The canonical ring index carries the existing objectwise monoidal structure. -/
noncomputable instance ringSheafPresheafMonoidalCategory :
    MonoidalCategory (PresheafOfModules.{w} (ringSheaf R).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := R.obj)

/-- The canonical presheaf tensor is symmetric because its section rings are commutative. -/
noncomputable instance ringSheafPresheafSymmetricCategory :
    SymmetricCategory (PresheafOfModules.{w} (ringSheaf R).obj) :=
  PresheafOfModulesOfCommRing.symmetricCategory (R := R.obj)

/-- Tensoring a canonical module presheaf on the left preserves colimits. -/
noncomputable instance ringSheafPresheafTensorLeftPreservesColimits
    (modulePresheaf : PresheafOfModules.{w} (ringSheaf R).obj) :
    PreservesColimitsOfSize.{w, w} (MonoidalCategory.tensorLeft modulePresheaf) := by
  let sectionPresheaf : PresheafOfModules.{w} (R.obj ⋙ forget₂ CommRingCat RingCat) :=
    modulePresheaf
  exact (inferInstance : PreservesColimitsOfSize.{w, w}
    (MonoidalCategory.tensorLeft sectionPresheaf))

/-- Tensoring a canonical module presheaf on the right preserves colimits. -/
noncomputable instance ringSheafPresheafTensorRightPreservesColimits
    (modulePresheaf : PresheafOfModules.{w} (ringSheaf R).obj) :
    PreservesColimitsOfSize.{w, w} (MonoidalCategory.tensorRight modulePresheaf) := by
  let sectionPresheaf : PresheafOfModules.{w} (R.obj ⋙ forget₂ CommRingCat RingCat) :=
    modulePresheaf
  exact (inferInstance : PreservesColimitsOfSize.{w, w}
    (MonoidalCategory.tensorRight sectionPresheaf))

end Stacks.SheafOfModules.Tensor

end

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe w v u

/-- The free ring on one generator corepresents the underlying-set functor on rings: a ring
homomorphism out of `FreeRing PUnit` is exactly the image of the generator. -/
noncomputable def RingCat.forgetCorepresentableBy :
    (forget RingCat.{w}).CorepresentableBy (RingCat.of (FreeRing PUnit.{w + 1})) where
  homEquiv :=
    { toFun := fun f ↦ f.hom (FreeRing.of PUnit.unit)
      invFun := fun r ↦ RingCat.ofHom (FreeRing.lift fun _ ↦ r)
      left_inv := by
        intro f
        apply RingCat.hom_ext
        apply FreeRing.hom_ext
        intro x
        cases x
        simp
      right_inv := fun r ↦ FreeRing.lift_of _ _ }
  homEquiv_comp := by intros; rfl

/-- The forgetful functor `RingCat.{w} ⥤ Type w` is corepresentable, by the free ring on one
generator. This is the `RingCat` member of Mathlib's family of corepresentability results for
the forgetful functors of the algebraic categories. -/
instance RingCat.forget_isCorepresentable : (forget RingCat.{w}).IsCorepresentable :=
  RingCat.forgetCorepresentableBy.isCorepresentable

end

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe w v u
namespace Stacks

/-- On any site, and for any universe of sections, the sheaf condition for `RingCat`-valued
presheaves is preserved by `forget RingCat`. No size hypothesis relating the site to the
universe of sections is needed: the forgetful functor is corepresentable, hence preserves
limits in every size. -/
instance instHasSheafComposeForgetRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget RingCat.{w}) :=
  letI : PreservesLimitsOfSize.{v, max u v} (forget RingCat.{w}) := inferInstance
  hasSheafCompose_of_preservesLimitsOfSize J

end Stacks
end

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Existence of sheafification for presheaves of abelian groups

Presheaves of abelian groups with sections in `Type w` on a site admit a left exact
sheafification as soon as the site is essentially small at `w`; no inequality between `w` and the
universes of the objects and morphisms of the site is required.

## Main results

* `CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall`:
  abelian presheaves with sections in `w` on a site essentially small at `w` can be sheafified.
* `Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat`: the same for sections in a universe
  containing both the objects and the morphisms of the site.
* `CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal`,
  `CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal`: Mathlib's
  plus construction at the universe `max u v` of a site `C : Type u`, `[Category.{v} C]`, for files
  to install as local instances, which instance search then tries first.

## References

* [Stacks Project, Tag 00WI](https://stacks.math.columbia.edu/tag/00WI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.GrothendieckTopology

/-- Presheaves of abelian groups with sections in `Type w` on a site which is essentially small
at `w` admit a sheafification, and it is left exact. Neither the universe of the objects of the
site nor that of its morphisms need be contained in `w`. -/
theorem hasSheafify_addCommGrpCat_of_essentiallySmall.{w, v, u} {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [EssentiallySmall.{w} C] :
    HasSheafify J AddCommGrpCat.{w} :=
  have : HasSheafify ((equivSmallModel.{w} C).inverse.inducedTopology J) AddCommGrpCat.{w} :=
    inferInstance
  hasSheafifyEssentiallySmallSite.{v, w, u, w + 1, w} J _

end CategoryTheory.GrothendieckTopology

end

@[expose] public section

open CategoryTheory

namespace Stacks.Sites.FibredCategory

/-- Abelian groups valued in a universe containing both the objects and the morphisms of a site
admit sheafification on it. -/
theorem hasSheafify_addCommGrpCat.{u, v, t} {E : Type u} [Category.{v} E]
    (K : GrothendieckTopology E) [UnivLE.{u, t}] [UnivLE.{v, t}] :
    HasSheafify K AddCommGrpCat.{t} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall K

end Stacks.Sites.FibredCategory

end

/-!
## Mathlib's plus construction, found in one step

For a site `C : Type u`, `[Category.{v} C]`, Mathlib's plus construction gives
`HasSheafify J AddCommGrpCat.{max u v}` and, through it, `J.WEqualsLocallyBijective
AddCommGrpCat.{max u v}`: these are the hypotheses of `SheafOfModules.instAbelian` at the universe
`max u v`, which is `u` for a small site and `u + 1` for a large one. Mathlib's instances
(`CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover` and
the generic `WEqualsLocallyBijective` instance of `Mathlib.CategoryTheory.Sites.LocallyBijective`)
have up to a dozen hypotheses each, about limits, filtered colimits and the forgetful functor of
`AddCommGrpCat`, so instance search pays for all of them at every goal. The two theorems below
state the conclusions at the universe `max u v` for every site and are proved by `inferInstance`,
so that their terms unfold to Mathlib's. A file where these goals are frequent installs them with
`attribute [local instance high]`, so that instance search tries them before Mathlib's instances
and closes these goals in one step.

They are not global instances. As global instances of priority `high` (tried before Mathlib's),
on Mathlib `6c9a0a07` they broke universe inference in three of the modules that the files
repaired by PR #1623's wave 6 import (`SheafFlatCover`, `CokernelFinitePresentation`,
`LocallyFiniteTorDimension`): instance search applies a theorem stated for an arbitrary site even
while the site of the goal is still a metavariable, which Mathlib's instances do not (their
hypotheses cannot be decided then, so the problem is postponed), and so fixes a module universe
that is still a metavariable to the universe of the site, where those modules want a larger one.
At the default priority one of the three still failed (`CokernelFinitePresentation`, which
`SheafOfModules.toSheaf.{w}` repairs), and with that repair a build of all of `StacksDraft` broke
six modules that build without them: two by the same mismatch of a module universe
(`PseudoCoherent.LocalNature`, `FlatLiftFlatnessEquivalence`), three by kernel or `whnf` timeouts
(`DerivedPushforward.BaseChangeMap`, `TensorComparisonOpen`, `LocallyPrincipalChartScheme`) and
one by a failed instance search (`UniversalQuasiIso`); the same build, made before the other
repairs of wave 6, passed 480 modules that fail without them. Stating them for small and for large
sites separately (universes `u` and `u + 1`, no `max`) broke more modules. They do not apply at a
coefficient universe strictly larger than the site (`AddCommGrpCat.{max u v w}`), where Mathlib's
plus construction does not apply either; the coefficient theorems of
`StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelian` cover that case.
-/

@[expose] public section

namespace CategoryTheory.GrothendieckTopology

universe v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- **Abelian presheaves on a site admit sheafification in the universe of the site**: Mathlib's
plus construction (`inferInstance`), for files to install with `attribute [local instance high]`.

Measured on Mathlib `6c9a0a07` (PR #1623, wave 6): a declaration whose statement is this goal
costs about 700 heartbeats through Mathlib's instance (686 for a small site, 858 for the opens of
a space) and 18 with this theorem as an instance (38 for the opens of a space);
`Abelian (SheafOfModules R)` costs 770 to 950 heartbeats without the two theorems of this section
as instances and 41 to 66 with them. Not a global instance: see the section docstring. -/
theorem hasSheafify_addCommGrpCat_diagonal : HasSheafify J AddCommGrpCat.{max u v} :=
  inferInstance

/-- **Morphisms of abelian presheaves become isomorphisms after sheafification exactly when they
are locally bijective**, in the universe of the site: Mathlib's instance (`inferInstance`), for
files to install with `attribute [local instance high]`.

Measured on Mathlib `6c9a0a07` (PR #1623, wave 6): a declaration whose statement is this goal
costs 800 to 970 heartbeats through Mathlib's instance and 95 to 111 with this theorem as an
instance. Not a global instance: see the section docstring. -/
theorem wEqualsLocallyBijective_addCommGrpCat_diagonal :
    J.WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
  inferInstance

end CategoryTheory.GrothendieckTopology

end

/-!
## A Mathlib instance tried last

Mathlib's `CategoryTheory.hasColimitsEssentiallySmallSite` is an instance, unlike its siblings
`hasLimitsEssentiallySmallSite` and `hasSheafifyEssentiallySmallSite`. Its hypothesis is again a
`HasColimits (Sheaf _ A)` goal, on the small model, which it matches with a fresh universe for
`EssentiallySmall`, so a search that tries it first never returns, and Mathlib tries it before
`Sheaf.instHasColimitsOfSize`. Since Mathlib 6c9a0a07 (`@[to_dual]` on the zero-morphism
instances), `PreservesZeroMorphisms`, `Mono (F.map f)` and `Epi (F.map f)` goals for functors
between sheaf categories reach it through the initial-object instance. Files that import this
file only for this line say so at the import. Delete the line, and those imports, once Mathlib
demotes the instance: on a lemma it would add an instance.
-/

@[expose] public section

attribute [instance 50] CategoryTheory.hasColimitsEssentiallySmallSite

end

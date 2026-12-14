import MSPN.RegularFiber
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Vojta.Noetherian
import OAI.NumberTheory.Transcendence.Deep.Frob.LocalizedStalk
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Base change over the generic point

Flatness along the distinguished fiber follows on stalks. Its projection
to the original total space is dominant as soon as that fiber is nonempty
and the total space is irreducible.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open SheafCuts
noncomputable section

/-- Localizing a base change of a flat map still gives a flat map. -/
theorem flat_localized_pushout {R A B C : Type} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] {f : R →+* A} {g : R →+* B}
    {i : A →+* C} {j : B →+* C} (sq : RingHom.LocalizedPushout f g i j)
    (hg : g.Flat) : i.Flat := by
  let := f.toAlgebra
  let := g.toAlgebra
  let k := RingHom.tensorDesc (R := R) i j sq.comm
  let := k.toAlgebra
  obtain ⟨M, hl⟩ := sq.localization
  have hk : k.Flat := IsLocalization.flat _ M
  have : Module.Flat R B := hg
  have hf : (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  rw [← RingHom.tensorDesc_inl (R := R) sq.comm]
  exact hf.comp hk

variable {X Y B T Z : Scheme.{0}} {p : X ⟶ B} {π : T ⟶ B}
  {g : Y ⟶ X} {u : Y ⟶ T} {y : T}

/-- Base change to a point above the generic point always gives the
stalk flatness needed for the cutting argument. -/
theorem flatOver_of_generic [IsIntegral B] (sq : IsPullback g u p π)
    (hy : π y = genericPoint B) : Through.flatOver u y := by
  intro w hw
  have e : p (g w) = genericPoint B := by
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hw, hy]
  have h := sq.flip.localizedPushout_mapOs' w y (g w) (genericPoint B) hw rfl hy e
  exact flat_localized_pushout h (RingHom.Flat.of_isField (Field.toIsField B.functionField) _)

/-- A nonempty fiber at a point over the generic base point dominates
the original irreducible total space. -/
theorem dominant_of_generic [IrreducibleSpace B] [IrreducibleSpace X]
    (sq : IsPullback g u p π) (hy : π y = genericPoint B)
    {l : Z ⟶ Y} {h : Z ⟶ Spec (T.residueField y)}
    (fib : IsPullback l h u (T.fromSpecResidueField y)) (z : Z) :
    IsDominant (l ≫ g) := by
  have H := fib.paste_horiz sq
  have e : (T.fromSpecResidueField y ≫ π) (h z) = genericPoint B := by
    rw [Scheme.Hom.comp_apply, T.fromSpecResidueField_apply, hy]
  have he : p ((l ≫ g) z) = genericPoint B := by
    rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply, e]
  have hp : p (genericPoint X) = genericPoint B := by
    have hs := (genericPoint_specializes ((l ≫ g) z)).map p.continuous
    rw [he] at hs
    exact (Specializes.antisymm hs (genericPoint_specializes _)).eq
  have hr : Set.range (l ≫ g) = p ⁻¹' Set.range (T.fromSpecResidueField y ≫ π) := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback H.flip Set.univ
  constructor
  intro x
  apply (genericPoint_specializes x).mem_closed isClosed_closure
  apply subset_closure
  rw [hr]
  exact ⟨h z,e.trans hp.symm⟩

/-- The map to the extended base and its Cartesian square are forced by
the scalar extension squares of the base and original total space. -/
theorem exists_induced_pullback {S K : Scheme.{0}} {f : K ⟶ S}
    {q : Y ⟶ K} {r : T ⟶ K} {a : X ⟶ S} {b : B ⟶ S}
    (base : IsPullback π r b f) (total : IsPullback g q a f)
    (comm : p ≫ b = a) :
    ∃ u : Y ⟶ T, IsPullback g u p π ∧ u ≫ r = q := by
  obtain ⟨u,hu,hq⟩ := base.exists_lift (g ≫ p) q (by rw [Category.assoc,comm,total.w])
  refine ⟨u,IsPullback.of_bot ?_ hu.symm base,hq⟩
  rw [hq,comm]
  exact total

theorem noetherian_of_pullback {S K : Scheme.{0}} {f : K ⟶ S}
    {q : Y ⟶ K} {a : X ⟶ S} [LocallyOfFiniteType a] [QuasiCompact a]
    [AlgebraicGeometry.IsNoetherian K] (total : IsPullback g q a f) :
    AlgebraicGeometry.IsNoetherian Y := by
  have : LocallyOfFiniteType q := MorphismProperty.of_isPullback total inferInstance
  have : QuasiCompact q := MorphismProperty.of_isPullback total inferInstance
  exact OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q

/-- Smoothness on the generic fiber in characteristic zero. -/
theorem smoothAt_over_generic {k : Type} [Field k] [CharZero k]
    [IsIntegral B] (b : B ⟶ Sp k) [LocallyOfFiniteType b]
    [Smooth (p ≫ b)] {x : X} (hx : p x = genericPoint B) : p.SmoothAt x := by
  have : IsField (B.Os (p x)) := by rw [hx]; exact Field.toIsField B.functionField
  let := this.toField
  let := (b.pt (B.ptOs (p x))).toRingHom.toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap k (B.Os (p x))).injective
  have := ((p ≫ b).smoothAt x).isRegularLocalRing
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := locallyOfFiniteType_of_comp p b
  have hp := p.fpAt x
  exact ⟨hp,.of_regular hp.essFiniteType⟩

/-- The distinguished scalar-extended fiber is reduced, even if no
smoothness statement is supplied for the entire morphism to the base. -/
theorem reduced_of_generic {k : Type} [Field k] [CharZero k]
    [IsIntegral B] (b : B ⟶ Sp k) [LocallyOfFiniteType b] [Smooth (p ≫ b)]
    (sq : IsPullback g u p π) (hy : π y = genericPoint B)
    {l : Z ⟶ Y} {h : Z ⟶ Spec (T.residueField y)}
    (fib : IsPullback l h u (T.fromSpecResidueField y)) :
    AlgebraicGeometry.IsReduced Z := by
  have H := fib.paste_horiz sq
  have : Smooth h := by
    apply Scheme.Hom.smooth_iff_forall_smoothAt.mpr
    intro z
    apply Scheme.Hom.SmoothAt.baseChange H
    apply smoothAt_over_generic b
    rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, T.fromSpecResidueField_apply, hy]
  exact Smooth.isReduced h

/-- The scalar-extended base is regular over its original generic point. -/
theorem regular_of_generic {K : Type} [Field K] [IsIntegral B]
    (b : B ⟶ Sp ℚ) [LocallyOfFiniteType b] (p : T ⟶ Sp K) {f : Sp K ⟶ Sp ℚ}
    (sq : IsPullback π p b f) (hy : π y = genericPoint B) :
    IsRegularLocalRing (T.Os y) := by
  have hm : IsMax (π y) := by
    rw [hy]
    exact fun {z} _ => genericPoint_specializes z
  exact (Scheme.Hom.SmoothAt.baseChange sq (b.smoothAt_of_isMax hm)).isRegularLocalRing

theorem closed_of_section {K : Type} [Field K] (p : T ⟶ Sp K)
    (x : T.pt K) (hx : x.hom ≫ p = 𝟙 _) : IsClosed ({x.support} : Set T) := by
  have : IsClosedImmersion x.hom := isClosedImmersion_of_comp_eq_id p _ hx
  have e : Set.range x.hom = {x.support} :=
    Set.range_eq_singleton fun z => congrArg x.hom (Subsingleton.elim z _)
  rw [← e]
  exact x.hom.isClosedEmbedding.isClosed_range

theorem affine_of_scalar_extension {K : Type} [Field K]
    {b : B ⟶ Sp ℚ} {p : T ⟶ Sp K} {f : Sp K ⟶ Sp ℚ}
    (sq : IsPullback π p b f) : IsAffineHom π :=
  MorphismProperty.of_isPullback sq.flip inferInstance

/-- A generic K-valued point of B gives a *closed* K-rational regular
point of the scalar extension. The dimension used for cuts can now
be taken to be the finrank of its cotangent space by definition. -/
theorem exists_generic_point {K : Type} [Field K] [IsIntegral B]
    (b : B ⟶ Sp ℚ) [LocallyOfFiniteType b] (p : T ⟶ Sp K) {f : Sp K ⟶ Sp ℚ}
    (sq : IsPullback π p b f) (w : B.pt K) (hw : w.support = genericPoint B) :
    ∃ x : T.pt K, π.pt x = w ∧ (p.pt x).toRingHom = RingHom.id K ∧
      π x.support = genericPoint B ∧ IsClosed ({x.support} : Set T) ∧
      IsRegularLocalRing (T.Os x.support) := by
  have e : w.hom ≫ b = 𝟙 (Sp K) ≫ f := by
    rw [Category.id_comp,← Sp.map_pre (w.hom ≫ b),← Sp.map_pre f]
    exact congrArg Sp.map (Subsingleton.elim _ _)
  obtain ⟨a,ha,ha'⟩ := sq.exists_lift w.hom (𝟙 _) e
  let x : T.pt K := ⟨a⟩
  have h : π.pt x = w := Scheme.pt.ext ha
  have h' : π x.support = genericPoint B := by
    rw [← Scheme.pt.support_pt, h, hw]
  refine ⟨x,h,?_,h',closed_of_section p x ha',regular_of_generic b p sq h'⟩
  change Sp.pre (a ≫ p) = _
  rw [ha', ← Sp.map_id, Sp.pre_map]

end
end MSPN

import MSPN.IsolatedCut
import MSPN.IdealAt
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # A distinguished fiber inside a scheme-theoretic base cut -/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry IsLocalRing OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section
variable {B X : Scheme.{0}} (p : X ⟶ B) (D : B.IdealSheafData) (y : B)

theorem noetherian_cut [AlgebraicGeometry.IsNoetherian B] :
    AlgebraicGeometry.IsNoetherian D.subscheme := by
  have hl : IsLocallyNoetherian D.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have hc : CompactSpace D.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace D.subschemeι
  exact AlgebraicGeometry.IsNoetherian.mk

theorem isField_of_maximal {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S)
    (hf : Function.Surjective f) (he : RingHom.ker f = maximalIdeal R) : IsField S := by
  rw [isField_iff_maximalIdeal_eq,eq_bot_iff]
  intro a ha
  obtain ⟨r,rfl⟩ := hf a
  have hr : r ∈ maximalIdeal R := fun h => ha (h.map f)
  rw [← he] at hr
  exact hr

theorem clopen_preimage [AlgebraicGeometry.IsNoetherian B] (hy : IsClosed ({y} : Set B))
    (he : idealAt D y = maximalIdeal (O y)) :
    IsClopen (D.subschemeι ⁻¹' {y}) := by
  have hyD : y ∈ Set.range D.subschemeι := by
    by_contra hn
    rw [D.range_subschemeι] at hn
    exact (inferInstance : (maximalIdeal (O y)).IsMaximal).ne_top (he.symm.trans ((idealAt_top_iff D y).mpr hn))
  obtain ⟨z,rfl⟩ := hyD
  have : AlgebraicGeometry.IsNoetherian D.subscheme := noetherian_cut D
  have eq : D.subschemeι ⁻¹' {D.subschemeι z} = ({z} : Set D.subscheme) := by
    ext a
    exact D.subschemeι.isClosedEmbedding.injective.eq_iff
  rw [eq]
  apply clopen_of_field_stalk z (eq ▸ hy.preimage D.subschemeι.continuous)
  apply isField_of_maximal (D.subschemeι.stalkMap z).hom (D.subschemeι.stalkMap_surjective z)
  exact (idealAt_image D z).symm.trans he

/-- The open has *all* points of the inverse image of y. -/
theorem fiber_clopen [AlgebraicGeometry.IsNoetherian B] (hy : IsClosed ({y} : Set B))
    (he : idealAt D y = maximalIdeal (O y)) :
    IsClopen (((D.comap p).subschemeι ≫ p) ⁻¹' {y}) := by
  let f := Scheme.IdealSheafData.subschemeMap (D.comap p) D p (D.le_map_comap p)
  have h : f ≫ D.subschemeι = (D.comap p).subschemeι ≫ p :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  rw [← h]
  exact (clopen_preimage D y hy he).preimage f.continuous

end
end MSPN.SheafCuts

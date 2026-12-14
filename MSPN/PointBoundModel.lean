import MSPN.PointBound
import OAI.NumberTheory.Vojta.Geometry.Birational.Resolution

/-!
# Field recovery on resolutions of embedded models

The tuple projection takes values in projective space over ℤ. A closed
embedding of the unresolved model over ℚ followed by restriction of
scalars has surjective maps on stalks. The resolution is an isomorphism
on a dense open, so the generic residue-field criterion applies.
-/
namespace MSPN
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical nonZeroDivisors
noncomputable section

namespace PointField

theorem forget_rational (Y : Scheme.{0}) :
    IsPreimmersion (prod.snd : Sp ℚ ⨯ Y ⟶ Y) := by
  have ht : IsPreimmersion (terminal.from (Sp ℚ)) := by
    have he : IsPreimmersion (Sp.map (algebraMap ℤ ℚ)) :=
      IsPreimmersion.of_isLocalization (nonZeroDivisors ℤ)
    rw [Subsingleton.elim (terminal.from (Sp ℚ)) (Sp.map (algebraMap ℤ ℚ) ≫
      (specZIsTerminal.uniqueUpToIso terminalIsTerminal).hom)]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @IsPreimmersion)
    (IsPullback.of_hasBinaryProduct' _ _) ht

theorem generic_of_birat {X Y W : Scheme.{0}} [IsIntegral X]
    {r : X ⟶ W} (hr : Birat r) (i : W ⟶ Y) [SurjectiveOnStalks i] :
    Function.Surjective ((r ≫ i).mapRes (genericPoint X)) := by
  obtain ⟨U,u,hu,hud,hur,_⟩ := hr
  have h : SurjectiveOnStalks (u ≫ r ≫ i) := by rw [← Category.assoc]; infer_instance
  obtain ⟨a,ha⟩ := Dense.nonempty u.denseRange
  obtain ⟨t,ht⟩ := (genericPoint_specializes a).mem_open u.isOpenMap.isOpen_range ha
  rw [← ht]
  intro x
  obtain ⟨s,hs⟩ := ((u ≫ r ≫ i).bijective_mapRes t).surjective (u.mapRes t x)
  exact ⟨s,(u.bijective_mapRes t).injective ((RingHom.congr_fun
    (Scheme.Hom.comp_mapRes u (r ≫ i) t) s).symm.trans hs)⟩

/-- A birational resolution of an embedded ℚ-model has unchanged generic
residue field under projection to the absolute ambient scheme. -/
theorem generic_of_relative {X Y W : Scheme.{0}} [IsIntegral X]
    {r : X ⟶ W} (hr : Birat r) (i : W ⟶ Sp ℚ ⨯ Y) [IsPreimmersion i]
    (π : X ⟶ Sp ℚ) (f : X ⟶ Y) (he : r ≫ i = prod.lift π f) :
    Function.Surjective (f.mapRes (genericPoint X)) := by
  have := forget_rational Y
  have h := generic_of_birat hr (i ≫ prod.snd)
  rwa [← Category.assoc,he,prod.lift_snd] at h

end PointField

namespace OpenProduct
variable {Z W B : Scheme.{0}} {n a q Q j : ℕ} {H A Δ : B.Line}
  (R : OpenProduct H A Δ n a q Q j)

/-- Projection to the code together with the original tuple, over ℚ. -/
def relativeProjection := prod.lift R.Y.π R.projection

theorem generic_of_model {r : R.Y.X ⟶ W} (hr : Birat r)
    (i : W ⟶ Sp ℚ ⨯ PSpace (∀ t : Option (Fin n), Fin (tupleDim a q t + 1)))
    [IsPreimmersion i] (he : r ≫ i = R.relativeProjection) :
    Function.Surjective (R.projection.mapRes (genericPoint R.Y.X)) :=
  PointField.generic_of_relative hr i R.Y.π R.projection he

/-- It suffices that the Segre projection over ℚ is birational onto
its scheme-theoretic image. -/
theorem generic_of_image (h : Birat R.relativeProjection.toImage) :
    Function.Surjective (R.projection.mapRes (genericPoint R.Y.X)) :=
  R.generic_of_model h _ R.relativeProjection.toImage_imageι

/-- Apply the open recovery theorem directly to a log resolution of a
closed model over ℚ. -/
theorem exists_marked_open_of_resolution (φ : Z ⟶ R.Y.X) [IsDominant φ]
    {r : R.Y.X ⟶ W} {D : Set W}
    (i : W ⟶ Sp ℚ ⨯ PSpace (∀ t : Option (Fin n), Fin (tupleDim a q t + 1)))
    [IsClosedImmersion i] (hr : Resolves (i ≫ prod.fst) D r)
    (he : r ≫ i = R.relativeProjection) :
    ∃ V : Z.Opens, (V : Set Z).Nonempty ∧
      ∀ {K : Type} [Field K] (p : R.Y.X.pt K) (y : Z), y ∈ V → p.support = φ y →
        ∀ (base : MSPN.Pt K a) (v : Fin n → MSPN.Pt K q),
        R.base.Realizes p.hom base.rep → (∀ t, (R.P t).Realizes p.hom (v t).rep) →
        p.evalField = Subfield.closure (PointField.ratios (joined base v) : Set K) :=
  R.exists_marked_open φ (R.generic_of_model hr.birat i he)

end OpenProduct
end
end MSPN

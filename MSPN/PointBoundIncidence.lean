import MSPN.PointBoundModel
import MSPN.GeoPower
import MSPN.PairLift

/-! # Field control for all markings on a common nonempty open of a power -/
namespace MSPN.OpenProduct
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {B Z Y : Scheme.{0}} {H M Δ : B.Line} {N d D k n m a j : ℕ}
  {s : ∀ i, Large N d D i} {C : Core s} {c : Fin k → LimitField s}
  {L : Normalized C c} {E : PairLift C} {side : Bool}
  (R : OpenProduct H M Δ n a L.q ((d^C.period)^m) j)
  (e : Fin (a+1) ≃ Fin k) (hc : c ∘ e ≠ 0) (F : Factor (E.P.systems side))
  {π : F.X ⟶ Sp (LimitField s)} {r : Z ⟶ Sp (LimitField s)}
  (A : GeoPower π r n) (h : ∀ t, (F.m t).hom ≫ π = 𝟙 (Sp (LimitField s)))

theorem power_points (i : Z ⟶ R.Y.X) [IsDominant i]
    (hir : Birat R.relativeProjection.toImage) (t : E.P.X → L.T)
    (hb : ∀ z, R.base.Realizes (i.pt (A.mark h z)).hom
      (Projectivization.mk (LimitField s) (c ∘ e) hc).rep)
    (hp : ∀ z j, (R.P j).Realizes (i.pt (A.mark h z)).hom (t (z j)).val.rep)
    (hg : ∀ z j, (R.G j).Realizes (i.pt (A.mark h z)).hom (L.g^[m] (t (z j)).val).rep) :
    ∃ V : Z.Opens, (V : Set Z).Nonempty ∧
      ∀ z, (A.mark h z).support ∈ V → ∃ v : Fin n → L.T,
      let x := i.pt (A.mark h z)
      x.evalField ≤ Subfield.closure
        (PointField.ratios (joined (Projectivization.mk _ (c ∘ e) hc)
          (fun j => (v j).val)) : Set (LimitField s)) ∧
      R.base.Realizes x.hom (Projectivization.mk (LimitField s) (c ∘ e) hc).rep ∧
      (∀ j, (R.P j).Realizes x.hom (v j).val.rep) ∧
      (∀ j, (R.G j).Realizes x.hom (L.g^[m] (v j).val).rep) := by
  obtain ⟨V,hn,hv⟩ := R.exists_marked_open i (R.generic_of_image hir)
  refine ⟨V,hn,fun z hz => ⟨fun j => t (z j),?_,hb z,hp z,hg z⟩⟩
  exact (hv (i.pt (A.mark h z)) _ hz rfl (Projectivization.mk _ _ hc)
    (fun j => (t (z j)).val) (hb z) (hp z)).le

/-- Same result in the parenthesization used by the resolved fiber. -/
theorem power_points_comp (l : Z ⟶ Y) (g : Y ⟶ R.Y.X) [IsDominant (l ≫ g)]
    (hir : Birat R.relativeProjection.toImage) (t : E.P.X → L.T)
    (hb : ∀ z, R.base.Realizes ((l ≫ g).pt (A.mark h z)).hom
      (Projectivization.mk (LimitField s) (c ∘ e) hc).rep)
    (hp : ∀ z j, (R.P j).Realizes ((l ≫ g).pt (A.mark h z)).hom (t (z j)).val.rep)
    (hg : ∀ z j, (R.G j).Realizes ((l ≫ g).pt (A.mark h z)).hom (L.g^[m] (t (z j)).val).rep) :
    ∃ V : Z.Opens, (V : Set Z).Nonempty ∧
      ∀ z, (A.mark h z).support ∈ V → ∃ v : Fin n → L.T,
      let x : R.Y.X.pt (LimitField s) := ⟨((A.mark h z).hom ≫ l) ≫ g⟩
      x.evalField ≤ Subfield.closure
        (PointField.ratios (joined (Projectivization.mk _ (c ∘ e) hc)
          (fun j => (v j).val)) : Set (LimitField s)) ∧
      R.base.Realizes x.hom (Projectivization.mk (LimitField s) (c ∘ e) hc).rep ∧
      (∀ j, (R.P j).Realizes x.hom (v j).val.rep) ∧
      (∀ j, (R.G j).Realizes x.hom (L.g^[m] (v j).val).rep) := by
  obtain ⟨V,hn,hv⟩ := R.power_points (E := E) (L := L) (side := side) (m := m)
    e hc F A h (l ≫ g) hir t hb hp hg
  refine ⟨V,hn,fun z hz => ?_⟩
  obtain ⟨v,hv'⟩ := hv z hz
  refine ⟨v,?_⟩
  rw [Scheme.pt.pt_comp] at hv'
  exact hv'

end
end MSPN.OpenProduct

import MSPN.GenericClosure
import MSPN.GeoMarks
import MSPN.PointBoundIncidence
import MSPN.AdjointPair
import MSPN.FlatProduct

/-! # Passing from a product over the generic code to the cut construction -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {side : Bool} {F : RealizedFactor (E.P.systems side)} {A : PairLift.GeoMarks E L}

structure GenericProduct (B : CodeBase (c ∘ e)) (Δ : B.B.Line)
    (A : PairLift.GeoMarks E L) (F : RealizedFactor (E.P.systems side)) (n m j : ℕ) where
  R : OpenProduct B.H B.H Δ n a L.q ((d^C.period)^m) j
  over : R.p ≫ B.G.b = R.Y.π
  bir : Birat R.relativeProjection.toImage
  code : PSpace.HasCoords (R.p ≫ B.map) R.base.coords
  Z : Scheme.{0}
  r : Z ⟶ Sp (LimitField s)
  i : Z ⟶ R.Y.X
  fiber : IsPullback i r R.p B.G.w.hom
  pow : GeoPower F.π r n
  line : (∏ j, (pow.p j).lineMap F.F.L).Isomorphic (i.lineMap (R.ω * R.orig))
  orig : ∀ z j, (R.P j).Realizes (i.pt (pow.mark F.rat z)).hom (A.t (z j)).val.rep
  image : ∀ z j, (R.G j).Realizes (i.pt (pow.mark F.rat z)).hom (L.g^[m] (A.t (z j)).val).rep

namespace GenericProduct
variable (P : GenericProduct B Δ A F n m j)

set_option maxHeartbeats 1800000 in
include P in
theorem flat (hc : c ∘ e ≠ 0) :
    Nonempty (FlatProduct E L B.H B.H Δ B.G.π B.G.x.support n m j side) := by
  let Y := pullback P.R.Y.π B.G.f
  let g : Y ⟶ P.R.Y.X := pullback.fst P.R.Y.π B.G.f
  let q : Y ⟶ Sp (LimitField s) := pullback.snd P.R.Y.π B.G.f
  have bc : IsPullback g q P.R.Y.π B.G.f := IsPullback.of_hasPullback _ _
  have := noetherian_of_pullback bc
  obtain ⟨u,sq,hq⟩ := exists_induced_pullback B.G.sq bc P.over
  obtain ⟨l,h,hfib,hl,hq'⟩ := B.G.exists_fiber sq hq P.fiber
  have hs : Smooth (P.R.p ≫ B.G.b) := by rw [P.over]; infer_instance
  have red := reduced_of_generic B.G.b sq B.G.generic hfib
  have dom := dominant_of_generic sq B.G.generic hfib
    (P.pow.mark F.rat (fun _ => Classical.arbitrary E.P.X)).support
  have hb (z : Fin n → E.P.X) : P.R.base.Realizes
      ((l ≫ g).pt (P.pow.mark F.rat z)).hom
      (Projectivization.mk (LimitField s) (c ∘ e) hc).rep := by
    rw [hl]
    exact B.realizes_on_fiber P.fiber P.code _ (P.pow.mark_base F.rat z) hc
  obtain ⟨V,hV,hpt⟩ := P.R.power_points_comp (L := L) (E := E) (side := side) (m := m)
    e hc F.F P.pow F.rat l g P.bir A.t hb (by rw [hl]; exact P.orig) (by rw [hl]; exact P.image)

  refine ⟨{
    a := a, e := e, hc := hc, R := P.R, Y := Y, g := g, q := q, f := B.G.f, bc := bc
    u := u, comm := sq.w.symm, flat := flatOver_of_generic sq B.G.generic
    Z := P.Z, l := l, h := h, fiber := hfib, dom := dom
    F := F.F, cont := F.cont, P := P.pow.product (F := F.F) F.rat
    iso := ?_, rat := ?_, dense := P.pow.dense F.rat F.dense
    V := V, inhabited := hV, points := hpt }⟩
  · have h' := P.line
    rw [← hl,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at h'
    exact h'
  · intro z
    rw [hq']
    exact P.pow.rational F.rat z

end GenericProduct
end
end MSPN

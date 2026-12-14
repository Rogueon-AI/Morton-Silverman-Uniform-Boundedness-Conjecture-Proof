import MSPN.TransportFiber
import MSPN.OpenProduct
import MSPN.ProductFiber

/-! # The spread of a flat family with a prescribed geometric fiber -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open SheafCuts SectionHeight
open scoped Classical
noncomputable section

variable {B T : Scheme.{0}} {H A Δ : B.Line} {b N d D k n m a j : ℕ}
  {s : ∀ i, Large N d D i} {C : Core s} {c : Fin k → LimitField s}
  {L : Normalized C c} {E : PairLift C}
  {side : Bool} {π : T ⟶ B} {y : T}

theorem PairData.system_ne {K : Type} [Field K] {p q r : ℕ}
    (P : PairData K p q r) (side : Bool) (x : P.X) : (P.systems side).v x ≠ 0 := by
  cases side
  · exact Function.ne_iff.mpr (exists_eval_ne_zero P.u P.hU x)
  · have hw : GeneratesAtPoints P.W := by
      intro z
      obtain ⟨u,hu⟩ := P.hU z
      obtain ⟨v,hv⟩ := P.hV z
      exact ⟨⟨_,(P.hL v.val).mp v.property u⟩,mul_ne_zero hv hu⟩
    exact Function.ne_iff.mpr (exists_eval_ne_zero P.w hw x)

/-- The input mentions the original fiber and one-factor sections.
There is no cut, cohomology input, or tuple interpolation assumption. -/
structure FlatProduct (E : PairLift C) (L : Normalized C c)
    (H A Δ : B.Line) (π : T ⟶ B) (y : T) (n m j : ℕ) (side : Bool) where
  a : ℕ
  e : Fin (a+1) ≃ Fin k
  hc : c ∘ e ≠ 0
  R : OpenProduct H A Δ n a L.q ((d^C.period)^m) j
  Y : Scheme.{0}
  [noeth : AlgebraicGeometry.IsNoetherian Y]
  g : Y ⟶ R.Y.X
  q : Y ⟶ sp (LimitField s)
  f : sp (LimitField s) ⟶ sp ℚ
  bc : IsPullback g q R.Y.π f
  u : Y ⟶ T
  comm : u ≫ π = g ≫ R.p
  flat : Through.flatOver u y
  Z : Scheme.{0}
  [red : AlgebraicGeometry.IsReduced Z]
  l : Z ⟶ Y
  h : Z ⟶ Spec (T.residueField y)
  fiber : IsPullback l h u (T.fromSpecResidueField y)
  [dom : IsDominant (l ≫ g)]
  F : Factor (E.P.systems side)
  cont : Continuous fun x => (F.m x).support
  P : FactorProduct F Z n
  iso : P.external.Isomorphic (l.lineMap (g.lineMap (R.ω * R.orig)))
  rat : ∀ z, ((l ≫ q).pt (P.w z)).toRingHom = RingHom.id (LimitField s)
  dense : DenseRange fun z => (P.w z).support
  V : Z.Opens
  inhabited : (V : Set Z).Nonempty
  points : ∀ z, (P.w z).support ∈ V → ∃ t : Fin n → L.T,
    let x : R.Y.X.pt (LimitField s) := ⟨((P.w z).hom ≫ l) ≫ g⟩
    x.evalField ≤ Subfield.closure
      (PointField.ratios (joined (Projectivization.mk _ (c ∘ e) hc)
        (fun i => (t i).val)) : Set (LimitField s)) ∧
    R.base.Realizes x.hom (Projectivization.mk (LimitField s) (c ∘ e) hc).rep ∧
    (∀ i, (R.P i).Realizes x.hom (t i).val.rep) ∧
    (∀ i, (R.G i).Realizes x.hom (L.g^[m] (t i).val).rep)

attribute [instance] FlatProduct.noeth FlatProduct.red FlatProduct.dom

namespace FlatProduct
variable (M : FlatProduct E L H A Δ π y n m j side)

def raise (L' : B.Line) (h' : L'.GloballyGenerated) :
    FlatProduct E L H (A*L') Δ π y n m j side where
  a := M.a
  e := M.e
  hc := M.hc
  R := M.R.raise L' h'
  Y := M.Y
  g := M.g
  q := M.q
  f := M.f
  bc := M.bc
  u := M.u
  comm := M.comm
  flat := M.flat
  Z := M.Z
  l := M.l
  h := M.h
  fiber := M.fiber
  dom := M.dom
  F := M.F
  cont := M.cont
  P := M.P
  iso := M.iso
  rat := M.rat
  dense := M.dense
  V := M.V
  inhabited := M.inhabited
  points := M.points

theorem support_continuous :
    @Continuous _ _ (slices (Fin n) E.P.X) _ (fun z => (M.P.w z).support) := by
  apply (continuous_slice_iff _).mpr
  intro z i
  have e : (fun t => (M.P.w (Function.update z i t)).support) =
      (fun t => ((M.P.d z i).pt (M.F.m t)).support) := funext fun t =>
    congrArg Scheme.pt.support (M.P.update z i t).symm
  have hc : Continuous (fun t => (M.P.w (Function.update z i t)).support) := by
    rw [e]
    exact (M.P.d z i).continuous.comp M.cont
  convert hc using 1
  funext a
  congr 3
  all_goals exact Subsingleton.elim _ _

set_option maxHeartbeats 1200000 in
include M in
theorem construct [IsIntegral B] (price : BaseCharge H A Δ b) (hgen : π y = genericPoint B) (cut : CanCut (π.lineMap A) y b) :
    Nonempty (ProductFiber L price n m j (E.P.systems side)) := by
  have he : M.u.lineMap (π.lineMap A) = M.g.lineMap (M.R.resolve price).axis := by
    have h := congrArg (fun f : M.Y ⟶ B => f.lineMap A) M.comm
    simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at h
    exact h
  obtain ⟨D,v,hv⟩ := cut M.u M.flat _ he
  have gen (z : M.Z) : M.R.p (M.g (M.l z)) = genericPoint B := by
    have hh : M.u (M.l z) = y :=
      (congrArg (fun f : M.Z ⟶ T => f z) M.fiber.w).trans (T.fromSpecResidueField_apply y (M.h z))
    have h : π (M.u (M.l z)) = M.R.p (M.g (M.l z)) :=
      congrArg (fun f : M.Y ⟶ B => f (M.l z)) M.comm
    rw [← h,hh,hgen]
  have comp := M.iso.trans (M.R.fiber_line price M.g M.l gen)
  obtain ⟨G,w,hw⟩ := FactorProduct.from_product M.q D v hv M.fiber M.P comp
    (E.P.grid side) M.rat M.dense
  let _ := slices (Fin n) E.P.X
  let _ := slice_irreducible (I := Fin n) (X := E.P.X)
  let ψ := fun z => (M.P.w z).support
  let φ := (M.l ≫ M.g) ∘ ψ
  let U := ψ ⁻¹' (M.V : Set M.Z)
  have ho : IsOpen U := M.V.isOpen.preimage M.support_continuous
  have hc : Continuous φ := (M.l ≫ M.g).continuous.comp M.support_continuous
  have hd : DenseRange φ := (M.l ≫ M.g).denseRange.comp M.dense (M.l ≫ M.g).continuous
  have hn : U.Nonempty := M.dense.exists_mem_open M.V.isOpen M.inhabited
  refine ⟨⟨M.a,M.e,M.hc,(M.R.resolve price),M.Y,M.g,M.q,M.f,M.bc,D,G,U,ho,φ,hc.continuousOn,
    hd.dense_image hc (ho.dense hn),fun z _ i => E.P.system_ne side (z i),?_⟩⟩
  intro z hz
  obtain ⟨t,hf,hb,hp,hg⟩ := M.points z hz
  refine ⟨w z,t,(hw z).1,?_⟩
  rw [(hw z).2]
  exact ⟨rfl,hf,hb,hp,hg,M.R.generic_outside price _ (gen (ψ z))⟩

end FlatProduct
end
end MSPN

import MSPN.GenericProduct
import MSPN.GenericCanonical
import MSPN.GeoCanonical
import MSPN.OmegaIso

/-! # The canonical and hyperplane comparisons on the geometric power -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {side : Bool} {F : RealizedFactor (E.P.systems side)} {A : PairLift.GeoMarks E L}

namespace SectionHeight.System
open OAI.NumberTheory.Vojta.Comparison
variable {X : Scheme.{0}} {ι K : Type} [Field K] {S : SectionHeight.System X ι}
  {p : X ⟶ PSpace ι}

theorem line_of_coords {I : X.Line} (h : Represents I S.L) (hp : PSpace.HasCoords p S.coords) :
    I.Isomorphic (p.lineMap (PSpace.O1 ι)) := by
  obtain ⟨L,e,hb⟩ := present_coords S.line S.b
  have hr : Represents L S.L := ⟨e⟩
  apply (h.isomorphic hr).trans
  apply LineBundle.Isomorphic.symm
  apply hp.lineMap_isomorphic
  intro i
  unfold coords
  rw [← hb]
  exact raw_reg e (S.s i)

theorem realizes_of_coords (hp : PSpace.HasCoords p S.coords)
    (x : X.pt K) {v : ι → K} (hv : PSpace.Rep (p.pt x) v) : S.Realizes x.hom v := by
  obtain ⟨u,hu⟩ := hv.exists_unit_smul (hp.rep x)
  exact ⟨u.val,u.ne_zero,funext fun j => (S.coords_eval x j).symm.trans (congrFun hu.symm j)⟩

end SectionHeight.System

theorem line_iso_prod {X : Scheme.{0}} {ι : Type} (U : Finset ι) {H J : ι → X.Line}
    (h : ∀ i, (H i).Isomorphic (J i)) :
    (∏ i ∈ U, H i).Isomorphic (∏ i ∈ U, J i) := by
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .refl _
  | insert i U hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

/-- A compactification only needs agreement of morphisms and the
untwisted original divisor. All base, marked and adjoint comparisons
are derived after restriction. -/
structure PowerClosure {q : ℕ} (B : CodeBase (c ∘ e)) (Δ : B.B.Line)
    {V Z : Scheme.{0}} {π : V ⟶ Sp (LimitField s)} {r : Z ⟶ Sp (LimitField s)}
    (P : GeoPower π r n) (φ ψ : V ⟶ PSpace (Fin (q+1))) (m j : ℕ)
    (d₀ : ℕ) where
  R : OpenProduct B.H B.H Δ n a q (d₀^m) j
  over : R.p ≫ B.G.b = R.Y.π
  bir : Birat R.relativeProjection.toImage
  code : PSpace.HasCoords (R.p ≫ B.map) R.base.coords
  i : Z ⟶ R.Y.X
  fiber : IsPullback i r R.p B.G.w.hom
  orig : R.orig.Isomorphic (∏ h, R.original h ^ j)
  p : Fin n → (R.Y.X ⟶ PSpace (Fin (q+1)))
  g : Fin n → (R.Y.X ⟶ PSpace (Fin (q+1)))
  src : ∀ h, PSpace.HasCoords (p h) (R.P h).coords
  dst : ∀ h, PSpace.HasCoords (g h) (R.G h).coords
  hp : ∀ h, i ≫ p h = P.p h ≫ φ
  hg : ∀ h, i ≫ g h = P.p h ≫ ψ

namespace PowerClosure
variable {V Z : Scheme.{0}} {π : V ⟶ Sp (LimitField s)} {r : Z ⟶ Sp (LimitField s)}
   {P : GeoPower π r n} {q d₀ : ℕ} {φ ψ : V ⟶ PSpace (Fin (q+1))}
   (W : PowerClosure B Δ P φ ψ m j d₀)

theorem restriction [IsIntegral V] [Smooth π] {J : V.Line}
    (he : (canonical π * (φ.lineMap (PSpace.O1 _))^j).Isomorphic J) :
    (∏ h, (P.p h).lineMap J).Isomorphic (W.i.lineMap (W.R.ω * W.R.orig)) := by
  have hk := P.canonical_product.symm.trans
    ((B.G.canonical_fiber W.over W.fiber).trans (W.R.omega_iso.symm.pull W.i))
  have h (i : Fin n) :
      ((P.p i).lineMap (φ.lineMap (PSpace.O1 _))).Isomorphic (W.i.lineMap (W.R.original i)) := by
    have hi := (SectionHeight.System.line_of_coords (W.R.origRep i) (W.src i)).symm.pull W.i
    rw [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,W.hp,
      Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at hi
    exact hi
  apply (line_iso_prod Finset.univ (fun i => he.symm.pull (P.p i))).trans
  simp only [map_mul,Finset.prod_mul_distrib,map_pow]
  apply hk.mul
  apply LineBundle.Isomorphic.trans _ (W.orig.symm.pull W.i)
  rw [map_prod]
  apply line_iso_prod
  intro i
  rw [map_pow]
  exact (h i).pow j

set_option maxHeartbeats 1200000 in
def product {φ ψ : F.F.X ⟶ PSpace (Fin (L.q+1))}
    {P : GeoPower F.π r n} (W : PowerClosure B Δ P φ ψ m j (d^C.period))
    [IsIntegral F.F.X] [Smooth F.π]
    (he : (canonical F.π * (φ.lineMap (PSpace.O1 _))^j).Isomorphic F.F.L)
    (hφ : ∀ t, PSpace.Rep (φ.pt (F.F.m t)) (A.t t).val.rep)
    (hψ : ∀ t, PSpace.Rep (ψ.pt (F.F.m t)) (L.g^[m] (A.t t).val).rep) :
    GenericProduct B Δ A F n m j where
  R := W.R
  over := W.over
  bir := W.bir
  code := W.code
  Z := Z
  r := r
  i := W.i
  fiber := W.fiber
  pow := P
  line := W.restriction he
  orig := by
    intro z i
    apply SectionHeight.System.realizes_of_coords (W.src i)
    rw [← Scheme.pt.pt_comp,W.hp,Scheme.pt.pt_comp,
      show (P.p i).pt (P.mark F.rat z) = F.F.m (z i) from Scheme.pt.ext (P.mark_p F.rat z i)]
    exact hφ _
  image := by
    intro z i
    apply SectionHeight.System.realizes_of_coords (W.dst i)
    rw [← Scheme.pt.pt_comp,W.hg,Scheme.pt.pt_comp,
      show (P.p i).pt (P.mark F.rat z) = F.F.m (z i) from Scheme.pt.ext (P.mark_p F.rat z i)]
    exact hψ _

end PowerClosure
end
end MSPN

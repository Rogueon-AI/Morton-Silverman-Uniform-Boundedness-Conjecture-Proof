import MSPN.TotalConstruction
import MSPN.CoordinateSystem
import MSPN.TupleMap
import MSPN.PowerClosure
import MSPN.GraphLines
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-! # Construct all line, height and coordinate data on a resolved graph -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {q d₀ : ℕ} {V Z X : Scheme.{0}} {π : V ⟶ Sp (LimitField s)}
  {r : Z ⟶ Sp (LimitField s)} {P : GeoPower π r n} {φ ψ : V ⟶ PSpace (Fin (q+1))}

open OAI.NumberTheory.Vojta.Comparison (represents_sheaf)

set_option maxHeartbeats 2000000 in
theorem power_of_resolved [IsIntegral X] (p : X ⟶ B.B) [IsDominant p]
    (x : X ⟶ Sp ℚ) [IsProjective x] (over : p ≫ B.G.b = x)
    (u w : Fin n → (X ⟶ PSpace (Fin (q+1))))
    (bir : Birat (tupleMap x (p ≫ B.map) u).toImage)
    {δ : B.B.Raw} (reg : Δ.Reg δ) (nz : ∃ b, IsUnit (δ b))
    (snc : SNC x (p ⁻¹' (B.B.unitOpen δ : Set B.B)ᶜ))
    (polar : PolarizedOn p (B.B.unitOpen δ) u w (d₀^m))
    (i : Z ⟶ X) (fib : IsPullback i r p B.G.w.hom)
    (hp : ∀ h, i ≫ u h = P.p h ≫ φ) (hg : ∀ h, i ≫ w h = P.p h ≫ ψ)
    (hd : 0 < d₀) (hj : 0 < j) :
    Nonempty (PowerClosure B Δ P φ ψ m j d₀) := by
  have := IsProjective.isProper x
  have := snc.smooth
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType x
  have := sep_of_sep x
  have big : Big (p.lineMap B.H * hyperplanes u) := by
    have h := big_tupleMap x (p ≫ B.map) u bir
    rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at h
    exact h
  obtain ⟨⟨pol⟩,hi⟩ := graph_lines reg nz snc polar big (pow_pos hd m) hj
  obtain ⟨T⟩ := TotalConstruction.make (π := x) big
  obtain ⟨S,hS,rep,hb⟩ := exists_coordinate_system (p ≫ B.map)
  rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at rep
  choose U hU ru cu using fun h => exists_coordinate_system (u h)
  choose W hW rw' cw using fun h => exists_coordinate_system (w h)

  let R : OpenProduct B.H B.H Δ n a q (d₀^m) j := {
    Y := T.total
    compact := inferInstanceAs (CompactSpace X)
    diag := inferInstanceAs (IsAffineHom (pullback.diagonal (terminal.from X)))
    noeth := inferInstanceAs (AlgebraicGeometry.IsNoetherian X)
    sep := inferInstanceAs (QuasiSeparatedSpace X)
    proj := projective_of_isProjective x
    p := p
    orig := ∏ h, (u h).lineMap (PSpace.O1 _) ^ j
    ω := canonical x
    canonical := canonical_sheaf x
    emptyK := T.emptyK
    base := S
    P := U
    G := W
    original := fun h => (u h).lineMap (PSpace.O1 _)
    image := fun h => (w h).lineMap (PSpace.O1 _)
    baseGen := hS
    pGen := hU
    gGen := hW
    baseRep := rep
    origRep := ru
    imgRep := rw'
    vLine := represents_sheaf (p.lineMap B.H * hyperplanes u)
    big := hi
    line := pol }
  refine ⟨⟨R,over,?_,hb,i,fib,.refl _,u,w,cu,cw,hp,hg⟩⟩
  rw [R.tupleMap_eq (p ≫ B.map) u hb cu]
  exact bir

end
end MSPN

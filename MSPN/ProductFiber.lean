import MSPN.ResolvedProduct
import MSPN.SparseCost

/-!
# From product geometry to the arithmetic spread

All global sections over ℚ are allowed. The nonsingular finite subsystem
is extracted only after restriction has been proved. The comparison on
points uses the canonical section evaluation, up to a common scalar.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open SheafCuts SectionHeight
open scoped Classical
noncomputable section

variable {B : Scheme.{0}} {H A Δ : B.Line} {b N d D k n m a j : ℕ}
  {s : ∀ i, Large N d D i} {C : Core s} {c : Fin k → LimitField s}
  {T : Type} [TopologicalSpace T] {L : Normalized C c}
  {S : LinearSystem T (LimitField s)} {price : BaseCharge H A Δ b}

structure ProductFiber (L : Normalized C c) (price : BaseCharge H A Δ b)
    (n m j : ℕ) (S : LinearSystem T (LimitField s)) where
  a : ℕ
  e : Fin (a+1) ≃ Fin k
  hc : c ∘ e ≠ 0
  R : ResolvedProduct price n a L.q ((d^C.period)^m) j
  Y : Scheme.{0}
  g : Y ⟶ R.Y.X
  q : Y ⟶ sp (LimitField s)
  f : sp (LimitField s) ⟶ sp ℚ
  bc : IsPullback g q R.Y.π f
  cut : BaseCut Y (g.lineMap R.axis) b
  E : FiberModel q cut (g.lineMap (R.W.uncut R.ω)) S n
  U : Set (Fin n → T)
  good : @IsOpen _ (slices (Fin n) T) U
  φ : (Fin n → T) → R.Y.X
  continuous : @ContinuousOn _ _ (slices (Fin n) T) _ φ U
  dominant : Dense (φ '' U)
  nonzero : ∀ z ∈ U, ∀ i, S.v (z i) ≠ 0
  points : ∀ z ∈ U, ∃ (w : sp (LimitField s) ⟶ cut.Z) (t : Fin n → L.T),
    let x : R.Y.X.pt (LimitField s) := ⟨(w ≫ cut.i) ≫ g⟩
    AtFiber E z w ∧ x.support = φ z ∧
    x.evalField ≤ Subfield.closure
      (PointField.ratios (joined (Projectivization.mk _ (c ∘ e) hc)
        (fun i => (t i).val)) : Set (LimitField s)) ∧
    R.base.Realizes x.hom (Projectivization.mk (LimitField s) (c ∘ e) hc).rep ∧
    (∀ i, (R.P i).Realizes x.hom (t i).val.rep) ∧
    (∀ i, (R.G i).Realizes x.hom (L.g^[m] (t i).val).rep) ∧
    R.W.outside x.support

namespace ProductFiber

set_option maxHeartbeats 1200000 in
theorem spread (P : ProductFiber L price n m j S) (kv : KawamataViehweg)
    (hd : 2 ≤ d) (hA : A.GloballyGenerated) (a : Costs)
    (hcost : (price.r : ℝ) ≤ a.base) (hadj : (j : ℝ) ≤ a.adj) :
    Nonempty (Spread L a n m Set.univ S) := by
  have hQ : 0 < (d^C.period)^m := pow_pos (pow_pos (by omega) _) _
  obtain ⟨e,he⟩ := P.R.compare P.g
  have hs : letI := globals P.R.Y.π (sheaf P.R.J)
            Submodule.span ℚ (Set.range (id : Γ(sheaf P.R.J,⊤) → _)) = ⊤ := by
    let _ := globals P.R.Y.π (sheaf P.R.J)
    rw [Set.range_id,Submodule.span_univ]
  obtain ⟨r,hr,hw⟩ := P.E.extend e id kv (P.R.positive hA) hQ P.bc
    (Comparison.represents_sheaf _).line hs
  obtain ⟨M,hbase,hP,hG,hJ,h₁,h₂,hout⟩ := P.R.decompose hQ
  refine ⟨⟨P.R.Y,P.a,P.e,P.hc,_,r,hr,j,M,?_,?_,hadj,P.U,P.good,P.φ,
    P.continuous,P.dominant,?_⟩⟩
  · rw [h₁]
    exact (Nat.cast_le.mpr price.pos : ((1:ℕ):ℝ) ≤ price.r).trans hcost
  · rw [h₂,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hcost (by positivity)
  · intro z _ hz
    obtain ⟨w,t,hwz,hφ,hfield,hc',hp,hg,ho⟩ := P.points z hz
    let x : P.R.Y.X.pt (LimitField s) := ⟨(w ≫ P.cut.i) ≫ P.g⟩
    apply Incidence.of_point t x hφ hfield
    refine ⟨?_,?_,?_,?_,product_ne_zero S hr z (P.nonzero z hz),hout _ ho⟩
    · rw [hbase]; exact hc'
    · rw [hP]; exact hp
    · rw [hG]; exact hg
    · rw [hJ,hw]
      exact hwz.realizes he

end ProductFiber
end
end MSPN

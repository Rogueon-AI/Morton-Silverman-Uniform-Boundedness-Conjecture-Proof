import MSPN.ResolutionMarks
import MSPN.PairLift

/-! # Both complete systems of a single marked resolution -/
namespace MSPN
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open SectionGluing
open scoped Classical
noncomputable section

structure RealizedFactor {I K : Type} [TopologicalSpace I] [Field K] (S : LinearSystem I K) where
  F : Factor S
  π : F.X ⟶ Sp K
  rat : ∀ t, (F.m t).hom ≫ π = 𝟙 (Sp K)
  cont : Continuous fun t => (F.m t).support
  dense : DenseRange fun t => (F.m t).support

namespace BirationalSystems.ResolutionChart.Marks
variable {K I : Type} [Field K] [CharZero K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {H : X.Line} {R : ResolutionChart π H} {q : ℕ}
  (P : R.Marks I) (D : P.chart.Dynamics) (v : Basis (Fin (q+1)) K P.chart.V)

abbrev a := finrank K (P.chart.space R.M)
abbrev b := finrank K (P.chart.space (R.M * R.f.lineMap R.L))

def pair : PairData K P.a P.b q := by
  have := P.chart.finite R.M
  have := P.chart.finite (R.M * R.f.lineMap R.L)
  exact (P.graph D).withBasis v

omit [CharZero K] in
theorem rational (i : I) : (P.chart.m i).hom ≫ P.chart.π = 𝟙 (Sp K) := by
  rw [← Sp.map_pre ((P.chart.m i).hom ≫ P.chart.π)]
  exact (congrArg Sp.map (P.chart.rat i)).trans Sp.map_id

omit [CharZero K] in
theorem continuous (D : P.chart.Dynamics) :
    @Continuous I R.Y (P.graph D).sourceTopology _ (fun t => (P.chart.m t).support) := by
  let := (P.graph D).sourceTopology
  exact P.chart.j.continuous.comp (continuous_induced_dom (f := fun t => (P.chart.p t).support))

def factor : ∀ side, RealizedFactor ((P.pair D v).systems side)
  | false => ⟨completeFactor (p := P.chart.m) (π := P.chart.π) (over := P.chart.rat)
        (A := R.M) rfl (P.pair D v).u (P.pair D v).i0,
      P.chart.π,P.rational,P.continuous D,P.chart.dense_model⟩
  | true => ⟨completeFactor (p := P.chart.m) (π := P.chart.π) (over := P.chart.rat)
        (A := R.M * R.f.lineMap R.L) rfl (P.pair D v).w (P.pair D v).j0,
      P.chart.π,P.rational,P.continuous D,P.chart.dense_model⟩

theorem first :
    (canonical (R.f ≫ π) * R.f.lineMap H ^ R.t).Isomorphic (P.factor D v false).F.L :=
  R.eM

theorem second :
    (canonical (R.f ≫ π) * R.f.lineMap H ^ (R.t+1)).Isomorphic (P.factor D v true).F.L := by
  rw [pow_succ,← mul_assoc]
  exact R.eM.mul (R.eL.pull R.f)

end BirationalSystems.ResolutionChart.Marks
end
end MSPN

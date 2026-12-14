import MSPN.FieldModel

/-! # One choice of coordinates and one resolution suffice -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry BirationalSystems Filter
open scoped Classical
noncomputable section

variable {N d D k a : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)}
  {M : NormalModel C} {R : ResolutionChart M.π M.H}
  {A : PairLift.GeoMarks (M.lift R) L} {H : M.Coordinates R A}

namespace NormalModel
set_option maxHeartbeats 1800000 in
theorem FieldModel.flat {j : Sp (LimitField s) ⟶ Sp B.B.Fn}
    (J : FieldModel B H j) (hj : j ≫ B.B.ptFn.hom = B.G.w.hom) (hd : 2 ≤ d)
    (hce : c ∘ e ≠ 0) :
    ∃ t : ℕ, ∀ m₀ : ℕ, ∃ m ≥ m₀, Nonempty (FlatFamily (M.lift R) L m t) := by
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType B.G.b
  have hgeo : GeometricallyIntegral (R.f ≫ M.π) :=
    geom_of_marks (M.P R).chart.m (M.P R).rational (M.P R).chart.dense_model
  refine ⟨R.t+1,fun m => ?_⟩
  obtain ⟨G⟩ := J.graph hj m
  refine ⟨m,le_rfl,⟨{
    B := B.B, H := B.H, M := B.H, Δ := G.Δ, big := B.big, ample := B.ample
    T := B.G.T, π := B.G.π, p := B.G.p, x := B.G.x, rational := B.G.rational
    generic := B.G.generic, closed := B.G.closed, regular := B.G.regular
    b := Module.finrank (IsLocalRing.ResidueField (B.G.T.Os B.G.x.support))
      (IsLocalRing.CotangentSpace (B.G.T.Os B.G.x.support))
    dim := rfl, products := ?_ }⟩⟩
  intro n
  obtain ⟨Z,r,⟨P⟩⟩ := GeoPower.exists_power (R.f ≫ M.π) n
  have : Nonempty Z := ⟨(P.mark (m := (M.P R).chart.m) (M.P R).rational
    (fun _ => Classical.arbitrary (M.lift R).P.X)).support⟩
  obtain ⟨W⟩ := G.spread P
  have h := H.two (B := B) (Δ := G.Δ) (m := m) P (by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    have := R.pos
    exact W.resolve (pow_pos (by omega) _) (by omega))
  refine ⟨n,le_rfl,fun side => ?_⟩
  obtain ⟨Q⟩ := h side
  exact ⟨if side then R.t+1 else R.t,by split <;> omega,Q.flat hce⟩

theorem with_cutoff (M : NormalModel C) :
    ∃ M' : NormalModel C, (M'.lift M'.resolution).Cutoff := by
  obtain ⟨r,hr,h⟩ := (M.lift M.resolution).exists_raise
  let E := (M.lift M.resolution).raise r hr
  exact ⟨{ M with r := r, L := E.L, degree := E.degree },h⟩

end NormalModel
end
end MSPN

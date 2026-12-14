import MSPN.GenericProduct
import MortonSilvermanPN.FlatFamily

/-! # Reduction to compactifications of powers over the graph code -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {side : Bool} {F : RealizedFactor (E.P.systems side)} {A : PairLift.GeoMarks E L}

/-- One fixed exponent for each factor. There is a single boundary line
for both sides and all tuple lengths at the depth in question. -/
def Compactifies (E : PairLift C) (F : ∀ side, RealizedFactor (E.P.systems side))
    (t : ℕ) : Prop :=
  ∀ {k a : ℕ} (c : Fin k → LimitField s) (e : Fin (a+1) ≃ Fin k)
    (L : Normalized C c), c ≠ 0 → E.IdealChange c L →
    ∀ (B : CodeBase (c ∘ e)) (A : PairLift.GeoMarks E L),
    ∀ m₀ : ℕ, ∃ m ≥ m₀, ∃ Δ : B.B.Line, ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ side : Bool,
      Nonempty (GenericProduct B Δ A (F side) n m (if side then t+1 else t))

theorem compactifies_flat (F : ∀ side, RealizedFactor (E.P.systems side)) (t : ℕ)
    (hm : ∀ x, E.L.ν (E.P.project x) ∈ marksOf s)
    (h : Compactifies E F t) : E.HasFlatFamilies := by
  intro k c L hc hL
  obtain ⟨A⟩ := PairLift.geoMarks hL hm
  have hk : 0 < k := by
    obtain ⟨i,_⟩ := Function.ne_iff.mp hc
    exact Nat.zero_lt_of_lt i.isLt
  let e := finCongr (show k - 1 + 1 = k by omega)
  have hce : c ∘ e ≠ 0 := fun he => hc (funext fun i => by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j)
  obtain ⟨B⟩ := CodeBase.exists_of_ne_zero _ hce
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType B.G.b
  refine ⟨t+1,fun m₀ => ?_⟩
  obtain ⟨m,hmm,Δ,hp⟩ := h c e L hc hL B A m₀
  refine ⟨m,hmm,⟨{
    B := B.B, H := B.H, M := B.H, Δ := Δ, big := B.big, ample := B.ample
    T := B.G.T, π := B.G.π, p := B.G.p, x := B.G.x, rational := B.G.rational
    generic := B.G.generic, closed := B.G.closed, regular := B.G.regular
    b := Module.finrank (IsLocalRing.ResidueField (B.G.T.Os B.G.x.support))
      (IsLocalRing.CotangentSpace (B.G.T.Os B.G.x.support))
    dim := rfl, products := ?_ }⟩⟩
  intro n₀
  obtain ⟨n,hn,hp⟩ := hp n₀
  refine ⟨n,hn,fun side => ?_⟩
  obtain ⟨P⟩ := hp side
  exact ⟨if side then t+1 else t,by split <;> omega,P.flat hce⟩

end
end MSPN

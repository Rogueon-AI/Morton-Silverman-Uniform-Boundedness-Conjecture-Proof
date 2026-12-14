import MSPN.OrbitMaps
import MSPN.TransformedBasis
import MSPN.SpreadGraph
import MSPN.Compactifies

/-! # Reduction to a normal model and a projective spread of its powers -/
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

open BirationalSystems

namespace NormalModel
variable (M : NormalModel C) (R : ResolutionChart M.π M.H)

def coordinates (A : PairLift.GeoMarks (M.lift R) L) : M.Coordinates R A := by
  have h : ∃ φ : M.X ⟶ PSpace (Fin (L.q+1)), (φ.lineMap (PSpace.O1 _)).Isomorphic M.H ∧
      ∀ t, PSpace.Rep (φ.pt (M.V.p t)) (A.F (M.V.imagePoint M.v t)).rep := by
    obtain ⟨φ,hφ,he⟩ := M.V.transformed_basis M.v A.T
    refine ⟨φ,hφ,fun t => ?_⟩
    rw [A.linear]
    exact he t
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2⟩

/-- One compactification before either adjoint is chosen. The boundary
line is independent of the product length. The choice of resolution has
to be compatible with descent to the field of the code. -/
def Spreads : Prop :=
  ∀ {k a : ℕ} (c : Fin k → LimitField s) (e : Fin (a+1) ≃ Fin k)
    (L : Normalized C c), c ≠ 0 → (M.lift R).IdealChange c L →
    ∀ (B : CodeBase (c ∘ e)) (A : PairLift.GeoMarks (M.lift R) L),
    let H := M.coordinates R A
    ∀ m₀ : ℕ, ∃ m ≥ m₀, ∃ Δ : B.B.Line, ∀ n₀ : ℕ, ∃ n ≥ n₀,
      ∀ {Z : Scheme.{0}} {r : Z ⟶ Sp (LimitField s)} (P : GeoPower (R.f ≫ M.π) r n),
        Nonempty (SpreadGraph B Δ P H.source (H.image m) ((d^C.period)^m))

set_option maxHeartbeats 1500000 in
theorem compactifies (hd : 2 ≤ d) (hs : M.Spreads R) :
    Compactifies (M.lift R) (M.factors R) R.t := by
  intro k a c e L hc hL B A m₀
  obtain ⟨m,hm,Δ,hΔ⟩ := hs c e L hc hL B A m₀
  refine ⟨m,hm,Δ,fun n₀ => ?_⟩
  obtain ⟨n,hn,hg⟩ := hΔ n₀
  obtain ⟨Z,r,⟨P⟩⟩ := GeoPower.exists_power (R.f ≫ M.π) n
  have : Nonempty Z := ⟨(P.mark (m := (M.P R).chart.m) (M.P R).rational
    (fun _ => Classical.arbitrary (M.lift R).P.X)).support⟩
  obtain ⟨W⟩ := hg P
  refine ⟨n,hn,(M.coordinates R A).two P ?_⟩
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  have := R.pos
  exact W.resolve (pow_pos (by omega) _) (by omega)

theorem flat (hd : 2 ≤ d) (hs : M.Spreads R) : (M.lift R).HasFlatFamilies :=
  compactifies_flat _ _ (M.lift_marked R) (M.compactifies R hd hs)

end NormalModel

def NormalSpreads (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s),
    ∃ (M : NormalModel C) (R : ResolutionChart M.π M.H), M.Spreads R

theorem flat_of_normal (hd : 2 ≤ d) (h : NormalSpreads N d D) : FlatFamilies N d D := by
  intro s C
  obtain ⟨M,R,hs⟩ := h s C
  exact ⟨M.lift R,M.flat R hd hs⟩

theorem uniform_of_normal_spreads (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (kv : KawamataViehweg) (models : 2 ≤ N → NormalSpreads N d D) : Uniform N d D :=
  uniform_of_flat_families N d D hd hD kv fun h => flat_of_normal hd (models h)

end
end MSPN

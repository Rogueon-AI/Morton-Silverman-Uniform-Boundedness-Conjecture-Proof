import MSPN.TensorEvaluation
import MSPN.Minimum

/-! # One reconstruction on one copy suffices for all powers -/
namespace MSPN
open Set
open scoped Classical
noncomputable section
variable {N d D n m : ℕ} {s : ∀ i, Large N d D i} {C : Core s} {a : Costs}

/-- One copy. The two systems, dense sets and maps precede the choice
of any product size, iteration depth, tolerance or exceptional set. -/
structure RatioChart (U : InitialGraph C) where
  X : Type
  [xt : TopologicalSpace X]
  M : Set X
  S : Bool → LinearSystem X (LimitField s)
  A : Type
  [top : TopologicalSpace A]
  [irr : IrreducibleSpace A]
  T : Set A
  dense : Dense T
  system : Fin U.F.J → Bool
  slot : ∀ j, (S (system j)).Slot A
  usable : ∀ j, Usable T M (slot j)
  sample : Generically T fun z =>
    Nonempty (U.F.P.Sample (fun j => (slot j).value z) U.F.G U.F.V)

attribute [instance] RatioChart.xt RatioChart.top RatioChart.irr

namespace RatioChart
variable {U : InitialGraph C} (P : RatioChart U)

def Enough (a : Costs) : Prop :=
  ∀ b, 2 * ((P.S b).dim : ℝ) ≤ a.width

variable {c : Fin U.F.P.size → LimitField s} {L : Normalized C c}

def assemble (prod : ∀ b, TensorEvaluation L a n m P.M (P.S b)) (wide : P.Enough a)
    (hn : 0 < n) (hd : 2 ≤ d) {R : ℝ} (hR : 1 ≤ R) (hb : L.Bounded R) :
    Products (charges C U.F.J U.F.P.degree R hR hd a) U.F.P U.F.G U.F.V c n m where
  A := Fin n → P.A
  top := slices (Fin n) P.A
  irr := slice_irreducible
  marks := Copies n P.T
  dense := slice_dense P.dense
  x := fun z i j => (P.slot j).value (z i)
  samples := P.sample.copies P.dense n
  Y := fun j => (prod (P.system j)).Y
  opens := fun j => (prod (P.system j)).column (P.usable j) P.dense
    (wide _) hn hd hR hb U.F.J U.F.P.degree

theorem contradiction (hd : 2 ≤ d) (hD : 1 ≤ D)
    (V : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (cheap : U.Cheap c) (wide : P.Enough a)
    (prod : ∀ n m : ℕ, 0 < n → 0 < m → ∀ b, Nonempty (TensorEvaluation L a n m P.M (P.S b))) :
    False := by
  obtain ⟨big,R,hR,hb⟩ := L.specialize hd
  let p := charges C U.F.J U.F.P.degree R hR hd a
  apply impossible_products (p := p) (Q := U.F.P) (G := U.F.G) (V := U.F.V)
    (c := c) V hD le_rfl cheap big
  intro n m hn hm
  exact ⟨P.assemble (fun i => (prod n m hn hm i).some) wide hn hd hR hb⟩

end RatioChart
end
end MSPN

import MSPN.AnchorFrame
import MSPN.AdjacentDense
import MSPN.AdjacentScaling
import MSPN.AdjacentSample
import MSPN.FinitePlans

/-! # Interpolation configurations in every open of the marked locus -/
namespace MSPN
open Module Set AdjacentPlan
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a b q R : ℕ}

structure PairData (K : Type) [Field K] (a b q : ℕ) where
  X : Type
  [xt : TopologicalSpace X]
  [xi : IrreducibleSpace X]
  G : Set (X × X)
  [gt : TopologicalSpace G]
  [gi : IrreducibleSpace G]
  cont : ∀ side, Continuous (fun r : G => endpoint r side)
  dom : ∀ side, DenseRange (fun r : G => endpoint r side)
  U : Submodule K (X → K)
  W : Submodule K (X → K)
  V : Submodule K (X → K)
  u : Basis (Fin a) K U
  w : Basis (Fin b) K W
  v : Basis (Fin (q+1)) K V
  i0 : Fin a
  j0 : Fin b
  hU : GeneratesAtPoints U
  hV : GeneratesAtPoints V
  hL : MultiplierExtension U W V
  A : Subalgebra K (X → K)
  B : Subalgebra K (G → K)
  AU : ∀ f : U, f.val ∈ A
  AW : ∀ f : W, f.val ∈ A
  BU : ∀ (f : U) side, (fun r : G => f.val (endpoint r side)) ∈ B
  BW : ∀ (f : W) side, (fun r : G => f.val (endpoint r side)) ∈ B
  regA : ∀ f ∈ A, IsOpen {z | f z ≠ 0}
  regB : ∀ f ∈ B, IsOpen {z | f z ≠ 0}

attribute [instance] PairData.xt PairData.xi PairData.gt PairData.gi

namespace PairData
variable (P : PairData K a b q) (D : AdjacentPlan a b (q+1) R)

def systems : Bool → LinearSystem P.X K
  | false => Frame.system P.u P.i0
  | true => Frame.system P.w P.j0

theorem dimV : finrank K P.V = q+1 := by simp [finrank_eq_card_basis P.v]

structure Row where
  left : Frame P.u
  right : Frame P.w
  Y : Fin D.q → P.X
  T : Fin D.s → P.G
  good : D.Good left.e right.e Y T
  nzU : ∀ i, (left.e P.i0).val (Y i) ≠ 0
  nzW : ∀ i, (right.e P.j0).val (Y i) ≠ 0
  nzG : ∀ j side, (right.e P.j0).val (endpoint (T j) side) ≠ 0

inductive InRow (z : P.Row D) : P.X → Prop
  | ux (i : Fin a) : InRow z (z.left.x i)
  | us : InRow z z.left.star
  | wx (j : Fin b) : InRow z (z.right.x j)
  | ws : InRow z z.right.star
  | node (j : Fin D.q) : InRow z (z.Y j)
  | graph (j : Fin D.s) (side : Bool) : InRow z (endpoint (z.T j) side)

def family (z : P.Row D) : Set P.X := {x | P.InRow D z x}

def Rank : Prop := ∀ e : Basis (Fin (q+1)) K P.V,
  finrank K (D.pattern.equations P.G e) = D.t

def Meets : Prop := ∀ O : Set P.X, IsOpen O → O.Nonempty → ∃ z : P.Row D, P.family D z ⊆ O

end PairData
end
end MSPN

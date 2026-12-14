import MSPN.AdjacentWedge

/-!
# One list of labels for simultaneous evaluation of adjacent systems

The plan fixes the row indices, the tested basis sections and both column
orders. Only the interpolation nodes, graph pairs and scales vary.
-/
namespace MSPN
open Matrix Module
open scoped Classical
noncomputable section

structure AdjacentPlan (a b h R : ℕ) where
  q : ℕ
  s : ℕ
  t : ℕ
  col : Fin a × Fin b ≃ Fin q ⊕ Fin h
  first : Fin q → Fin a
  second : Fin q → Fin a
  test : Fin s → Bool → Fin a
  word : Fin s ⊕ Fin t ≃ (Fin R → Fin h × Fin h)

namespace AdjacentPlan
variable {a b h R : ℕ} (D : AdjacentPlan a b h R)
  {K X : Type} [Field K] {U W V : Submodule K (X → K)}
  (u : Module.Basis (Fin a) K U) (w : Module.Basis (Fin b) K W)
  {G : Set (X × X)} (Y : Fin D.q → X) (T : Fin D.s → G)
  (A B : Fin D.q → K) (C : Fin D.s → Bool → K)

abbrev Label := ((Fin D.q × Fin a) ⊕ (Fin D.q × Fin b)) ⊕ (Fin D.s × Bool × Fin b)

def J : ℕ := Fintype.card D.Label

def index : D.Label ≃ Fin D.J := Fintype.equivFin _

abbrev pattern : GraphPattern D.J where
  a := a
  b := b
  q := D.q
  h := h
  s := D.s
  t := D.t
  R := R
  col := D.col
  first := D.first
  second := D.second
  small := fun i k => some (D.index (.inl (.inl (i,k))))
  large := fun i k => some (D.index (.inl (.inr (i,k))))
  test := D.test
  target := fun j side k => some (D.index (.inr (j,side,k)))
  word := D.word

theorem complete : D.pattern.Complete := GraphPattern.ofWordEquiv_complete D.word

def endpoint (p : G) : Bool → X
  | false => p.val.1
  | true => p.val.2

def scaled (i : Fin D.J) : K :=
  match D.index.symm i with
  | .inl (.inl (j,k)) => A j * (u k).val (Y j)
  | .inl (.inr (j,k)) => B j * (w k).val (Y j)
  | .inr (j,side,k) => C j side * (w k).val (endpoint (T j) side)

def values : Fin D.J → K := D.scaled u w Y T 1 1 1

@[simp] theorem small (j : Fin D.q) (k : Fin a) :
    GraphPattern.read (D.scaled u w Y T A B C) (D.pattern.small j k) =
    A j * (u k).val (Y j) := by
  simp [GraphPattern.read,scaled]

@[simp] theorem large (j : Fin D.q) (k : Fin b) :
    GraphPattern.read (D.scaled u w Y T A B C) (D.pattern.large j k) =
    B j * (w k).val (Y j) := by
  simp [GraphPattern.read,scaled]

@[simp] theorem target (j : Fin D.s) (side : Bool) (k : Fin b) :
    GraphPattern.read (D.scaled u w Y T A B C) (D.pattern.target j side k) =
    C j side * (w k).val (endpoint (T j) side) := by
  simp [GraphPattern.read,scaled]

def Tests : Prop := ∀ j side, (u (D.test j side)).val (endpoint (T j) side) ≠ 0

structure Good : Prop where
  wedge : (D.pattern.wedge (D.values u w Y T)).toCols₁.det ≠ 0
  tests : D.Tests u T
  rows : (D.pattern.rows (D.values u w Y T)).toCols₁.det ≠ 0

/-- Direct constructor using pivot tests on the actual, possibly rescaled labels. -/
def scaled_sample (hU : GeneratesAtPoints U) (hV : GeneratesAtPoints V)
    (hL : MultiplierExtension U W V) (hd : finrank K V = h)
    (_hA : ∀ i, A i ≠ 0) (_hB : ∀ i, B i ≠ 0) (hC : ∀ j side, C j side ≠ 0)
    (ht : D.Tests u T)
    (hp : (D.pattern.wedge (D.scaled u w Y T A B C)).toCols₁.det ≠ 0)
    (hr : (D.pattern.rows (D.scaled u w Y T A B C)).toCols₁.det ≠ 0) :
    D.pattern.Sample (D.scaled u w Y T A B C) G V where
  U := U
  W := W
  u := u
  w := w
  base := hU
  generated := hV
  extension := hL
  dim := hd
  data := fun i => ⟨Y i,A i,B i,D.small u w Y T A B C i,D.large u w Y T A B C i⟩
  pivot := hp
  pairs := fun j => endpoint (T j)
  graph := fun j => (T j).property
  values := fun j side => ⟨_,hC j side,ht j side,D.target u w Y T A B C j side⟩
  rowPivot := hr

variable {D u w Y T}

def Good.sample (g : D.Good u w Y T)
    (hU : GeneratesAtPoints U) (hV : GeneratesAtPoints V)
    (hL : MultiplierExtension U W V) (hd : finrank K V = h) :
    D.pattern.Sample (D.values u w Y T) G V :=
  D.scaled_sample u w Y T 1 1 1 hU hV hL hd (fun _ => one_ne_zero)
    (fun _ => one_ne_zero) (fun _ _ => one_ne_zero) g.tests g.wedge g.rows

end AdjacentPlan
end
end MSPN

import MSPN.Slices
import MSPN.Family

/-!
# From a single tensor system to every balanced grid

An evaluation on each independent factor can be an anchor, an extra
normalizing point, a sample point, or a dynamical image of a sample point.
Distinct labels may use the same coordinate within a copy. Each grid tuple
uses just one label per copy.
-/
namespace MSPN
open Filter Set
open scoped Classical
noncomputable section
variable {n : ℕ} {X A : Type} {K : Type} [Field K]

/-- The evaluation lifts of one system of sections. -/
structure LinearSystem (X K : Type) where
  dim : ℕ
  positive : 0 < dim
  v : X → Fin dim → K

abbrev LinearSystem.Axis (S : LinearSystem X K) (n : ℕ) := Fin n → Fin S.dim

def LinearSystem.tensor (S : LinearSystem X K) (B : Matrix (S.Axis n) (S.Axis n) K)
    (x : Fin n → X) (r : S.Axis n) : K :=
  ∑ j : S.Axis n, B r j * ∏ i, S.v (x i) (j i)

namespace LinearSystem
variable (S : LinearSystem X K)

abbrev Label := Fin S.dim ⊕ Bool
abbrev Count := Fintype.card S.Label
abbrev enc : S.Label ≃ Fin S.Count := Fintype.equivFin _

/-- An entry of a framed evaluation column. -/
structure Slot (A : Type) where
  point : S.Label → A → X
  i : Fin S.dim
  l : Fin S.dim

namespace Slot
variable {S} (r : S.Slot A)

def D (z : A) (i : Fin S.dim) (b : Bool) : K :=
  replacementDet S.v (fun j => r.point (.inl j) z) i (r.point (.inr b) z)

def denom (z : A) := r.D z r.l false * r.D z r.i true
def value (z : A) := r.D z r.i false * r.D z r.l true / r.denom z

def data (B : Matrix (S.Axis n) (S.Axis n) K) (z : Fin n → A) : GridData n K where
  a := S.dim
  b := S.Count
  x := fun _ j => S.enc (.inl j)
  z := fun _ => S.enc (.inr false)
  star := fun _ => S.enc (.inr true)
  i := fun _ => r.i
  l := fun _ => r.l
  columns := fun i j => S.v (r.point (S.enc.symm j) (z i))
  C := B
  scale := fun _ => 1

variable (B : Matrix (S.Axis n) (S.Axis n) K) (z : Fin n → A)

theorem data_value (i : Fin n) : r.value (z i) =
    (r.data B z).numerator i / (r.data B z).denominator i := by
  simp only [GridData.numerator, GridData.denominator, GridData.D, data,
    replacementDet, Equiv.symm_apply_apply, value, denom, D]
  rfl

theorem data_denom (i : Fin n) : (r.data B z).denominator i = r.denom (z i) := by
  simp only [GridData.denominator, GridData.D, data, replacementDet,
    Equiv.symm_apply_apply, denom, D]
  rfl

def select (t : Fin n → Fin S.Count) (z : Fin n → A) (i : Fin n) : X :=
  r.point (S.enc.symm (t i)) (z i)

theorem data_lift (t : Fin n → Fin S.Count) :
    (r.data B z).lift t = S.tensor B (r.select t z) := by
  funext i
  simp only [GridData.lift, data, tensor, select, one_mul]
  rfl

end Slot
end LinearSystem
end
end MSPN

import MSPN.AnchorBasis
import MSPN.FrameGrid

/-!
# Anchor frames and the determinant ratios of grid slots

Every normalized coordinate is a replacement minor divided by its value
at the additional point. A grid slot encodes the ratio of two such
coordinates at a varying target using the original section system.
-/

namespace MSPN
open scoped Classical
noncomputable section

variable {K X : Type} [Field K] {a : ℕ} {U : Submodule K (X → K)}
  (u : Module.Basis (Fin a) K U)

structure Frame (u : Module.Basis (Fin a) K U) where
  x : Fin a → X
  star : X
  star_ne : ∀ i, replacementDet (fun z j => (u j).val z) x i star ≠ 0
  e : Module.Basis (Fin a) K U
  ev : ∀ i z, (e i).val z =
    replacementDet (fun y j => (u j).val y) x i z /
    replacementDet (fun y j => (u j).val y) x i star

namespace Frame

theorem exists_on [TopologicalSpace X] [IrreducibleSpace X] {O : Set X}
    (hdense : Dense O) (hregular : ∀ s : U, IsOpen {z | s.val z ≠ 0}) :
    ∃ F : Frame u, (∀ i, F.x i ∈ O) ∧ F.star ∈ O := by
  obtain ⟨x,star,hx,hs,hdet,hstar⟩ := exists_good_anchors_on u hdense hregular
  obtain ⟨e,he⟩ := exists_anchor_basis u x star hdet hstar
  exact ⟨⟨x,star,hstar,e,he⟩,hx,hs⟩

abbrev system (i0 : Fin a) : LinearSystem X K where
  dim := a
  positive := Nat.zero_lt_of_lt i0.isLt
  v := fun z j => (u j).val z

variable {u} {A : Type} (F : A → Frame u) (target : A → X) (i l : Fin a)

def slot : (system u l).Slot A where
  point
    | .inl j, z => (F z).x j
    | .inr false, z => target z
    | .inr true, z => (F z).star
  i := i
  l := l

theorem denom_ne (z : A) (h : ((F z).e l).val (target z) ≠ 0) :
    (slot F target i l).denom z ≠ 0 := by
  rw [(F z).ev,div_eq_mul_inv] at h
  exact mul_ne_zero (left_ne_zero_of_mul h)
    ((F z).star_ne i)

theorem value_eq (z : A) :
    (slot F target i l).value z =
      (((F z).e l).val (target z))⁻¹ * ((F z).e i).val (target z) := by
  rw [(F z).ev,(F z).ev]
  let D := replacementDet (fun y j => (u j).val y) (F z).x
  change D i (target z) * D l (F z).star / (D l (target z) * D i (F z).star) =
    (D l (target z) / D l (F z).star)⁻¹ * (D i (target z) / D i (F z).star)
  rw [inv_div,div_mul_div_comm,mul_comm (D l (F z).star)]

end Frame
end
end MSPN

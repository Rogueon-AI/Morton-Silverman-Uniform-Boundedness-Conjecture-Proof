import MSPN.EquationFlag
import OAI.NumberTheory.Vojta.Comparison.LineBundle
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist

/-!
# The flag of actual twists of a line bundle

Multiplication by a regular section of A gives the morphisms between
consecutive twists. Coordinates are taken in the stalk trivializations
of the same line bundles throughout.
-/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf trivialization eval)
open scoped Classical RingSh.Realization
noncomputable section

variable {X : Scheme.{0}}

def frames (M : X.Line) : StalkCoordinates (sheaf M) := fun x => trivialization M x

def twistBy (F A : X.Line) (b t : ℕ) : X.Line :=
  F * A ^ ((b : ℤ) + 1 - (t : ℤ))

theorem shift (F A : X.Line) (b t : ℕ) :
    (twistBy F A b (t+1))⁻¹ * twistBy F A b t = A := by
  unfold twistBy
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel, one_mul, ← zpow_neg, ← zpow_add]
  rw [show -((b : ℤ) + 1 - ↑(t+1 : ℕ)) + ((b : ℤ) + 1 - ↑t) = 1 by omega, zpow_one]

def bySection (L M : X.Line) (s : X.Raw) (h : (L⁻¹ * M).Reg s) :
    L.toMod.Hom M.toMod :=
  ModSh.homOfLine s (fun x _ => h x)

theorem bySection_coeff (L M : X.Line) (s : X.Raw) (h : (L⁻¹ * M).Reg s) (x : X) :
    frames M x (stalkArrow (X.modFunctor.map (bySection L M s h)) x
      ((frames L x).symm 1)) = s x := by
  refine (X.modStalk_map (bySection L M s h) x _).trans ?_
  exact (congrArg (fun a : X.Os x => a * s x)
    ((trivialization L x).apply_symm_apply 1)).trans (one_mul _)

def lineCuts (F A : X.Line) (b : ℕ) (s : ℕ → X.Raw) (hs : ∀ k, A.Reg (s k)) :
    Equations X where
  L t := sheaf (twistBy F A b t)
  u t := frames _
  a := s
  mul k t := X.modFunctor.map (bySection _ _ (s k) (by rw [shift]; exact hs k))
  coeff k t x := bySection_coeff _ _ (s k) _ x

def RegularCuts (s : ℕ → X.Raw) (b : ℕ) : Prop :=
  ∀ k < b, ∀ x : X, LocalQuotient.RegularMod (cutIdeal (X := X) s k x) (s k x)

theorem twist_pos (F A : X.Line) {b t : ℕ} (ht : t ≤ b) :
    twistBy F A b t = F * A ^ (b+1-t) := by
  unfold twistBy
  rw [← zpow_natCast, Nat.cast_sub (by omega : t ≤ b+1), Nat.cast_add,Nat.cast_one]

end
end MSPN.SheafCuts

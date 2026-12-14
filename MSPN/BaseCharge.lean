import MSPN.AdjointVanishing
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions

/-!
# Fixing the cost on the base before forming any products

One nonzero section on the parameter variety supplies the correction
for all product sizes, iteration depths, and resolutions over that base.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {B X : Scheme.{0}} {H A Δ : B.Line} {b Q : ℕ}

structure BaseCharge (H A Δ : B.Line) (b : ℕ) where
  r : ℕ
  pos : 0 < r
  t : B.Raw
  reg : (H ^ r / (A ^ (b+1) * Δ)).Reg t
  somewhere : ∃ x, IsUnit (t x)

theorem base_charge [IsIntegral B] [CompactSpace B] [QuasiSeparatedSpace B]
    (h : Big H) (A Δ : B.Line) (b : ℕ) : Nonempty (BaseCharge H A Δ b) := by
  obtain ⟨r,hr,t,ht,hx⟩ := h.exists_eff_div (A ^ (b+1) * Δ)
  exact ⟨⟨r,hr,t,ht,hx⟩⟩

/-- A single list of coefficients for the *sum* of the vertical
polarization errors, with multiplicities for the pulled-back boundary. -/
structure Vertical (p : X ⟶ B) (Δ : B.Line) where
  count : ℕ
  P : Fin count → X.Line
  s : Fin count → X.Raw
  reg : ∀ i, (P i).Reg (s i)
  f : Fin count → ℤ
  d : Fin count → ℕ
  cover : ∀ i, f i ≠ 0 → 0 < d i
  boundary : (∏ i, P i ^ d i).Isomorphic (p.lineMap Δ)

namespace BaseCharge
variable {p : X ⟶ B} (C : BaseCharge H A Δ b) (V : Vertical p Δ)

def remainder := H ^ C.r / (A ^ (b+1) * Δ)

theorem balance : A ^ (b+1) * C.remainder * Δ = H ^ C.r := by
  rw [remainder,mul_right_comm,mul_comm,div_mul_cancel]

theorem unit_generic [IsIntegral B] [IsIntegral X] [IsDominant p] :
    IsUnit (p.rawMap C.t (genericPoint X)) := by
  obtain ⟨x,hx⟩ := C.somewhere
  obtain ⟨y,hy⟩ := p.denseRange.exists_mem_open (B.unitOpen C.t).isOpen
    ⟨x,C.reg.mem_unitOpen.mpr hx⟩
  exact (C.reg.pull p).isUnit_gen ⟨y,(C.reg.mem_unitOpen.mp hy).map (p.mapOs y)⟩

variable [IsIntegral X]
def present (O : X.Line) (Q : ℕ) : BoundaryPresentation X Q where
  count := V.count
  P := V.P
  s := V.s
  generated := V.reg
  f := V.f
  d := V.d
  cover := V.cover
  original := O
  twist := (p.lineMap A) ^ (b+1)
  E := p.lineMap C.remainder
  t := p.rawMap C.t
  regular := C.reg.pull p
  r := C.r

theorem fixed_price (O : X.Line) (Q : ℕ) :
    let W := C.present V O Q
    (W.twist * W.E * W.baseDiv).Isomorphic ((p.lineMap H) ^ W.r) := by
  have h := congrArg p.lineMap C.balance
  rw [map_mul,map_mul,map_pow,map_pow] at h
  intro W
  change ((p.lineMap A) ^ (b+1) * p.lineMap C.remainder *
    (∏ i, V.P i ^ V.d i)).Isomorphic ((p.lineMap H) ^ C.r)
  rw [← h]
  exact (LineBundle.Isomorphic.refl _).mul V.boundary

end BaseCharge

/-- Positivity of a product can be tested on a dominant map to its
image with algebraic extension of function fields. -/
theorem big_from_image [IsIntegral B] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace B] [QuasiSeparatedSpace B] (p : X ⟶ B) [IsDominant p]
    (L : B.Line) (hL : L.IsAmple)
    (ha : letI := p.mapFn.toAlgebra; Algebra.IsAlgebraic B.Fn X.Fn)
    (I A : X.Line) (e : (p.lineMap L).Isomorphic (I * A)) : Big (I * A) :=
  (hL.big.pull_algebraic p ha).of_isomorphic e

end
end MSPN

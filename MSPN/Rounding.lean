import MSPN.DivisorHeight

/-! # Rounding the sum of all vertical errors once -/
namespace MSPN
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {Q : ℕ}

def ceilDivisor (Q : ℕ) (f : ℤ) : ℤ := -((-f) / (Q : ℤ))

theorem rounding_bounds (hQ : 0 < Q) (f : ℤ) :
    0 ≤ ceilDivisor Q f * Q - f ∧ ceilDivisor Q f * Q - f < (Q : ℤ) := by
  have hp : (0 : ℤ) < Q := by exact_mod_cast hQ
  have e : ceilDivisor Q f * Q - f = (-f) % (Q : ℤ) := by
    rw [Int.emod_def, ceilDivisor]
    ring
  rw [e]
  exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩

def remaining (Q d : ℕ) (f : ℤ) : ℕ :=
  ((d : ℤ)*Q - (ceilDivisor Q f * Q - f)).toNat

theorem remaining_eq (hQ : 0 < Q) {d : ℕ} {f : ℤ} (h : f ≠ 0 → 0 < d) :
    ceilDivisor Q f * Q + (remaining Q d f : ℤ) = f + (d : ℤ) * Q := by
  have hb : ceilDivisor Q f * Q - f ≤ (d : ℤ) * Q := by
    by_cases hf : f = 0
    · simp [hf,ceilDivisor]
      positivity
    · exact (rounding_bounds hQ f).2.le.trans
        (le_mul_of_one_le_left (by positivity) (by omega))
  rw [remaining,Int.toNat_of_nonneg (sub_nonneg.mpr hb)]
  ring

structure BoundaryPresentation (X : Scheme.{0}) [IsIntegral X] (Q : ℕ) where
  count : ℕ
  P : Fin count → X.Line
  s : Fin count → X.Raw
  generated : ∀ i, (P i).Reg (s i)
  f : Fin count → ℤ
  d : Fin count → ℕ
  cover : ∀ i, f i ≠ 0 → 0 < d i
  original : X.Line
  twist : X.Line
  E : X.Line
  t : X.Raw
  regular : E.Reg t
  r : ℕ

namespace BoundaryPresentation
variable (B : BoundaryPresentation X Q)

def F := ∏ i, (B.P i) ^ (B.f i)
def baseDiv := ∏ i, (B.P i) ^ (B.d i)
def rounding := ∏ i, (B.P i) ^ ceilDivisor Q (B.f i)
def correction := B.E ^ Q * ∏ i, (B.P i) ^ remaining Q (B.d i) (B.f i)
def witness : X.Raw := B.t ^ Q * ∏ i, (B.s i) ^ remaining Q (B.d i) (B.f i)
def outside (x : X) := IsUnit (B.t x) ∧ ∀ i, IsUnit (B.s i x)

theorem reg : B.correction.Reg B.witness :=
  (B.regular.pow Q).mul (LineBundle.reg_prod (fun i _ => (B.generated i).pow _))

theorem generates {x : X} (h : B.outside x) : IsUnit (B.witness x) := by
  simp only [witness, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
  exact (h.1.pow _).mul (IsUnit.prod_iff.mpr fun i _ => (h.2 i).pow _)

theorem identity (hQ : 0 < Q) :
    B.rounding ^ Q * B.correction = B.E ^ Q * (B.F * B.baseDiv ^ Q) := by
  unfold rounding correction F baseDiv
  rw [mul_left_comm,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast,← zpow_natCast (B.P i) (remaining _ _ _),
    ← zpow_mul, ← zpow_add,remaining_eq hQ (B.cover i), zpow_add,
    zpow_mul, zpow_natCast, zpow_natCast]

def rounded (K : X.Line) := K * B.original * B.rounding * B.twist

theorem adjoint (hQ : 0 < Q) (K H I : X.Line)
    (hp : (B.original ^ Q * B.F).Isomorphic I)
    (ht : (B.twist * B.E * B.baseDiv).Isomorphic (H ^ B.r)) :
    (B.rounded K ^ Q * B.correction).Isomorphic (K ^ Q * H ^ (Q * B.r) * I) := by
  have e : B.rounded K ^ Q * B.correction =
      K ^ Q * (B.twist * B.E * B.baseDiv) ^ Q * (B.original ^ Q * B.F) := by
    unfold rounded
    simp only [mul_pow]
    rw [mul_assoc _ (B.twist ^ Q), mul_comm (B.twist ^ Q), ← mul_assoc,
      mul_assoc _ (B.rounding ^ Q), B.identity hQ]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  rw [e,Nat.mul_comm Q, pow_mul]
  exact ((LineBundle.Isomorphic.refl _).mul (ht.pow Q)).mul hp

end BoundaryPresentation
end
end MSPN

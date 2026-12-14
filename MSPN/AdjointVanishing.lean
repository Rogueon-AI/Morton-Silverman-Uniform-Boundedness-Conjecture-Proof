import MSPN.RoundedAdjoint
import MSPN.LineFlag
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big

/-!
# Vanishing for the twists that enter the flag

KawamataViehweg is an explicit proposition. Its conclusion includes
scalar extension of the vanishing from the original variety. The
positivity criterion uses a generated big multiple. The integral
correction has coefficients in [0,Q) on a reduced crossing divisor.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open SheafCuts
open scoped Classical nonZeroDivisors
noncomputable section

/-- A concrete version of the vanishing input for a smooth projective
integral variety over ℚ, after any field extension. N represents
Q times the nef and big class. L represents its integral round-up.
The tensor equation identifies QL with N plus the rounding error. -/
def KawamataViehweg : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ sp ℚ) [Smooth p], Projective p →
    ∀ (ω L N : X.Line), Canonical p (sheaf ω) →
    N.GloballyGenerated → Geometry.Big N →
    ∀ (Q : ℕ), 0 < Q → ∀ (c : ℕ) (D : Fin c → X.Line) (s : Fin c → X.Raw)
      (a : Fin c → ℕ), (∀ i, (D i).Reg (s i)) → (∀ i, a i < Q) →
      (∀ x : X, (∏ i, s i x) ∈ (X.Os x)⁰) →
      (∀ x : X, Crossing (Ideal.span {∏ i, s i x})) →
      (L ^ Q).Isomorphic (N * ∏ i, D i ^ a i) →
      ∀ {K : Type} [Field K] {Y : Scheme.{0}} (g : Y ⟶ X)
        (q : Y ⟶ sp K) (f : sp K ⟶ sp ℚ), IsPullback g q p f →
        ∀ j : ℕ, 0 < j → Subsingleton (H (sheaf (g.lineMap (ω * L))) j)

namespace BoundaryPresentation
variable {X : Scheme.{0}} [IsIntegral X] {Q : ℕ} (B : BoundaryPresentation X Q)

def err (i : Fin B.count) : ℕ :=
  (ceilDivisor Q (B.f i) * Q - B.f i).toNat

theorem err_lt (hQ : 0 < Q) (i : Fin B.count) : B.err i < Q := by
  have h := rounding_bounds hQ (B.f i)
  unfold err
  omega

theorem round_power (hQ : 0 < Q) :
    B.rounding ^ Q = B.F * ∏ i, B.P i ^ B.err i := by
  unfold rounding F
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast,← zpow_mul,← zpow_natCast (B.P i) (B.err i),← zpow_add]
  unfold err
  rw [Int.toNat_of_nonneg (rounding_bounds hQ (B.f i)).1,add_sub_cancel]

def uncut (ω : X.Line) := ω * B.original * B.rounding

theorem power_at (hQ : 0 < Q) (A I : X.Line)
    (hp : (B.original ^ Q * B.F).Isomorphic I) (l : ℕ) :
    ((B.original * B.rounding * A ^ l) ^ Q).Isomorphic
      (I * A ^ (l*Q) * ∏ i, B.P i ^ B.err i) := by
  rw [mul_pow,mul_pow,B.round_power hQ,pow_mul,← mul_assoc,
    mul_right_comm (B.original ^ Q * B.F)]
  exact (hp.mul (.refl _)).mul (.refl _)

theorem positive_multiple (A I : X.Line) (hA : A.GloballyGenerated)
    (hI : I.GloballyGenerated) (hbig : Geometry.Big (I*A)) {r : ℕ} (hr : 0 < r) :
    (I * A ^ r).GloballyGenerated ∧ Geometry.Big (I * A ^ r) := by
  refine ⟨hI.mul (hA.pow _),?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [pow_succ',← mul_assoc]
  obtain ⟨s,hs,hu⟩ := hA (genericPoint X)
  exact hbig.mul_eff ((show Geometry.Eff A from ⟨s,hs,_,hu⟩).pow n)

structure Positive (p : X ⟶ sp ℚ) (ω A I : X.Line) : Prop where
  projective : Projective p
  canonical : Canonical p (sheaf ω)
  generated : A.GloballyGenerated
  image : I.GloballyGenerated
  big : Geometry.Big (I * A)
  polarization : (B.original ^ Q * B.F).Isomorphic I
  regular : ∀ x : X, (∏ i, B.s i x) ∈ (X.Os x)⁰
  crossing : ∀ x : X, Crossing (Ideal.span {∏ i, B.s i x})

variable {B} {p : X ⟶ sp ℚ} [Smooth p] {ω A I : X.Line}
    {K : Type} [Field K] {Y : Scheme.{0}} {g : Y ⟶ X}
    {q : Y ⟶ sp K} {f : sp K ⟶ sp ℚ}

theorem Positive.diagonal (P : B.Positive p ω A I) (kv : KawamataViehweg)
    (hQ : 0 < Q) (bc : IsPullback g q p f) (b j : ℕ) (hj : 0 < j) (hb : j ≤ b) :
    Subsingleton (H (sheaf (twistBy (g.lineMap (B.uncut ω)) (g.lineMap A) b j)) j) := by
  let l := b + 1 - j
  have hl : 0 < l := by unfold l; omega
  obtain ⟨hgen,hbig⟩ := positive_multiple A I P.generated P.image P.big (Nat.mul_pos hl hQ)
  have h := kv p P.projective ω (B.original * B.rounding * A ^ l) (I * A ^ (l*Q))
    P.canonical hgen hbig Q hQ B.count B.P B.s B.err B.generated (B.err_lt hQ)
    P.regular P.crossing (B.power_at hQ A I P.polarization l) g q f bc j hj
  rw [twist_pos _ _ hb,← map_pow,← map_mul]
  unfold uncut
  rw [mul_assoc ω, mul_assoc ω]
  exact h

end BoundaryPresentation
end
end MSPN

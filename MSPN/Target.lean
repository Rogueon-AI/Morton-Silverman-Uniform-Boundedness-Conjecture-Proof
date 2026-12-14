import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import MS.Orbit

/-! Formal target using actual lines over number fields and tuples of homogeneous forms. -/
namespace MSPN
open scoped Classical
open Module Projectivization

abbrev Pt (K : Type) [Field K] (N : ℕ) := Projectivization K (Fin (N+1) → K)

variable {N d D : ℕ}

/-- A morphism is represented by N+1 homogeneous forms of degree d, with
no nonzero common zero over any field extension. The action is specified
on all representatives, including points on the hyperplane at infinity. -/
def Presented {K : Type} [Field K] (d : ℕ) (f : Pt K N → Pt K N) : Prop :=
  ∃ p : Fin (N+1) → MvPolynomial (Fin (N+1)) K,
    (∀ i, (p i).IsHomogeneous d) ∧
    (∀ (L : Type) [Field L] [Algebra K L] (x : Fin (N+1) → L),
      x ≠ 0 → (fun i => MvPolynomial.eval₂ (algebraMap K L) x (p i)) ≠ 0) ∧
    ∀ x (hx : x ≠ 0),
      ∃ h : (fun i => MvPolynomial.eval x (p i)) ≠ 0,
        f (mk K x hx) = mk K _ h

def Uniform (N d D : ℕ) : Prop :=
  ∃ L : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
    ∀ f : Pt K N → Pt K N, Presented d f →
      ∃ S : Finset (Pt K N), S.card ≤ L ∧
        ∀ x, x ∈ S ↔ ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x

/-- A finite witness to failure at bound i. -/
structure Large (N d D i : ℕ) where
  K : Type
  [fld : Field K]
  [num : NumberField K]
  degree : finrank ℚ K ≤ D
  f : Pt K N → Pt K N
  forms : Presented d f
  S : Finset (Pt K N)
  card : i < S.card
  marked : ∀ x ∈ S, MortOrbit.Preperiodic f x

attribute [instance] Large.fld Large.num

theorem uniform_of_no_sequence
    (no : (∀ i, Large N d D i) → False) : Uniform N d D := by
  by_contra bad
  apply no
  have big : ∀ i : ℕ, Nonempty (Large N d D i) := by
    intro i
    by_contra small
    apply bad
    refine ⟨i, ?_⟩
    intro K _ _ hD f hf
    apply MortOrbit.enumerate (MortOrbit.Preperiodic f) i
    intro S hS
    exact le_of_not_gt fun hs =>
      small ⟨{ K := K, degree := hD, f := f, forms := hf, S := S, card := hs, marked := hS }⟩
  exact fun i => Classical.choice (big i)

end MSPN

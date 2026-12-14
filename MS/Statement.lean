import MS.Selection
import MS.Morphism

/-! A statement with ordinary coprime polynomials as inputs. Finite inputs
are evaluated as projective pairs, so a pole goes to infinity. -/
namespace Morton
open Finset MortOrbit
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {d D : ℕ}

/-- The action of p/q on the projective line, with none representing infinity. -/
def rationalMap (d : ℕ) (p q : Polynomial K) : Option K → Option K
  | some x => if q.eval x = 0 then none else some (p.eval x / q.eval x)
  | none => if q.coeff d = 0 then none else some (p.coeff d / q.coeff d)

theorem rationalMap_eq [CharZero K] (hd : 1 ≤ d) (p q : Polynomial K)
    (hdeg : max p.natDegree q.natDegree = d) (hcop : IsCoprime p q) :
    rationalMap d p q = (Presentation.ofCoprime hd p q hdeg hcop).action := by
  funext x
  cases x with
  | none => rw [Presentation.ofCoprime_action_none]; rfl
  | some x => rw [Presentation.ofCoprime_action_some]; rfl

/-- A single bound works for every field, numerator and denominator.
The repetition times allow an initial tail as well as a cycle. -/
def UniformBoundedness (d D : ℕ) : Prop :=
  ∃ L : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
    ∀ p q : Polynomial K, IsCoprime p q → max p.natDegree q.natDegree = d →
      ∃ S : Finset (Option K), S.card ≤ L ∧
        ∀ x : Option K, x ∈ S ↔ ∃ m n : ℕ, m < n ∧
          (rationalMap d p q)^[m] x = (rationalMap d p q)^[n] x

theorem ProjectiveLine.polynomials (h : ProjectiveLine d D) (hd : 2 ≤ d) :
    UniformBoundedness d D := by
  obtain ⟨L,hL⟩ := h.uniformity
  refine ⟨L,?_⟩
  intro K _ _ hK p q hcop hdeg
  have hd' : 1 ≤ d := by omega
  rw [rationalMap_eq hd' p q hdeg hcop]
  exact hL K hK (Presentation.ofCoprime hd' p q hdeg hcop)

theorem uniform_of_sharp (abc : OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc)
    (hd : 2 ≤ d) (hD : 1 ≤ D) : UniformBoundedness d D :=
  (of_sharp_higher_abc abc hd hD).polynomials hd

end
end Morton

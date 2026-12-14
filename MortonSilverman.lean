import MS.Statement
import OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc

/-!
# Uniform boundedness of preperiodic points on the projective line

The proof of higher abc is imported from the solution module. The
comparison challenge and its specification file are not used.
-/

namespace Morton

/-- Strong form including a uniform count of points of small canonical height
and a strict height gap for all wandering points. -/
theorem small_points (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) : ProjectiveLine d D :=
  of_sharp_higher_abc OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc hd hD

/-- Morton–Silverman in dimension one. One bound works for all number fields
of degree at most D and all coprime p/q of degree d over those fields. -/
theorem morton_silverman (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ L : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ p q : Polynomial K, IsCoprime p q → max p.natDegree q.natDegree = d →
        ∃ S : Finset (Option K), S.card ≤ L ∧
          ∀ x : Option K, x ∈ S ↔ ∃ m n : ℕ, m < n ∧
            (rationalMap d p q)^[m] x = (rationalMap d p q)^[n] x :=
  (small_points d D hd hD).polynomials hd

end Morton

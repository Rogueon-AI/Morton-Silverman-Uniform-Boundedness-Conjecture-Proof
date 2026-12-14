import MSPN.ValCharts

/-! # An algebraic obstruction on the marked component -/
namespace MSPN
open Valuative Filter Module OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

namespace Valuative
variable {K W : Type} [Field K] [CharZero K] {Q r : ℕ}

def AlgebraicCertificate (pool : Set K) (w : W → K) (Q r : ℕ) : Prop :=
  ∃ G : Set K, G.Finite ∧ G ⊆ pool ∧
    ∃ (d : ℕ) (b : Basis (Fin d) (Subfield.closure G) Ω[(Subfield.closure G)⁄ℚ])
      (v : W → Subfield.closure G) (c : K) (z : Fin r → Subfield.closure G),
      v ≠ 0 ∧ c ≠ 0 ∧ (∀ j, (v j).val = c * w j) ∧ (∀ j, (z j).val ∈ G) ∧
        FiniteCover (chartEntries b v (pairs z) Q)

theorem algebraic_iff [Finite W] (pool : Set K) (w : W → K) :
    AlgebraicCertificate pool w Q r ↔ Certificate pool w Q r := by
  simp only [AlgebraicCertificate,Certificate,covers_iff_finite]

variable {N d D k n : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {X : Type} [TopologicalSpace X]

def AlgebraicTest (L : Normalized C c) (S : LinearSystem X (LimitField s)) (n Q r : ℕ) : Prop :=
  ∃ B : Matrix (S.Axis n) (S.Axis n) (LimitField s), B.det ≠ 0 ∧
    ∀ l : Ultrafilter (Fin n → X),
      (∀ O : Set (Fin n → X), @IsOpen _ (slices (Fin n) X) O → O.Nonempty → O ∈ l) →
      AlgebraicCertificate (L.pool l) (fun j =>
        Ultrafield.mk (u := along l limitFilter) (F := fun t : (Fin n → X) × ℕ => (s t.2).K)
          (fun t => Ultrafield.rep (S.tensor B t.1 j) t.2)) Q r

theorem algebraicTest_iff (L : Normalized C c) (S : LinearSystem X (LimitField s)) :
    AlgebraicTest L S n Q r ↔ Tested L S n Q r := by
  simp only [AlgebraicTest,Tested,algebraic_iff]

end Valuative

variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s}

def PairLift.SmallCharts (E : PairLift C) (L : Normalized C c) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∃ n Q r : ℕ, 0 < n ∧ 0 < Q ∧ t * ((Q:ℝ) + r) < n * (Q:ℝ) ∧
    AlgebraicTest L (E.P.systems true) n Q r

/-- A single marked pair, a single change of coordinates and a single
positive lower bound apply to all the tests simultaneously. -/
theorem Core.chart_obstruction (C : Core s) (hd : 2 ≤ d) :
    ∃ E : PairLift C, E.Cutoff ∧ E.Marked ∧ E.a = 1 ∧ E.b = E.q+1 ∧ E.P.W = E.P.V ∧
    ∃ (k : ℕ) (c : Fin k → LimitField s) (L : Normalized C c),
      c ≠ 0 ∧ E.IdealChange c L ∧
      (∀ n, AlgebraicTest L (E.P.systems true) n 1 (3 * (n * (L.q+1)))) ∧
      ¬ E.SmallCharts L := by
  obtain ⟨E,hR,h,ha,hb,hW,k,c,L,hc,hL,hh,t,ht,hl⟩ := C.obstruction hd
  refine ⟨E,hR,h,ha,hb,hW,k,c,L,hc,hL,fun n => (algebraicTest_iff _ _).mpr (hh n),?_⟩
  intro hsmall
  obtain ⟨n,Q,r,hn,hQ,hs,htest⟩ := hsmall t ht
  exact hs.not_ge (hl n Q r hn hQ ((algebraicTest_iff _ _).mp htest))

def MarkedExtension (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s) (E : PairLift C),
    E.Cutoff → E.Marked → E.a = 1 → E.b = E.q+1 → E.P.W = E.P.V →
    ∀ {k : ℕ} (c : Fin k → LimitField s) (L : Normalized C c),
      c ≠ 0 → E.IdealChange c L → E.SmallCharts L

theorem uniform_from_marked (hd : 2 ≤ d) (h : MarkedExtension N d D) :
    Uniform N d D := by
  apply uniform_of_no_sequence
  intro s
  obtain ⟨C⟩ := extract_core s (by omega)
  obtain ⟨E,hR,hm,ha,hb,hW,k,c,L,hc,hL,_,hfail⟩ := C.chart_obstruction hd
  exact hfail (h s C E hR hm ha hb hW c L hc hL)

end
end MSPN

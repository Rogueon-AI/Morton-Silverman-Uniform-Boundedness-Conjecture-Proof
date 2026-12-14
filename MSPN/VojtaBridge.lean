import MSPN.Comparison
import OAI.NumberTheory.Vojta.Statements

/-!
# From the published truncated height statement to a product of sections

The input here consists of the actual total space over ℚ, its line bundles,
Weil heights and algebraic points. The arithmetic inequality is applied once
for the whole family. All subsequent estimates use the same exceptional set.
-/
namespace MSPN
open OAI.NumberTheory.Vojta CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
attribute [local instance] FieldOfDefinition.num

theorem count_of_empty {X : Scheme.{0}} {π : X ⟶ sp ℚ} (M : CountingModel π)
    {L : Type} [Field L] [NumberField L] [Algebra ℚ L] (x : OAI.NumberTheory.Vojta.Pt π L)
    {T : Set X} (ht : T = ∅) : count M T x = 0 := by
  simp [count, Hit,ht]

/-- No height inequality is included in this structure. -/
structure TotalSpace where
  X : Scheme.{0}
  π : X ⟶ sp ℚ
  [smooth : Smooth π]
  [proper : IsProper π]
  [integral : IsIntegral X]
  boundary : X.IdealSheafData
  nc : HasNormalCrossings boundary
  empty : (boundary.support : Set X) = ∅
  A : X.Modules
  line : IsLine A
  big : Big π A
  model : CountingModel π
  hK : AlgPt π → ℝ
  hA : AlgPt π → ℝ
  canonical : Weil (logCanonicalBundle π boundary) hK
  ample : Weil A hA

attribute [instance] TotalSpace.smooth TotalSpace.proper TotalSpace.integral

namespace TotalSpace
variable (Y : TotalSpace) {D n m : ℕ} {ε : ℚ}

/-- Empty-boundary specialization on the total space, with the actual
residue field, uniformly for all points and all choices of its presentation. -/
def Inequality (D : ℕ) (ε : ℚ) (Z : Set Y.X) (C : ℝ) : Prop :=
  ∀ (x : AlgPt Y.π) (P : FieldOfDefinition x), supp x.val ∉ Z →
    Module.finrank ℚ P.F ≤ D →
    Y.hK x ≤ normalizedLogDiscriminant P.F + (ε:ℝ) * Y.hA x + C

theorem off_closed (V : TruncatedHeightInequality) (hD : 1 ≤ D) (he : 0 < ε) :
    ∃ Z : Set Y.X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ, Y.Inequality D ε Z C := by
  obtain ⟨Z,hZ,hn,_,h⟩ := V Y.X Y.π Y.boundary Y.nc Y.A Y.line Y.big Y.model D hD
    (ε:ℝ) (by exact_mod_cast he)
  obtain ⟨C,hC⟩ := h Y.hK Y.hA Y.canonical Y.ample
  refine ⟨Z,hZ,hn,C,?_⟩
  intro x P hx hd
  have hm := hC x P hx hd
  rw [count_of_empty _ _ Y.empty, add_zero] at hm
  exact hm

variable {K : Type} [Field K] [NumberField K] {p : Rates}
  {Z : Set Y.X} {C H E : ℝ}

/-- The height-machine comparison before applying the arithmetic theorem.
The generator field is required to be isomorphic to the point field.
The two bounds concern only the chosen section and the auxiliary big height. -/
def Evaluation (p : Rates) (n m : ℕ) (Z : Set Y.X) (H E : ℝ)
    {α : Type} [Finite α] (w : α → K) : Prop :=
  ∃ (x : AlgPt Y.π) (P : FieldOfDefinition x) (G : Finset K),
    supp x.val ∉ Z ∧
    Nonempty (P.F ≃ₐ[ℚ] IntermediateField.adjoin ℚ (G : Set K)) ∧
    (∀ z ∈ G, RatioBound (p.X * H) z) ∧
    Y.hA x ≤ n * p.C * H + E ∧
    ht w ≤ Y.hK x + (p.A + n * (p.B / p.e^m)) * H + E

theorem section_of_evaluation {α : Type} [Finite α] {w : α → K} {E' : ℝ}
    (ineq : Y.Inequality D ε Z C) (he : 0 < ε) (hd : Module.finrank ℚ K ≤ D)
    (h : Y.Evaluation p n m Z H E w) (hE : C + E + (ε:ℝ)*E ≤ E') :
    SectionBound p n m ε H E' w := by
  obtain ⟨x,P,G,hx,⟨e⟩,hg,ha,hw⟩ := h
  let L := IntermediateField.adjoin ℚ (G : Set K)
  have hL : Module.finrank ℚ L ≤ D :=
    (Nat.le_of_dvd Module.finrank_pos (Module.finrank_dvd_finrank_right ℚ L K)).trans hd
  have hdim : Module.finrank ℚ P.F = Module.finrank ℚ L := e.toLinearEquiv.finrank_eq
  have hk := ineq x P hx (hdim.le.trans hL)
  have eq : normalizedLogDiscriminant P.F =
      Real.log (NumberField.discr L).natAbs / (Module.finrank ℚ L : ℝ) := by
    unfold normalizedLogDiscriminant
    rw [NumberField.discr_eq_discr_of_algEquiv _ e,hdim]
    simp [L]
  rw [eq] at hk
  have hε : (0:ℝ) ≤ ε := by exact_mod_cast he.le
  refine ⟨G,L,rfl,hg,?_⟩
  linarith only [hk, hw, hE, mul_le_mul_of_nonneg_left ha hε]

end TotalSpace
end
end MSPN

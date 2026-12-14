import MSPN.Presentation
import MSPN.Line
import MSPN.Cramer
import MSPN.Diagonal
import MSPN.Multiplication
import MSPN.Split
import MSPN.Minimum
import MSPN.GeometryReduction
import MSPN.LinePair
import MSPN.TensorSections
import MSPN.CartierData
import MSPN.RoundedAdjoint
import MSPN.BaseRestriction
import MSPN.ProjectiveRecovery
import MSPN.ValExtension
import OAI.NumberTheory.Vojta.Main

/-!
# Morton–Silverman in projective space

* The valuation and marked chart reductions complement the spread construction.
* The dimension-one, diagonal and split polynomial theorems have no extra hypotheses.
  They use the projective-line theorem in the supplied library.
* See PROGRESS4.md for what would be needed to close the general case.
-/
namespace MSPN
open Module MvPolynomial

theorem uniform_zero (d D : ℕ) : Uniform 0 d D := by
  classical
  refine ⟨1, ?_⟩
  intro K _ _ _ f _
  apply MortOrbit.enumerate (MortOrbit.Preperiodic f)
  intro S _
  apply Finset.card_le_one.mpr
  intro P _ Q _
  induction P using Projectivization.ind with | h x hx =>
  induction Q using Projectivization.ind with | h y hy =>
  have h : y 0 ≠ 0 := by
    intro he
    apply hy
    funext i
    rw [show i = 0 by omega]
    exact he
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨x 0 / y 0, ?_⟩
  funext i
  rw [show i = 0 by omega]
  exact div_mul_cancel₀ _ h

/-- The outstanding construction only needs to be supplied in dimensions at least two. -/
theorem uniform_of_higher_geometry (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (construct : 2 ≤ N → ∀ s : ∀ i, Large N d D i, ∃ (M : Model s) (B : Lift M),
       M.HasChart ∧ (B.Controlled → M.HasGrids)) : Uniform N d D := by
  rcases N with _ | _ | n
  · exact uniform_zero d D
  · exact uniform_one d D hd hD
  · exact uniform_of_charts_and_grids (construct (by omega))

theorem diagonalMap_presented {K : Type} [Field K] {N : ℕ} (d : ℕ)
    (a : Fin (N+1) → K) (ha : ∀ i, a i ≠ 0) :
    Presented d (diagonalMap d a ha) := by
  refine ⟨fun i => C (a i) * X i ^ d,
    fun i => (isHomogeneous_X_pow i d).C_mul _, ?_, ?_⟩
  · intro L _ _ x hx
    simpa using diagonal_nonzero d (fun i => algebraMap K L (a i))
      (fun i => (map_ne_zero (algebraMap K L)).mpr (ha i)) x hx
  · intro x hx
    have e : (fun i => eval x (C (a i) * X i ^ d)) = (fun i => a i * x i ^ d) := by
      funext i
      simp
    rw [e]
    exact ⟨diagonal_nonzero d a ha x hx, rfl⟩

/-- Expanded conclusion so one can check the exact quantifiers without
unfolding Uniform. Neither geometric hypothesis is proved here. -/
theorem morton_silverman_of_geometric_inputs {N d D : ℕ}
    (Good : ∀ (s : ∀ i, Large N d D i) (M : Model s), Lift M → Prop)
    (extract : ∀ s, ∃ (M : Model s) (B : Lift M), Good s M B ∧ M.Reconstructs)
    (extendSections : ∀ s M B, Good s M B → B.Controlled → M.Extends) :
    ∃ L : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
      ∀ f : Pt K N → Pt K N, Presented d f →
        ∃ S : Finset (Pt K N), S.card ≤ L ∧
          ∀ x, x ∈ S ↔ ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x :=
  uniform_of_geometric_inputs Good extract extendSections

/-- The full Vojta input is supplied by the imported proof. Construction of the
geometric families remains an explicit hypothesis in dimensions at least two. -/
theorem uniform_of_geometric_construction (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (geom : 2 ≤ N → GeometricConstruction N d D) : Uniform N d D := by
  rcases N with _ | _ | n
  · exact uniform_zero d D
  · exact uniform_one d D hd hD
  · exact uniform_from_geometry hd hD OAI.NumberTheory.Vojta.truncated_height_inequality
      (geom (by omega))

/-- The unresolved input consists of the simultaneous sections, sampling
and the uniform divisor comparisons in the higher-dimensional case. -/
theorem uniform_of_section_construction (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (sections : 2 ≤ N → SectionConstruction N d D) : Uniform N d D := by
  rcases N with _ | _ | n
  · exact uniform_zero d D
  · exact uniform_one d D hd hD
  · exact uniform_from_sections hd hD OAI.NumberTheory.Vojta.truncated_height_inequality
      (sections (by omega))

/-- A proof of the construction on a sparse sequence of products would
complete the higher-dimensional case. All numerical and sampling bounds
are derived from geometric data at the generic point. -/
theorem uniform_of_spread_construction (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (spread : 2 ≤ N → SpreadConstruction N d D) : Uniform N d D := by
  rcases N with _ | _ | n
  · exact uniform_zero d D
  · exact uniform_one d D hd hD
  · exact uniform_from_spreads hd hD OAI.NumberTheory.Vojta.truncated_height_inequality
      (spread (by omega))

/-- A different sufficient condition using Jacobians on fields generated
by bounded coordinates. The sublinear cost condition is still open. -/
theorem uniform_of_differential_construction (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (diff : 2 ≤ N → DifferentialConstruction N d D) : Uniform N d D := by
  rcases N with _ | _ | n
  · exact uniform_zero d D
  · exact uniform_one d D hd hD
  · exact uniform_from_tests hd (diff (by omega))

/-- On the ordinary marked span, a finite ideal test of sufficiently
low cost would suffice. Only the linear cost estimate has been proved. -/
theorem uniform_of_marked_extension (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (ext : 2 ≤ N → MarkedExtension N d D) : Uniform N d D := by
  rcases N with _ | _ | n
  · exact uniform_zero d D
  · exact uniform_one d D hd hD
  · exact uniform_from_marked hd (ext (by omega))

end MSPN

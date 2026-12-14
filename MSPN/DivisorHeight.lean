import MSPN.SectionHeight
import MSPN.DivisorBound

/-!
# Divisor estimates from line-bundle identities

A base system, the original and iterated projections, and the system of
adjoint sections determine the height bounds. The effective correction
has a section required to generate only at the points in question.
-/
namespace MSPN.SectionHeight
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison
open scoped Classical
noncomputable section

variable {X : Scheme.{0}} [IsIntegral X] {α : Type}
    {n b q Q j : ℕ} {Y : TotalSpace}

def System.height (S : System X α) (π : X ⟶ sp ℚ) [IsProper π] : AlgPt π → ℝ :=
  ((arithmetic π).weil S.L S.line).height.choose

theorem System.weil (S : System X α) (π : X ⟶ sp ℚ) [IsProper π] :
    Weil S.L (S.height π) :=
  ((arithmetic π).weil S.L S.line).height.choose_spec

private theorem height_rep {F : Type} [Field F] [NumberField F] (z : MSPN.Pt F q) :
    ht z.rep = normalizedProjectiveHeight z := by
  rw [ht, normalizedProjectiveHeight, ← Projectivization.logHeight_mk z.rep_nonzero,
    Projectivization.mk_rep, NumberField.totalWeight_eq_finrank]

theorem System.projections (π : X ⟶ sp ℚ) [IsProper π]
    (P : Fin n → System X (Fin (q+1))) (gen : ∀ i, (P i).Generated) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (y : sp F ⟶ X) (x : AlgPt π)
      (p : Fin n → MSPN.Pt F q), supp y = supp x.val →
      (∀ i, (P i).Realizes y (p i).rep) →
      ∑ i, (P i).height π x ≤ (∑ i, normalizedProjectiveHeight (p i)) + C := by
  choose c hc using fun i => (P i).upper_cost ((P i).weil π) (gen i)
  refine ⟨∑ i, c i,?_⟩
  intro F _ _ y x p hy hp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← height_rep]
  exact hc i y x _ hy (hp i)

/-- The graph height occurs through one base line bundle. Its power
in the adjunction identity may be rounded, with the bound imposed
after clearing denominators. -/
structure Decomposition (Y : TotalSpace) (n b q Q j : ℕ) (α : Type) where
  base : System Y.X (Fin (b+1))
  P : Fin n → System Y.X (Fin (q+1))
  G : Fin n → System Y.X (Fin (q+1))
  J : System Y.X α
  baseGen : base.Generated
  pGen : ∀ i, (P i).Generated
  gGen : ∀ i, (G i).Generated
  D : Y.X.Modules
  line : IsLine D
  effective : Γ(D, ⊤)
  rA : ℕ
  rK : ℕ
  ample : Y.A ≅ appendLines (tensorPow base.L rA) (fun i => (P i).L)
  adjoint : tensor (tensorPow J.L Q) D ≅
    appendLines (tensor (tensorPow (logCanonicalBundle Y.π Y.boundary) Q)
      (tensorPow base.L rK)) (fun i => tensorPow (G i).L j)

namespace Decomposition

variable (S : Decomposition Y n b q Q j α)

/-- The section evaluations are projective. The effective section must
be nonzero, and we stay off the base locus of J. -/
structure Realizes {F : Type} [Field F] (y : sp F ⟶ Y.X) (z : MSPN.Pt F b)
    (p g : Fin n → MSPN.Pt F q) (w : α → F) : Prop where
  base : S.base.Realizes y z.rep
  original : ∀ i, (S.P i).Realizes y (p i).rep
  image : ∀ i, (S.G i).Realizes y (g i).rep
  adjoint : S.J.Realizes y w
  nonzero : w ≠ 0
  outside : Generates S.D S.effective (supp y) trivial

theorem ample_bound :
    ∃ C : ℝ, ∀ x : AlgPt Y.π, Y.hA x ≤
      S.rA * S.base.height Y.π x + (∑ i, (S.P i).height Y.π x) + C := by
  have ha := append_weil (pow_weil (S.base.weil Y.π) S.rA) (fun i => (S.P i).weil Y.π)
  obtain ⟨C,hC⟩ := iso_abs Y.ample ha S.ample
  exact ⟨C,fun x => sub_le_iff_le_add'.mp (abs_le.mp (hC x)).2⟩

theorem adjoint_bound :
    ∃ C : ℝ, ∀ x : AlgPt Y.π, Generates S.D S.effective (supp x.val) trivial →
      Q * S.J.height Y.π x ≤ Q * Y.hK x + S.rK * S.base.height Y.π x +
        j * (∑ i, (S.G i).height Y.π x) + C := by
  have hk := tensor_weil (pow_weil Y.canonical Q) (pow_weil (S.base.weil Y.π) S.rK)
  have hr := append_weil hk (fun i => pow_weil ((S.G i).weil Y.π) j)
  obtain ⟨C,hC⟩ := effective_le (pow_weil (S.J.weil Y.π) Q) hr S.line S.adjoint S.effective
  refine ⟨C,fun x hx => ?_⟩
  rw [Finset.mul_sum]
  exact hC x hx

private theorem scaled_bound {Q A B H U V g k w C : ℝ}
    (hQ : 0 < Q) (hA : U ≤ Q * A)
    (hB : V ≤ B) (hH : 0 ≤ H) (hg : 0 ≤ g)
    (he : Q * w ≤ Q * k + U * H + V * g + C) :
    w ≤ k + A * H + B / Q * g + C / Q := by
  apply (mul_le_mul_iff_right₀ hQ).mp
  have eq : Q * (B / Q) = B := mul_div_cancel₀ _ hQ.ne'
  rw [mul_add, mul_add, mul_add, ← mul_assoc Q (B / Q), eq,
    mul_div_cancel₀ _ hQ.ne']
  linarith only [he, mul_le_mul_of_nonneg_right hA hH, mul_le_mul_of_nonneg_right hB hg]

/-- The error is chosen before the field, the point and the representatives.
The only bound on the input heights is that for the base point. -/
theorem estimate [Finite α] (a : Costs) (e : ℝ) (m : ℕ) (hQ : (Q : ℝ) = e^m) (hpos : 0 < Q)
    (ha : (S.rA : ℝ) ≤ a.base) (hk : (S.rK : ℝ) ≤ Q * a.base) (hj : (j : ℝ) ≤ a.adj) :
    ∃ E : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : AlgPt Y.π)
      (y : sp F ⟶ Y.X) (z : MSPN.Pt F b) (p g : Fin n → MSPN.Pt F q) (w : α → F)
      (H : ℝ), supp y = supp x.val → S.Realizes y z p g w → normalizedProjectiveHeight z ≤ H →
      DivisorEstimate a e m H E (Y.hK x) (Y.hA x) (ht w)
        (fun i => normalizedProjectiveHeight (p i)) (fun i => normalizedProjectiveHeight (g i)) := by
  obtain ⟨A,hA⟩ := S.ample_bound
  obtain ⟨K,hK⟩ := S.adjoint_bound
  obtain ⟨B,hB⟩ := S.base.upper_cost (S.base.weil Y.π) S.baseGen
  obtain ⟨P,hP⟩ := System.projections Y.π S.P S.pGen
  obtain ⟨G,hG⟩ := System.projections Y.π S.G S.gGen
  obtain ⟨J,hJ⟩ := S.J.lower_cost (S.J.weil Y.π)
  let EA := A + S.rA * B + P
  let EK := K + S.rK * B + j * G + Q * J
  refine ⟨max EA (EK / Q),?_⟩
  intro F _ _ x y z p g w H hy hr hz
  have hH := (ht_nonneg z.rep).trans ((height_rep z).le.trans hz)
  have hb : S.base.height Y.π x ≤ H + B :=
    (hB y x _ hy hr.base).trans (add_le_add_left ((height_rep z).le.trans hz) _)
  have heff : Generates S.D S.effective (supp x.val) trivial := hy ▸ hr.outside
  have hq : (0 : ℝ) < Q := by exact_mod_cast hpos
  constructor
  · refine le_trans ?_ (add_le_add le_rfl (le_max_left EA (EK / Q)))
    unfold EA
    linarith only [hA x, hP y x p hy hr.original,
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg S.rA),
      mul_le_mul_of_nonneg_right ha hH]
  · rw [← hQ]
    refine le_trans ?_ (add_le_add le_rfl (le_max_right EA (EK / Q)))
    have hgn : 0 ≤ ∑ i, normalizedProjectiveHeight (g i) :=
      Finset.sum_nonneg fun i _ => (ht_nonneg (g i).rep).trans (height_rep (g i)).le
    apply scaled_bound hq hk hj hH hgn
    unfold EK
    linarith only [hK x heff, mul_le_mul_of_nonneg_left (hJ y x w hy hr.adjoint hr.nonzero) hq.le,
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg S.rK),
      mul_le_mul_of_nonneg_left (hG y x g hy hr.image) (Nat.cast_nonneg j)]

end Decomposition
end
end MSPN.SectionHeight

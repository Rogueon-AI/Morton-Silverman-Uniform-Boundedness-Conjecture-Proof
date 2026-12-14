import MSPN.Chart
import MSPN.Integral
import MSPN.Lift

/-!
# Conditional reduction with fixed polynomial coordinates

The uniform coefficient bound follows from an integral chart. Columns
use only the actual determinant grids. Both constructions remain inputs.
-/
namespace MSPN
open Filter
open scoped Classical
noncomputable section
variable {N d D : ℕ} {s : ∀ i, Large N d D i}

def chartValue {k J : ℕ} {K : Type} [Field K]
    (P : Fin k → MvPolynomial (Fin J) ℤ) (x : Fin J → K) : Fin k → K :=
  fun i => (P i).eval₂ (Int.castRingHom K) x

/-- The threshold is uniform in the field, input and height scale. -/
theorem lower_of_chart {p : Rates} {k : ℕ} (P : Fin k → MvPolynomial (Fin p.J) ℤ)
    (hr : ∀ i, (P i).totalDegree ≤ p.r) :
    ∀ᶠ E : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K] (x : Fin p.J → K)
      (H : ℝ), chartValue P x ≠ 0 → H - 1 ≤ ht (chartValue P x) →
      Lower p H E (fun j => ![x j, 1]) := by
  obtain ⟨B,hB⟩ := ht_integer_bound (chartTensor p.r P)
  filter_upwards [eventually_ge_atTop
    (Real.log (Nat.card (Fin p.r × Fin p.J → Fin 2)) + B)] with E hE
  intro K _ _ x H hn hm
  refine ⟨k, chartValue P x, fun t => (chartTensor p.r P t : K), 1,
    one_ne_zero, hn, hm, (add_le_add le_rfl (hB K)).trans hE, ?_⟩
  rw [one_smul]
  exact combine_chartTensor P hr x

namespace Model
variable (M : Model s)

/-- The same integral polynomials apply to all repetitions. The last
inequality is what graph minimization must supply. -/
def HasChart : Prop :=
  ∃ (k : ℕ) (P : Fin k → MvPolynomial (Fin M.p.J) ℤ), (∀ i, (P i).totalDegree ≤ M.p.r) ∧
    ∀ n, 0 < n → Generically (M.marks n) (fun z =>
      ∀ᶠ i in atTop, ∀ b, ∃ x : Fin M.p.J → (s (M.sub i)).K,
        M.val n z i b = (fun j => ![x j, 1]) ∧ chartValue P x ≠ 0 ∧
        M.H i - 1 ≤ ht (chartValue P x))

theorem reconstructs_of_chart (h : M.HasChart) : M.Reconstructs := by
  obtain ⟨k,P,hr,hopen⟩ := h
  intro n hn
  obtain ⟨U,hu,hn',hok⟩ := hopen n hn
  refine ⟨U,hu,hn',?_⟩
  intro z hz hzu
  unfold Row
  filter_upwards [lower_of_chart (p := M.p) P hr] with E hE
  filter_upwards [hok z hz hzu] with i hi
  constructor
  · intro b j
    obtain ⟨x,hx,_⟩ := hi b
    rw [hx]
    exact Function.ne_iff.mpr ⟨1,one_ne_zero⟩
  · intro b
    obtain ⟨x,hx,h₁,h₂⟩ := hi b
    rw [hx]
    exact hE _ x _ h₁ h₂

def HasGrids : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ ε : ℚ, 0 < ε → ∀ j : Fin M.p.J,
    Generically (M.marks n) (fun z =>
      ∀ᶠ E : ℝ in atTop, ∀ᶠ i in atTop,
        RawGrid M.p m ε (M.H i) E (fun b => M.val n z i b j))

theorem extends_of_grids (h : M.HasGrids) : M.Extends := by
  intro n m hn hm ε he j
  obtain ⟨U,hu,hne,hok⟩ := h n m hn hm ε he j
  refine ⟨U,hu,hne,?_⟩
  intro z hz hzu
  unfold Col
  filter_upwards [hok z hz hzu] with E hE
  filter_upwards [hE] with i hi
  exact Or.inl hi

end Model

/-- The geometric construction from an arbitrary bad sequence is open. -/
theorem uniform_of_charts_and_grids
    (construct : ∀ s : ∀ i, Large N d D i, ∃ (M : Model s) (B : Lift M),
      M.HasChart ∧ (B.Controlled → M.HasGrids)) : Uniform N d D := by
  apply uniform_of_no_sequence
  intro s
  obtain ⟨M,B,hc,hg⟩ := construct s
  obtain ⟨hb,ht⟩ := B.control
  exact M.incompatible ht (M.reconstructs_of_chart hc) (M.extends_of_grids (hg hb))

end
end MSPN

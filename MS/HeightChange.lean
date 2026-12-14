import MS.Projective
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Absolute logarithmic projective height under a change of coordinates. -/
namespace Morton

open Height Interpolation Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

private lemma ordinary_pair (v : K × K) :
    ordinary (project v) = logHeight ![v.1,v.2] / Module.finrank ℚ K := by
  rw [← logHeight₁_div_eq_logHeight]
  unfold project
  split
  · next h => rw [h, div_zero, logHeight₁_zero, zero_div]; rfl
  · rfl

/-- A fixed two-by-two matrix increases projective height by a bounded amount. -/
lemma ordinary_linear_bound (a b c e : K) :
    ∃ C : ℝ, ∀ v : K × K,
      ordinary (project (a*v.1 + b*v.2, c*v.1 + e*v.2)) ≤ C + ordinary (project v) := by
  let A : Fin 2 × Fin 2 → K := fun ij => ![![a,b], ![c,e]] ij.1 ij.2
  refine ⟨(totalWeight K * Real.log (Nat.card (Fin 2)) + logHeight A) /
    Module.finrank ℚ K, ?_⟩
  intro v
  have he : (fun j => ∑ i, A (j,i) * ![v.1,v.2] i) = ![a*v.1 + b*v.2, c*v.1 + e*v.2] := by
    funext j
    fin_cases j <;> simp [Fin.sum_univ_two, A]
  have hb := logHeight_linearMap_apply_le A ![v.1,v.2]
  rw [he] at hb
  rw [ordinary_pair, ordinary_pair v, ← add_div]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)

/-- A projective change of coordinates alters the ordinary logarithmic height by
at most a constant independent of the point. -/
theorem ordinary_coordinate_bound (M : Change K) :
    ∃ C : ℝ, ∀ p : Option K, |ordinary (coordinate M p) - ordinary p| ≤ C := by
  obtain ⟨A, hA⟩ := ordinary_linear_bound M.a M.b M.c M.e
  obtain ⟨B, hB⟩ := ordinary_linear_bound (M.e*M.det⁻¹) (-M.b*M.det⁻¹)
    (-M.c*M.det⁻¹) (M.a*M.det⁻¹)
  refine ⟨max A B, ?_⟩
  intro p
  have hf : ordinary (project (M.act (lift p))) ≤ A + ordinary (project (lift p)) :=
    hA (lift p)
  have hb : ordinary (project (M.back (M.act (lift p)))) ≤ B +
      ordinary (project (M.act (lift p))) := hB (M.act (lift p))
  rw [project_lift] at hf
  rw [M.back_act, project_lift] at hb
  change |ordinary (project (M.act (lift p))) - ordinary p| ≤ max A B
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_iff_le_add.mpr hf).trans (le_max_left _ _),
    (sub_le_iff_le_add.mpr hb).trans (le_max_right _ _)⟩

/-- Exponential rescaling removes the bounded contribution of a fixed frame.
This holds along every sequence, including orbits that visit infinity. -/
theorem tendsto_of_coordinate (M : Change K) (u : ℕ → Option K) {d : ℕ} {h : ℝ}
    (hd : 2 ≤ d)
    (hu : Tendsto (fun n => ordinary (coordinate M (u n)) / (d : ℝ)^n) atTop (𝓝 h)) :
    Tendsto (fun n => ordinary (u n) / (d : ℝ)^n) atTop (𝓝 h) := by
  obtain ⟨C, hC⟩ := ordinary_coordinate_bound M
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have hz : Tendsto (fun n : ℕ => C / (d : ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hd')
  have hl := hu.sub hz
  have hr := hu.add hz
  rw [sub_zero] at hl
  rw [add_zero] at hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
  · intro n
    dsimp only
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) n)
    exact sub_le_comm.mp (abs_sub_le_iff.mp (hC (u n))).1
  · intro n
    dsimp only
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) n)
    exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hC (u n))).2

end Morton

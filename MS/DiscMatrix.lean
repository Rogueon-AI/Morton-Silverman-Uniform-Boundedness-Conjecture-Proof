import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace MortDiscMatrix
open NumberField Module Finset Matrix Height
noncomputable section
open scoped Classical

variable {E : Type} [Field E] [NumberField E]

/-- An integral rational basis generates a full-rank sublattice, whose
index squared is the factor between the two discriminants. -/
lemma integral_factor (B : Basis (Fin (finrank ℚ E)) ℚ E) (hint : ∀ i, IsIntegral ℤ (B i)) :
    ∃ z : ℤ, z ≠ 0 ∧ Algebra.discr ℚ B = (z : ℚ)^2 * (NumberField.discr E : ℚ) := by
  let e := B.indexEquiv (integralBasis E)
  let b := B.reindex e
  let M := (integralBasis E).toMatrix b
  have hcoeff : IsIntegral ℤ M.det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 E := ⟨B (e.symm j), hint _⟩
    have he : b j = algebraMap (𝓞 E) E x := by
      simp only [b,Basis.coe_reindex,Function.comp_apply]
      rfl
    unfold M
    rw [Basis.toMatrix_apply, he, integralBasis_repr_apply]
    exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hcoeff
  have he : Algebra.discr ℚ B = (z : ℚ)^2 * (NumberField.discr E : ℚ) := by
    have hh := Algebra.discr_of_matrix_vecMul (integralBasis E) M
    unfold M at hh
    rw [Basis.toMatrix_map_vecMul] at hh
    change Algebra.discr ℚ b = M.det ^ 2 * _ at hh
    rw [← NumberField.coe_discr, ← hz] at hh
    simpa [b,Basis.coe_reindex,Algebra.discr_reindex] using hh
  refine ⟨z,?_,he⟩
  intro h
  exact Algebra.discr_not_zero_of_basis ℚ B (by simp [h] at he; exact he)

lemma embedding_bound (σ : E →ₐ[ℚ] ℂ) (x : E) :
    ‖σ x‖ ≤ Real.exp (logHeight₁ x) := by
  let v := InfinitePlace.mk σ.toRingHom
  have h : Real.posLog (v x) ≤ logHeight₁ x := by
    rw [NumberField.logHeight₁_eq]
    apply le_trans _ (le_add_of_nonneg_right (finsum_nonneg fun _ => Real.posLog_nonneg))
    have hm : 1 ≤ (v.mult : ℝ) := Nat.one_le_cast.mpr InfinitePlace.mult_pos
    apply le_trans (le_mul_of_one_le_left Real.posLog_nonneg hm)
    exact single_le_sum (s := univ) (f := fun w : InfinitePlace E =>
      (w.mult : ℝ) * Real.posLog (w x)) (fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (mem_univ v)
  change v x ≤ _
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < v x := v.val.pos hx
  exact (Real.log_le_iff_le_exp hpos).mp ((le_max_right _ _).trans h)

/-- Leibniz expansion with a uniform entry bound. -/
lemma determinant_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (Y : ℝ) (hM : ∀ i j, ‖M i j‖ ≤ Real.exp Y) :
    ‖M.det‖ ≤ (n : ℝ)^n * (Real.exp Y)^n := by
  rw [Matrix.det_apply']
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (Real.exp Y)^n := by
      apply sum_le_sum
      intro σ _
      have hu : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
      rw [norm_mul,hu,one_mul,norm_prod]
      simpa using (prod_le_prod₀ (s := univ)
        (f := fun i : Fin n => ‖M (σ i) i‖) (g := fun _ => Real.exp Y)
        (fun _ _ => norm_nonneg _) (fun _ _ => hM _ _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.exp_pos _).le _)
      exact_mod_cast Nat.factorial_le_pow n

/-- The absolute field discriminant is bounded by the square of the
embedding determinant of any rational basis of integral elements. -/
theorem disc_le_det (B : Basis (Fin (finrank ℚ E)) ℚ E) (hint : ∀ i, IsIntegral ℤ (B i))
    (e : Fin (finrank ℚ E) ≃ (E →ₐ[ℚ] ℂ)) :
    ((NumberField.discr E).natAbs : ℝ) ≤ ‖(Algebra.embeddingsMatrixReindex ℚ ℂ B e).det‖^2 := by
  obtain ⟨z,hz,he⟩ := integral_factor B hint
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ B e
  rw [he,map_mul,map_pow,map_intCast,map_intCast] at h
  rw [← norm_pow, ← h,norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
    ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
  have hz1 : (1 : ℝ) ≤ z.natAbs := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hz)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hz1)

/-- The height here is Mathlib's unnormalized sum over places. The
estimate retains separate bounds for the factorial and the entries. -/
theorem discriminant_raw {D : ℕ} (hD : finrank ℚ E ≤ D)
    (B : Basis (Fin (finrank ℚ E)) ℚ E) (hint : ∀ i, IsIntegral ℤ (B i))
    {Y : ℝ} (hY : 0 ≤ Y) (hB : ∀ i, logHeight₁ (B i) ≤ Y) :
    Real.log (NumberField.discr E).natAbs ≤ 2 * ((D : ℝ)^2 + D * Y) := by
  let n := finrank ℚ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hnD : (n : ℝ) ≤ D := Nat.cast_le.mpr hD
  let e : Fin n ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,AlgHom.card])
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ B e
  have hM : ∀ i j, ‖M i j‖ ≤ Real.exp Y := by
    intro i j
    exact (embedding_bound (e j) (B i)).trans (Real.exp_le_exp.mpr (hB i))
  have hdet := determinant_bound M Y hM
  have hpos : (0 : ℝ) < (NumberField.discr E).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E))
  have h := Real.log_le_log hpos
    ((disc_le_det B hint e).trans (pow_le_pow_left₀ (norm_nonneg _) hdet 2))
  rw [Real.log_pow, Real.log_mul (pow_pos hn n).ne' (pow_pos (Real.exp_pos Y) n).ne',
    Real.log_pow, Real.log_pow, Real.log_exp, Nat.cast_ofNat] at h
  apply h.trans
  have hlog := Real.log_le_self hn.le
  calc
    _ ≤ 2 * ((n : ℝ) * n + n * Y) := by gcongr
    _ ≤ 2 * ((D : ℝ) * D + D * Y) := by gcongr
    _ = _ := by ring

/-- A uniform linear estimate for any common height bound of at least one. -/
theorem discriminant_general {D : ℕ} (hD : finrank ℚ E ≤ D)
    (B : Basis (Fin (finrank ℚ E)) ℚ E) (hint : ∀ i, IsIntegral ℤ (B i))
    {Y : ℝ} (hY : 1 ≤ Y) (hB : ∀ i, logHeight₁ (B i) ≤ Y) :
    Real.log (NumberField.discr E).natAbs ≤ 4 * (D : ℝ)^2 * Y := by
  have hd : 1 ≤ (D : ℝ) := Nat.one_le_cast.mpr (le_trans Module.finrank_pos hD)
  have h0 : 0 ≤ Y := zero_le_one.trans hY
  have h₁ := le_mul_of_one_le_right (sq_nonneg (D : ℝ)) hY
  have h₂ : (D : ℝ) * Y ≤ (D : ℝ)^2 * Y :=
    mul_le_mul_of_nonneg_right (by rw [pow_two]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hd) h0
  apply (discriminant_raw hD B hint h0 hB).trans
  linarith

/-- The height bound furnished by a short-product integral basis. -/
theorem discriminant {D : ℕ} (hD : finrank ℚ E ≤ D)
    (B : Basis (Fin (finrank ℚ E)) ℚ E) (hint : ∀ i, IsIntegral ℤ (B i))
    {X : ℝ} (hX : 1 ≤ X) (hB : ∀ i, logHeight₁ (B i) ≤ (D : ℝ)^3 * X * 4) :
    Real.log (NumberField.discr E).natAbs ≤ 10 * (D : ℝ)^5 * X := by
  have hd : 1 ≤ (D : ℝ) := Nat.one_le_cast.mpr (le_trans Module.finrank_pos hD)
  have h₁ : (D : ℝ)^2 ≤ (D : ℝ)^5 * X :=
    (pow_le_pow_right₀ hd (by decide : 2 ≤ 5)).trans
      (le_mul_of_one_le_right (by positivity) hX)
  have h₂ : (D : ℝ)^4 * X ≤ (D : ℝ)^5 * X :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide : 4 ≤ 5))
      (zero_le_one.trans hX)
  apply (discriminant_raw hD B hint (Y := (D : ℝ)^3 * X * 4) (by positivity) hB).trans
  linarith

end
end MortDiscMatrix

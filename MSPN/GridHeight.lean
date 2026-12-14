import MSPN.Grid
import MSPN.Tensor
import Mathlib.NumberTheory.Height.NumberField

/-! The height identity and determinant expansion for the grids of §11. -/

namespace MSPN

open Height Finset
noncomputable section

variable {n a : ℕ} {L K : Type} [Field K] [NumberField K]

lemma logHeight_bit (p q : K) :
    logHeight (fun b : Bool => if b then p else q) = logHeight₁ (p / q) := by
  rw [← logHeight_comp_equiv finTwoEquiv, logHeight₁_div_eq_logHeight, logHeight_swap]
  congr 1
  funext b
  fin_cases b <;> rfl

/-- The height of every bit-indexed product with a common nonzero scalar.
It suffices that the entry with all denominator choices is nonzero. -/
theorem logHeight_grid_product (B : (Fin n → Bool) → K) (p q : Fin n → K)
    (k : K) (e : ℕ)
    (h : ∀ τ, B τ = k * ∏ s, (if τ s then p s else q s) ^ e)
    (h₀ : B (fun _ => false) ≠ 0) :
    logHeight B = (e : ℝ) * ∑ s, logHeight₁ (p s / q s) := by
  let X := fun (s : Fin n) (b : Bool) => if b then p s / q s else 1
  have hn : ∀ s, X s ≠ 0 := fun s hs => one_ne_zero (congrFun hs false)
  let Y := fun τ : Fin n → Bool => ∏ s, X s (τ s)
  have hb : B = B (fun _ => false) • (Y ^ e) := by
    funext τ
    rw [Pi.smul_apply, smul_eq_mul, Pi.pow_apply, mul_comm, ← div_eq_iff h₀,
      grid_normalization B p q k e h h₀ τ]
    unfold Y
    rw [← prod_pow]
    exact prod_congr rfl fun s _ => by cases τ s <;> simp [X]
  rw [hb, logHeight_smul_eq_logHeight _ h₀, logHeight_pow]
  unfold Y
  rw [logHeight_fun_prod_eq (ι := fun _ : Fin n => Bool) hn]
  congr 1
  exact sum_congr rfl fun s _ => by simpa using logHeight_bit (p s / q s) 1

/-- Exact global height of the determinant-product vector of §11. The
scalar on each tuple and the common basis matrix may be arbitrary,
subject only to nonvanishing of the all-denominator entry. -/
theorem logHeight_gridValue_pair [Fintype L] [DecidableEq L]
    (x : Fin n → Fin a → L) (z star : Fin n → L) (i l : Fin n → Fin a)
    (v : Fin n → L → Fin a → K)
    (C : Matrix (Fin n → Fin a) (Fin n → Fin a) K)
    (w : (Fin n → L) → K) :
    let u := fun s => pairLabel (x s) (z s) (star s) (i s) (l s)
    let W := fun (c : Fin n → L) (r : Fin n → Fin a) =>
      w c * ∑ k : Fin n → Fin a, C r k * ∏ s, v s (c s) (k s)
    let D := fun s => replacementDet (v s) (x s)
    gridValue u W (fun _ => false) ≠ 0 →
      logHeight (gridValue u W) = (((2*a) ^ (n-1) : ℕ) : ℝ) *
        ∑ s, logHeight₁ ((D s (i s) (z s) * D s (l s) (star s)) /
          (D s (l s) (z s) * D s (i s) (star s))) := by
  intro u W D h₀
  refine logHeight_grid_product _ _ _
    ((∏ c, w c ^ tupleCount (fun s => u s false) c) * C.det ^ (2 ^ n)) _ ?_ h₀
  intro τ
  refine (gridValue_pair x z star i l v C w τ).trans ?_
  rw [mul_assoc]
  congr 2
  refine prod_congr rfl fun s _ => ?_
  cases τ s <;> simp [D, mul_comm]

abbrev GridSlot (n a : ℕ) := Fin n → Bool × Fin a
abbrev GridPerm (n a : ℕ) := (Fin n → Bool) → Equiv.Perm (Fin n → Fin a)

/-- Repeated columns in the fixed order of the denominator grids. -/
def gridLabel (u : Fin n → Bool → Bool × Fin a → L) (p : GridSlot n a) : Fin n → L :=
  fun s => u s false (p s)

omit [NumberField K] in
lemma gridLabel_ne_zero {u : Fin n → Bool → Bool × Fin a → L}
    {W : (Fin n → L) → (Fin n → Fin a) → K}
    (h : gridValue u W (fun _ => false) ≠ 0) (p : GridSlot n a) :
    W (gridLabel u p) ≠ 0 := by
  unfold gridValue at h
  intro hp
  apply prod_ne_zero_iff.mp h (fun s => (p s).1) (mem_univ _)
  apply Matrix.det_eq_zero_of_column_eq_zero (fun s => (p s).2)
  exact fun r => congrFun hp r

theorem grid_reorder [DecidableEq L] (u : Fin n → Bool → Bool × Fin a → L)
    (h : ∀ s b c, axisCount (u s b) c = axisCount (u s false) c) (τ : Fin n → Bool) :
    ∃ e : GridSlot n a ≃ (Fin n → Bool) × (Fin n → Fin a),
      ∀ p s, u s (τ s) ((e p).1 s, (e p).2 s) = gridLabel u p s := by
  let f := gridLabel u
  let g := fun (p : GridSlot n a) s => u s (τ s) (p s)
  have he (c : Fin n → L) : Fintype.card {p // f p = c} = Fintype.card {p // g p = c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact tupleCount_balanced u h (fun _ => false) τ c
  let E := fun c => Fintype.equivOfCardEq (he c)
  refine ⟨(Equiv.ofFiberEquiv E).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ => Bool) (fun _ => Fin a)), ?_⟩
  exact fun p s => congrFun (Equiv.ofFiberEquiv_map E p) s

def gridSign (K : Type) [Field K] (ρ : GridPerm n a) : K :=
  ∏ σ, ((Equiv.Perm.sign (ρ σ) : ℤ) : K)

lemma gridSign_height : logHeight (gridSign (n := n) (a := a) K) = 0 := by
  have h : (gridSign (n := n) (a := a) K) ^ 2 = 1 := by
    funext ρ
    simp only [Pi.pow_apply, gridSign, ← prod_pow, ← Int.cast_pow,
      ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one, prod_const_one,
      Pi.one_apply]
  have hh := logHeight_pow (gridSign (n := n) (a := a) K) 2
  rw [h, logHeight_one] at hh
  simpa using hh.symm

omit [NumberField K] in
/-- Every signed summand is a coordinate of the *same* tensor of input
columns for every τ. The selector is independent of the values of W. -/
theorem gridValue_expansion [DecidableEq L] (u : Fin n → Bool → Bool × Fin a → L)
    (h : ∀ s b c, axisCount (u s b) c = axisCount (u s false) c) :
    ∃ F : (Fin n → Bool) × GridPerm n a → GridSlot n a → Fin n → Fin a,
      ∀ W : (Fin n → L) → (Fin n → Fin a) → K,
        gridValue u W = fun τ => ∑ ρ : GridPerm n a,
          box (W ∘ gridLabel u) (F (τ,ρ)) * gridSign K ρ := by
  choose E hE using grid_reorder u h
  refine ⟨fun t p => t.2 (E t.1 p).1 (E t.1 p).2, ?_⟩
  intro W
  funext τ
  unfold gridValue
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [prod_mul_distrib, mul_comm]
  congr 1
  rw [← Fintype.prod_prod_type', ← (E τ).prod_comp]
  unfold box
  refine prod_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, hE]

/-- Sharp determinant-count constant in the upper bound of §11. The
linear-map inequality is applied to the matrix of selected tensor
entries and the vector of signs, so its input dimension counts just
the permutation choices in the Leibniz expansion. -/
theorem ht_gridValue_le [DecidableEq L] (u : Fin n → Bool → Bool × Fin a → L)
    (h : ∀ s b c, axisCount (u s b) c = axisCount (u s false) c)
    (W : (Fin n → L) → (Fin n → Fin a) → K)
    (hw : ∀ p, W (gridLabel u p) ≠ 0) :
    ht (gridValue u W) ≤ (2 : ℝ)^n * Real.log (Nat.factorial (a ^ n)) +
      ∑ p, ht (W (gridLabel u p)) := by
  obtain ⟨F, hF⟩ := gridValue_expansion (K := K) u h
  let X := box (W ∘ gridLabel u)
  have h₁ := logHeight_linearMap_apply_le (X ∘ F) (gridSign K)
  rw [gridSign_height, add_zero] at h₁
  have h₂ := h₁.trans (add_le_add_right (logHeight_comp_le F X) _)
  have h₃ := div_le_div_of_nonneg_right h₂ (weight_pos K).le
  rw [add_div, mul_comm (totalWeight K : ℝ),
    mul_div_cancel_right₀ _ (weight_pos K).ne'] at h₃
  have hcard : Nat.card (GridPerm n a) = (Nat.factorial (a ^ n)) ^ (2^n) := by
    simp [GridPerm, Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [hcard, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h₃
  rw [hF W, ← ht_box (x := fun p => W (gridLabel u p)) hw]
  exact h₃

/-- Inequality (7), in absolute logarithmic heights. Any uniform upper
bound H on the occurring tuple heights may be used. -/
theorem grid_height_bound [Fintype L] [DecidableEq L]
    (hn : 0 < n) (ha : 0 < a)
    (x : Fin n → Fin a → L) (z star : Fin n → L) (i l : Fin n → Fin a)
    (v : Fin n → L → Fin a → K)
    (C : Matrix (Fin n → Fin a) (Fin n → Fin a) K)
    (w : (Fin n → L) → K) (H : ℝ) :
    let u := fun s => pairLabel (x s) (z s) (star s) (i s) (l s)
    let W := fun (c : Fin n → L) (r : Fin n → Fin a) =>
      w c * ∑ k : Fin n → Fin a, C r k * ∏ s, v s (c s) (k s)
    let D := fun s => replacementDet (v s) (x s)
    gridValue u W (fun _ => false) ≠ 0 →
    (∀ p, ht (W (gridLabel u p)) ≤ H) →
    (∑ s, logHeight₁ ((D s (i s) (z s) * D s (l s) (star s)) /
          (D s (l s) (z s) * D s (i s) (star s))) / (totalWeight K : ℝ)) ≤
      2 * a * H + (2 : ℝ)^n * Real.log (Nat.factorial (a ^ n)) / (2 * a)^(n-1) := by
  intro u W D h₀ hH
  have hu := ht_gridValue_le u (fun s => axisCount_pairLabel _ _ _ _ _) W
    (gridLabel_ne_zero h₀)
  have hs : (∑ p, ht (W (gridLabel u p))) ≤ (2 * (a : ℝ))^n * H := by
    refine (sum_le_sum (fun p _ => hH p)).trans ?_
    simp [GridSlot]
  have hb := hu.trans (add_le_add_right hs _)
  unfold ht at hb
  have he := logHeight_gridValue_pair x z star i l v C w h₀
  change logHeight (gridValue u W) = _ at he
  rw [he, mul_div_assoc, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hb
  have hp : (0 : ℝ) < (2 * (a : ℝ)) ^ (n-1) := by positivity
  rw [← sum_div]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add, mul_div_cancel₀ _ hp.ne', ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hn, add_comm]
  exact hb

end
end MSPN

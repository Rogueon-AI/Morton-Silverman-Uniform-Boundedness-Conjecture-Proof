import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Tensor grids in §11

For each of the `n` axes, a bit chooses a pair of determinants and another
bit chooses a member of the pair. The columns of one grid are indexed by
`Fin n → Fin a`. Over all grids the occurrences are thus indexed by
`Fin n → Bool × Fin a`. In particular, rescaling a lift is allowed to depend
on the entire tuple of labels.
-/

namespace MSPN

open Finset
open scoped Kronecker

variable {n a : ℕ} {L R : Type*}

section Labels
variable [DecidableEq L]

/-- Occurrences of one label in the two column lists of an axis. -/
def axisCount (u : Bool × Fin a → L) (c : L) : ℕ :=
  #{p | u p = c}

/-- The two lists for a coordinate ratio. The true list replaces column `i`,
the false list replaces column `l`. The bit `τ` chooses which list gets `z`;
the other gets the star. -/
def pairLabel (x : Fin a → L) (z star : L) (i l : Fin a)
    (τ : Bool) (p : Bool × Fin a) : L :=
  if p.2 = (if p.1 then i else l) then (if p.1 = τ then z else star) else x p.2

/-- Exchanging the two replacement slots is an explicit bijection on
occurrences, including when the input labels themselves coincide. -/
theorem axisCount_pairLabel (x : Fin a → L) (z star : L) (i l : Fin a)
    (τ : Bool) (c : L) :
    axisCount (pairLabel x z star i l τ) c =
      axisCount (pairLabel x z star i l false) c := by
  cases τ with
  | false => rfl
  | true =>
    apply card_equiv (Equiv.swap (true, i) (false, l))
    rintro ⟨b, j⟩
    simp only [mem_filter, mem_univ, true_and]
    cases b
    · by_cases h : j = l <;> simp [pairLabel, Equiv.swap_apply_def, h]
    · by_cases h : j = i <;> simp [pairLabel, Equiv.swap_apply_def, h]

/-- Count the occurrences of a whole label tuple over all choices of one
of the two determinants per axis and one column per determinant. -/
def tupleCount (u : Fin n → Bool × Fin a → L) (c : Fin n → L) : ℕ :=
  #{p : Fin n → Bool × Fin a | (fun s => u s (p s)) = c}

theorem tupleCount_eq_prod (u : Fin n → Bool × Fin a → L) (c : Fin n → L) :
    tupleCount u c = ∏ s, axisCount (u s) (c s) := by
  have h : ({p : Fin n → Bool × Fin a | (fun s => u s (p s)) = c} :
      Finset (Fin n → Bool × Fin a)) =
      Fintype.piFinset (fun s => {q | u s q = c s}) := by
    ext p
    simp [Fintype.mem_piFinset, funext_iff]
  unfold tupleCount axisCount
  rw [h, Fintype.card_piFinset]

/-- Axis balance implies balance for every full tuple, even if some
labels occur repeatedly or are absent. -/
theorem tupleCount_balanced (u : Fin n → Bool → Bool × Fin a → L)
    (h : ∀ s b c, axisCount (u s b) c = axisCount (u s false) c)
    (τ τ' : Fin n → Bool) (c : Fin n → L) :
    tupleCount (fun s => u s (τ s)) c = tupleCount (fun s => u s (τ' s)) c := by
  rw [tupleCount_eq_prod, tupleCount_eq_prod]
  exact prod_congr rfl fun s _ => (h s (τ s) (c s)).trans (h s (τ' s) (c s)).symm

theorem sum_tupleCount [Fintype L] (u : Fin n → Bool × Fin a → L) :
    ∑ c, tupleCount u c = (2 * a) ^ n := by
  simpa [tupleCount, Fintype.card_fun] using
    (sum_fiberwise (univ : Finset (Fin n → Bool × Fin a))
      (fun p s => u s (p s)) (fun _ => (1 : ℕ)))

/-- Multiplying one scalar per occurrence, regrouped by full tuple. -/
theorem grid_scale_prod [Fintype L] [CommMonoid R]
    (u : Fin n → Bool × Fin a → L) (w : (Fin n → L) → R) :
    (∏ σ : Fin n → Bool, ∏ j : Fin n → Fin a, w (fun s => u s (σ s, j s))) =
      ∏ c, w c ^ tupleCount u c := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Fin a)
  rw [← Fintype.prod_prod_type', ← e.prod_comp]
  exact (show (∏ p : Fin n → Bool × Fin a, w (fun s => u s (p s))) = _ from by
    rw [← prod_fiberwise' univ (fun (p : Fin n → Bool × Fin a) s => u s (p s)) w]
    simp only [prod_const, tupleCount])

end Labels

/-- In all choices of a pair member, either bit at a fixed axis occurs
`2^(n-1)` times. -/
theorem grid_bit_count (s : Fin n) (b : Bool) :
    #{σ : Fin n → Bool | σ s = b} = 2 ^ (n - 1) := by
  simpa only [Fintype.piFinset_univ, card_univ, Fintype.card_bool, Fintype.card_fin] using
    (Fintype.card_filter_piFinset_const_eq_of_mem univ s (mem_univ b))

theorem grid_bit_prod [CommMonoid R] (s : Fin n) (f : Bool → R) :
    (∏ σ : Fin n → Bool, f (σ s)) = (f true * f false) ^ (2 ^ (n - 1)) := by
  rw [← prod_fiberwise' univ (fun σ : Fin n → Bool => σ s) f]
  simp only [prod_const, grid_bit_count, Fintype.prod_bool, mul_pow]

section Matrices
variable [CommRing R]

/-- Tensor matrix, indexed by the same tuples for its rows and columns.
This fixes the sign convention in the determinant formula. -/
def tensorGrid (A : Fin n → Matrix (Fin a) (Fin a) R) :
    Matrix (Fin n → Fin a) (Fin n → Fin a) R :=
  Matrix.of fun i j => ∏ s, A s (i s) (j s)

theorem det_tensorGrid_succ (A : Fin (n+1) → Matrix (Fin a) (Fin a) R) :
    (tensorGrid A).det =
      (A 0).det ^ (a ^ n) * (tensorGrid (fun s : Fin n => A s.succ)).det ^ a := by
  let e := Fin.consEquiv (n := n) (fun _ => Fin a)
  have h : tensorGrid A = Matrix.reindex e e
      (A 0 ⊗ₖ tensorGrid (fun s : Fin n => A s.succ)) := by
    ext i j
    change (∏ s, A s (i s) (j s)) = A 0 (i 0) (j 0) *
      ∏ s : Fin n, A s.succ (i s.succ) (j s.succ)
    exact Fin.prod_univ_succ _
  rw [h, Matrix.det_reindex_self, Matrix.det_kronecker]
  simp

/-- Kronecker determinant formula in any number of axes. -/
theorem det_tensorGrid (A : Fin n → Matrix (Fin a) (Fin a) R) :
    (tensorGrid A).det = ∏ s, (A s).det ^ (a ^ (n - 1)) := by
  induction n with
  | zero => rw [Matrix.det_unique]; simp [tensorGrid]
  | succ n ih =>
    rw [det_tensorGrid_succ, ih, Fin.prod_univ_succ, ← prod_pow]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, ← pow_mul, pow_succ a n]

/-- The product of grid determinants with a common change of basis.
The two contributions to the exponent come respectively from the
Kronecker determinant and the count of bit choices on the other axes. -/
theorem grid_det_prod (A : Fin n → Bool → Matrix (Fin a) (Fin a) R)
    (C : Matrix (Fin n → Fin a) (Fin n → Fin a) R) :
    (∏ σ : Fin n → Bool, (C * tensorGrid (fun s => A s (σ s))).det) =
      C.det ^ (2 ^ n) * ∏ s, ((A s true).det * (A s false).det) ^ ((2*a) ^ (n-1)) := by
  simp only [Matrix.det_mul, det_tensorGrid, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  congr 1
  rw [prod_comm]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_pow, grid_bit_prod s (fun b => (A s b).det), ← pow_mul, ← mul_pow]

/-- Formula for `B_τ` with a separate scalar for each tuple lift. Neither
the factor from the lift nor the one from the basis change depends on `τ`. -/
theorem grid_det_prod_scaled [Fintype L] [DecidableEq L]
    (u : Fin n → Bool → Bool × Fin a → L)
    (h : ∀ s b c, axisCount (u s b) c = axisCount (u s false) c)
    (A : Fin n → Bool → Bool → Matrix (Fin a) (Fin a) R)
    (C : Matrix (Fin n → Fin a) (Fin n → Fin a) R)
    (w : (Fin n → L) → R) (τ : Fin n → Bool) :
    (∏ σ : Fin n → Bool, (Matrix.of fun i j =>
      w (fun s => u s (τ s) (σ s, j s)) *
      (C * tensorGrid (fun s => A s (τ s) (σ s))) i j).det) =
    (∏ c, w c ^ tupleCount (fun s => u s false) c) *
      (C.det ^ (2 ^ n) * ∏ s,
        ((A s (τ s) true).det * (A s (τ s) false).det) ^ ((2*a) ^ (n-1))) := by
  simp only [Matrix.det_mul_row, prod_mul_distrib]
  rw [grid_det_prod (fun s => A s (τ s)) C, grid_scale_prod (fun s => u s (τ s)) w]
  exact congrArg (· * _) (prod_congr rfl fun c _ =>
    congrArg (w c ^ ·) (tupleCount_balanced u h τ (fun _ => false) c))

/-- Evaluate the determinant product directly on a collection of whole
tuple lifts `W`. The same lift is used in every occurrence of a tuple. -/
def gridValue (u : Fin n → Bool → Bool × Fin a → L)
    (W : (Fin n → L) → (Fin n → Fin a) → R) (τ : Fin n → Bool) : R :=
  ∏ σ : Fin n → Bool, (Matrix.of fun i j =>
    W (fun s => u s (τ s) (σ s, j s)) i).det

/-- Determinant with the `i`th column replaced by the lift of `y`. -/
def replacementDet (v : L → Fin a → R) (x : Fin a → L) (i : Fin a) (y : L) : R :=
  ((Matrix.of fun r j => v (x j) r).updateCol i (v y)).det

theorem det_pairLabel (v : L → Fin a → R) (x : Fin a → L) (z star : L)
    (i l : Fin a) (τ b : Bool) :
    (Matrix.of fun r j => v (pairLabel x z star i l τ (b, j)) r).det =
      replacementDet v x (if b then i else l) (if b = τ then z else star) := by
  unfold replacementDet
  congr 1
  ext r j
  by_cases h : j = (if b then i else l) <;>
    simp [pairLabel, h]

/-- The coordinate-ratio construction of §11, for arbitrary numbers of
axes and columns. Both common factors are displayed explicitly, even if
they vanish. The factor at a true bit is `D_i(z) D_l(*)`, and that at
a false bit is `D_i(*) D_l(z)`. -/
theorem gridValue_pair [Fintype L] [DecidableEq L]
    (x : Fin n → Fin a → L) (z star : Fin n → L) (i l : Fin n → Fin a)
    (v : Fin n → L → Fin a → R)
    (C : Matrix (Fin n → Fin a) (Fin n → Fin a) R)
    (w : (Fin n → L) → R) (τ : Fin n → Bool) :
    let u := fun s => pairLabel (x s) (z s) (star s) (i s) (l s)
    let W := fun (c : Fin n → L) (r : Fin n → Fin a) =>
      w c * ∑ k : Fin n → Fin a, C r k * ∏ s, v s (c s) (k s)
    let D := fun s => replacementDet (v s) (x s)
    gridValue u W τ =
      (∏ c, w c ^ tupleCount (fun s => u s false) c) *
      (C.det ^ (2 ^ n) * ∏ s,
        (D s (i s) (if τ s then z s else star s) *
         D s (l s) (if τ s then star s else z s)) ^ ((2*a) ^ (n-1))) := by
  intro u W D
  let A := fun s t b => Matrix.of fun r j => v s (u s t (b, j)) r
  refine (grid_det_prod_scaled u (fun s => axisCount_pairLabel _ _ _ _ _) A C w τ).trans ?_
  congr 2
  refine prod_congr rfl fun s _ => ?_
  dsimp only [A, u, D]
  rw [det_pairLabel, det_pairLabel]
  cases τ s <;> rfl

end Matrices

/-- Normalization of the product formula. After dividing by the
all-denominator entry one obtains the Segre coordinates of the
powered ratios. Nonvanishing is only needed for this division. -/
theorem grid_normalization {K : Type*} [Field K]
    (B : (Fin n → Bool) → K) (p q : Fin n → K) (k : K) (e : ℕ)
    (h : ∀ τ, B τ = k * ∏ s, (if τ s then p s else q s) ^ e)
    (h₀ : B (fun _ => false) ≠ 0) (τ : Fin n → Bool) :
    B τ / B (fun _ => false) = ∏ s, if τ s then (p s / q s) ^ e else 1 := by
  rw [h] at h₀
  simp only [Bool.false_eq_true, ↓reduceIte, mul_ne_zero_iff, prod_ne_zero_iff] at h₀
  rw [h, h, mul_div_mul_left _ _ h₀.1, ← prod_div_distrib]
  refine prod_congr rfl fun s hs => ?_
  cases τ s
  · exact div_self (h₀.2 s hs)
  · exact (div_pow (p s) (q s) e).symm

end MSPN

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

namespace MortSign
open Finset
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Sum of f over exactly the 2^n sign strings of length n. -/
def S : ℕ → (List Bool → R) → R
  | 0, f => f []
  | n+1, f => S n fun l => f (true::l) + f (false::l)

def Z : List R → List Bool → R
  | [], _ => 0
  | _::_, [] => 0
  | x::xs, b::bs => Z xs bs + (if b then x else -x)

def V : List R → R
  | [] => 0
  | x::xs => x^2 + V xs

def L : List R → R
  | [] => 0
  | x::xs => |x| + L xs

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma S_add (n : ℕ) (f g : List Bool → R) :
    (S n fun l => f l + g l) = S n f + S n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [S]
    rw [← ih]
    congr 1
    funext l
    ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma S_mul (n : ℕ) (a : R) (f : List Bool → R) :
    (S n fun l => a * f l) = a * S n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [S, ← mul_add, ih]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma S_const (n : ℕ) (a : R) : (S n fun _ => a) = 2^n * a := by
  induction n generalizing a with
  | zero => simp [S]
  | succ n ih => rw [S, ih]; ring

lemma S_mono (n : ℕ) (f g : List Bool → R)
    (h : ∀ l, f l ≤ g l) : S n f ≤ S n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih => exact ih _ _ (fun l => add_le_add (h _) (h _))

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma moment2 (xs : List R) :
    (S xs.length fun b => (Z xs b)^2) = 2^xs.length * V xs := by
  induction xs with
  | nil => simp [S, V, Z]
  | cons x xs ih =>
    simp only [List.length_cons, S, Z, ite_true, Bool.false_eq_true, ite_false, V]
    have h : ∀ t : R, (t+x)^2 + (t + -x)^2 = 2*t^2 + 2*x^2 := by intro; ring
    simp only [h, S_add, S_mul, S_const, ih]
    ring

lemma moment4 (xs : List R) :
    (S xs.length fun b => (Z xs b)^4) ≤ 3 * 2^xs.length * (V xs)^2 := by
  induction xs with
  | nil => simp [S, V, Z]
  | cons x xs ih =>
    simp only [List.length_cons, S, Z, ite_true, Bool.false_eq_true, ite_false, V]
    have h : ∀ t : R, (t+x)^4 + (t + -x)^4 = 2*t^4 + (12*x^2)*t^2 + 2*x^4 := by
      intro; ring
    simp only [h, S_add, S_mul, S_const, moment2]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) le_rfl) le_rfl) ?_
    rw [← sub_nonneg]
    convert (show 0 ≤ (4:R) * 2 ^ xs.length * x^4 from
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (by rw [show x^4 = (x^2)^2 by ring]; exact sq_nonneg _)) using 1
    ring

lemma support (x s : R) (hs : 0 ≤ s) :
    3*s^2*x^2 ≤ x^4 + 2*s^3*|x| := by
  rw [← sub_nonneg]
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - s)))
    (add_nonneg (abs_nonneg x) (mul_nonneg two_pos.le hs))
  have he : |x| * (|x| - s)^2 * (|x| + 2*s) = (|x|^2)^2 + 2*s^3*|x| - 3*s^2*|x|^2 := by ring
  rw [he, sq_abs] at h
  convert h using 1
  ring

lemma khintchine (xs : List R) (s : R) (hp : 0 < s) (hs : s^2 = 3*V xs) :
    s * 2^xs.length ≤ 3 * (S xs.length fun b => |Z xs b|) := by
  have h := S_mono xs.length _ _ (fun b => support (Z xs b) s hp.le)
  rw [S_mul, moment2, S_add, S_mul] at h
  have h' := le_trans h (add_le_add (moment4 xs) le_rfl)
  apply le_of_mul_le_mul_left _ (mul_pos (two_pos (α := R)) (pow_pos hp 3))
  rw [← sub_nonneg]
  have ha := mul_nonneg (show (0:R) ≤ 3 by norm_num) (sub_nonneg.mpr h')
  convert ha using 1
  ring_nf
  simp only [show s^4 = (3*V xs)^2 by rw [← hs]; ring, hs]
  ring

lemma young (xs : List R) (c s : R) :
    2*c*s*L xs ≤ c^2*V xs + xs.length*s^2 := by
  induction xs with
  | nil => simp [L, V]
  | cons x xs ih =>
    rw [L, V, List.length_cons, Nat.cast_succ, ← sub_nonneg]
    have h := add_nonneg (sq_nonneg (c*|x| - s)) (sub_nonneg.mpr ih)
    have he : (c*|x| - s)^2 = c^2*x^2 + s^2 - 2*c*s*|x| := by
      rw [← sq_abs x]
      ring
    rw [he] at h
    convert h using 1
    ring

lemma cauchy (xs : List R) (s c : R) (hp : 0 < s) (hs : s^2 = 3*V xs)
    (hq : 0 < c) (hc : c^2 = 3*xs.length) : 3*L xs ≤ c*s := by
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (two_pos (α := R)) hq) hp)
  rw [← sub_nonneg]
  have h := mul_nonneg (show (0:R) ≤ 3 by norm_num) (sub_nonneg.mpr (young xs c s))
  convert h using 1
  ring_nf
  simp only [hc, hs]
  ring

lemma sign_bound_pos (xs : List R) (s c : R) (hp : 0 < s) (hs : s^2 = 3*V xs)
    (hq : 0 < c) (hc : c^2 = 3*xs.length) :
    2^xs.length * L xs ≤ c * (S xs.length fun b => |Z xs b|) := by
  apply le_of_mul_le_mul_left _ (show (0:R) < 3 by norm_num)
  calc
    _ = 2^xs.length * (3*L xs) := by ring
    _ ≤ 2^xs.length * (c*s) := mul_le_mul_of_nonneg_left
      (cauchy xs s c hp hs hq hc) (pow_nonneg two_pos.le _)
    _ = c * (s*2^xs.length) := by ring
    _ ≤ c * (3*(S xs.length fun b => |Z xs b|)) :=
      mul_le_mul_of_nonneg_left (khintchine xs s hp hs) hq.le
    _ = _ := by ring

lemma V_nonneg (xs : List R) : 0 ≤ V xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (sq_nonneg x) ih

lemma L_zero (xs : List R) (h : V xs = 0) : L xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [V] at h
    have hx := le_antisymm ((le_add_of_nonneg_right (V_nonneg xs)).trans h.le) (sq_nonneg x)
    have hx0 := sq_eq_zero_iff.mp hx
    rw [hx, zero_add] at h
    rw [L, ih h, hx0, abs_zero, zero_add]

/-- The unnormalized expectation estimate of Section 5. In the reals choose
s = sqrt (3 * V xs) and c = sqrt (3 * xs.length), for a nonempty list xs. -/
theorem sign_bound (xs : List R) (s c : R) (hp : 0 ≤ s) (hs : s^2 = 3*V xs)
    (hq : 0 < c) (hc : c^2 = 3*xs.length) :
    2^xs.length * L xs ≤ c * (S xs.length fun b => |Z xs b|) := by
  rcases hp.eq_or_lt with e|h
  · have h0 : V xs = 0 := by
      rw [← e, zero_pow (by decide)] at hs
      exact (mul_eq_zero.mp hs.symm).resolve_left (by norm_num)
    rw [L_zero xs h0, mul_zero]
    apply mul_nonneg hq.le
    have hn := S_mono xs.length (fun _ => 0) _ (fun b => abs_nonneg (Z xs b))
    rw [S_const, mul_zero] at hn
    exact hn
  · exact sign_bound_pos xs s c h hs hq hc

variable {ι : Type*}

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma S_sum (n : ℕ) (A : Finset ι) (f : ι → List Bool → R) :
    (S n fun b => ∑ i ∈ A, f i b) = ∑ i ∈ A, S n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [S, ← Finset.sum_add_distrib]
    exact ih _

lemma S_upper (n : ℕ) (f : List Bool → R) (k : R)
    (h : ∀ l, l.length = n → f l ≤ k) : S n f ≤ 2^n * k := by
  induction n generalizing f k with
  | zero => simpa [S] using h [] rfl
  | succ n ih =>
    rw [S, pow_succ, mul_assoc, two_mul]
    exact ih _ _ (fun l hl => add_le_add (h _ (by simp [hl])) (h _ (by simp [hl])))

/-- A single sign string works for the whole finite collection of places.
Include the nonnegative place weights (and factor 1/2) in the entries of u. -/
theorem common_sign (A : Finset ι) (n : ℕ) (u : ι → List R)
    (hl : ∀ v ∈ A, (u v).length = n) (s : ι → R) (hs : ∀ v ∈ A, 0 ≤ s v ∧ s v ^ 2 = 3*V (u v))
    (c k : R) (hq : 0 < c) (hc : c^2 = 3*n) (hk : c*k < ∑ v ∈ A, L (u v)) :
    ∃ b : List Bool, b.length = n ∧ k < ∑ v ∈ A, |Z (u v) b| := by
  by_contra h
  have hu := S_upper n (fun b => ∑ v ∈ A, |Z (u v) b|) k
    (fun b hb => le_of_not_gt fun hgt => h ⟨b, hb, hgt⟩)
  rw [S_sum n A (fun v b => |Z (u v) b|)] at hu
  apply (not_le_of_gt (mul_lt_mul_of_pos_left hk (pow_pos two_pos n)))
  calc
    _ = ∑ v ∈ A, 2^n * L (u v) := by rw [Finset.mul_sum]
    _ ≤ ∑ v ∈ A, c * (S n fun b => |Z (u v) b|) := by
      apply Finset.sum_le_sum
      intro v hv
      have t := sign_bound (u v) (s v) c (hs v hv).1 (hs v hv).2 hq (by rw [hl v hv]; exact hc)
      rw [hl v hv] at t
      exact t
    _ = c * ∑ v ∈ A, (S n fun b => |Z (u v) b|) := by rw [Finset.mul_sum]
    _ ≤ c * (2^n*k) := mul_le_mul_of_nonneg_left hu hq.le
    _ = _ := by ring

/-- Twice the sum of positive parts equals the absolute sum for a balanced column. -/
lemma abs_sum_eq_twice (A : Finset ι) (z : ι → R) (hz : ∑ v ∈ A, z v = 0) :
    ∑ v ∈ A, |z v| = 2 * ∑ v ∈ A, max 0 (z v) := by
  have point (x : R) : |x| + x = 2 * max 0 x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h, max_eq_right h, two_mul]
    · rw [abs_of_nonpos h, max_eq_left h, neg_add_cancel, mul_zero]
  have e := Finset.sum_congr (s₁ := A) rfl (fun i _ => point (z i))
  rw [Finset.sum_add_distrib, hz, add_zero, ← Finset.mul_sum] at e
  exact e

/-- Logarithmic projection bound. The entries of u v are weighted log absolute values.
For each sign b, W b v represents a local log height dominating the projection to
coordinates -1 and p_m. Balance is the product formula for that signed product.
An upper bound k for every global height forces the indicated bound on the array. -/
theorem projection_bound (A : Finset ι) (n : ℕ) (u : ι → List R)
    (hl : ∀ v ∈ A, (u v).length = n) (s : ι → R) (hs : ∀ v ∈ A, 0 ≤ s v ∧ s v ^ 2 = 3*V (u v))
    (c k : R) (hq : 0 < c) (hc : c^2 = 3*n)
    (W : List Bool → ι → R)
    (balance : ∀ b : List Bool, b.length = n → ∑ v ∈ A, Z (u v) b = 0)
    (localBound : ∀ b : List Bool, b.length = n → ∀ v ∈ A, max 0 (Z (u v) b) ≤ W b v)
    (globalBound : ∀ b : List Bool, b.length = n → ∑ v ∈ A, W b v ≤ k) :
    ∑ v ∈ A, L (u v) ≤ c * (2*k) := by
  by_contra h
  obtain ⟨b,hb,hh⟩ := common_sign A n u hl s hs c (2*k) hq hc (lt_of_not_ge h)
  have hsum : ∑ v ∈ A, max 0 (Z (u v) b) ≤ k :=
    le_trans (Finset.sum_le_sum (localBound b hb)) (globalBound b hb)
  rw [abs_sum_eq_twice A (fun v => Z (u v) b) (balance b hb)] at hh
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hsum two_pos.le)) hh

end MortSign

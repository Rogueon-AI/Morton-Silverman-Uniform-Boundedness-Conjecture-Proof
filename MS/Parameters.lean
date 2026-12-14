import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

namespace MortParameters

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Archimedean choice with an additional lower bound on the index. -/
lemma large_multiple (arch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R)) {a : R} (ha : 0 < a)
    (x : R) (k : ℕ) : ∃ r : ℕ, k ≤ r ∧ x ≤ (r : R) * a := by
  obtain ⟨n, hn⟩ := arch (x / a)
  refine ⟨max k n, le_max_left _ _, ?_⟩
  calc
    x = x / a * a := (div_mul_cancel₀ x ha.ne').symm
    _ ≤ (↑(max k n) : R) * a :=
      mul_le_mul_of_nonneg_right (hn.trans (Nat.cast_le.mpr (le_max_right _ _))) ha.le

private lemma ratio_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  pos_of_mul_pos_right (by rw [mul_div_cancel₀ _ hy.ne']; exact hx) hy.le

/-- The sign count can be chosen as m = 3 r², so the required
square root c = 3 r lies in the ground field. -/
theorem sign_parameters (arch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R))
    {a : R} (ha : 0 < a) (A B : R) :
    ∃ (m : ℕ) (c ρ : R), 1 ≤ m ∧ 0 < c ∧ c^2 = 3 * m ∧ 0 < ρ ∧
      4 * m * ρ = 1 ∧ c * (2 * (A + B + m * ρ) + 1) ≤ m * a := by
  obtain ⟨r, hr, hlarge⟩ := large_multiple arch ha (2 * (A + B) + 2) 1
  let m : ℕ := 3 * r^2
  let c : R := 3 * r
  let ρ : R := 1 / (4 * m : R)
  have hm : 1 ≤ m := Nat.mul_pos (by decide : 0 < 3) (Nat.pow_pos hr)
  have hr' : (0 : R) < r := Nat.cast_pos.mpr hr
  have hm' : (0 : R) < m := Nat.cast_pos.mpr hm
  have hc : 0 < c := mul_pos (by norm_num : (0 : R) < 3) hr'
  have hden : (0 : R) < 4 * m := mul_pos (by norm_num) hm'
  have hρ : 0 < ρ := ratio_pos one_pos hden
  have he : 4 * m * ρ = 1 := mul_div_cancel₀ _ hden.ne'
  refine ⟨m, c, ρ, hm, hc, ?_, hρ, he, ?_⟩
  · dsimp [c, m]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    ring
  have hh : 2 * (A + B + m * ρ) + 1 ≤ 2 * (A + B) + 2 := by
    calc
      _ ≤ 2 * (A + B + m * ρ) + 1 + 2 * m * ρ :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg two_pos.le hm'.le) hρ.le)
      _ = 2 * (A + B) + 1 + 4 * m * ρ := by ring
      _ = _ := by rw [he]; ring
  calc
    _ ≤ c * (r * a) := mul_le_mul_of_nonneg_left (hh.trans hlarge) hc.le
    _ = _ := by
      dsimp [m, c]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      ring

/-- A quadratic lower bound suffices to absorb the logarithmic errors. -/
lemma quadratic_le_pow {d t : ℕ} (hd : 2 ≤ d) (ht : 5 ≤ t) : t^2 + 1 ≤ d^t := by
  apply le_trans _ (Nat.pow_le_pow_left hd t)
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hsq : 2 * n ≤ n^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right n (by omega)
    calc
      (n + 1)^2 + 1 = n^2 + 2 * n + 2 := by ring
      _ ≤ 2 * (n^2 + 1) := by omega
      _ ≤ 2 * 2^n := Nat.mul_le_mul_left 2 ih
      _ = 2^(n + 1) := by rw [pow_succ, Nat.mul_comm]

/-- The logarithmic part of (2) costs at most half the collision budget. -/
theorem exists_exponent (arch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R))
    {d : ℕ} (hd : 2 ≤ d) (B logD : R) {b : R} (hb : 0 < b) :
    ∃ t : ℕ, 5 ≤ t ∧ 4 * ((t : R) * logD + ((d : R) - 1) * t * B) ≤
      ((↑(d^t) : R) - 1) * b := by
  obtain ⟨t, ht, hlarge⟩ := large_multiple arch hb (4 * (logD + ((d : R) - 1) * B)) 5
  have hsq : (t : R)^2 ≤ (↑(d^t) : R) - 1 := by
    have h : (↑(t^2 + 1 : ℕ) : R) ≤ (↑(d^t) : R) := Nat.cast_le.mpr (quadratic_le_pow hd ht)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
    exact le_sub_iff_add_le.mpr h
  refine ⟨t, ht, ?_⟩
  calc
    _ = (t : R) * (4 * (logD + ((d : R) - 1) * B)) := by ring
    _ ≤ (t : R) * (t * b) := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg _)
    _ = (t : R)^2 * b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq hb.le

/-- Choose the per-pair budget, iteration length and canonical height cutoff.
The two halves of the budget control the logarithmic and height terms. -/
theorem collision_parameters (arch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R))
    {d : ℕ} (hd : 2 ≤ d) (B logD : R) {ρ : R} (hρ : 0 < ρ) :
    ∃ (b η : R) (t : ℕ), 0 < b ∧ 64 * ((d : R) + 1) * b = ρ ∧
      0 < η ∧ η ≤ 1 ∧ η = min 1 (b / (4 * d)) ∧ 1 ≤ t ∧
      2 * ((t : R) * logD + ((d : R) - 1) * t * B) + 2 * ((↑(d^t) : R) - 1) * d * η ≤
        ((↑(d^t) : R) - 1) * b := by
  have hd' : (0 : R) < d := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : R) < 64 * ((d : R) + 1) :=
    mul_pos (by norm_num) (add_pos hd' one_pos)
  let b := ρ / (64 * ((d : R) + 1))
  have hb : 0 < b := ratio_pos hρ hpos
  have hden : (0 : R) < 4 * d := mul_pos (by norm_num) hd'
  let η := min 1 (b / (4 * d))
  have hη : 0 < η := lt_min one_pos (ratio_pos hb hden)
  have hsmall : 4 * d * η ≤ b := by
    calc
      _ ≤ (4 * (d : R)) * (b / (4 * d)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
      _ = b := mul_div_cancel₀ b hden.ne'
  obtain ⟨t, ht, hlog⟩ := exists_exponent arch hd B logD hb
  have ht' : 1 ≤ t := by omega
  have hM : (0 : R) ≤ (↑(d^t) : R) - 1 := by
    rw [sub_nonneg, ← Nat.cast_one, Nat.cast_le]
    exact Nat.one_le_pow _ _ (by omega)
  refine ⟨b, η, t, hb, mul_div_cancel₀ ρ hpos.ne', hη, min_le_left _ _, rfl, ht', ?_⟩
  apply le_of_mul_le_mul_left _ two_pos
  calc
    _ = 4 * ((t : R) * logD + ((d : R) - 1) * t * B) +
        ((↑(d^t) : R) - 1) * (4 * d * η) := by ring
    _ ≤ ((↑(d^t) : R) - 1) * b + ((↑(d^t) : R) - 1) * b :=
      add_le_add hlog (mul_le_mul_of_nonneg_left hsmall hM)
    _ = _ := by ring

/-- Simultaneous uniform choices for §§6–10. The construction needs only
unbounded natural numbers in the ordered field. All parameters depend on
the scalar inputs and precede the choice of map, points or places. -/
theorem exists_parameters (arch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R))
    {d : ℕ} (hd : 2 ≤ d) {a : R} (ha : 0 < a) (A B logD : R) :
    ∃ (m : ℕ) (c ρ b η : R) (t : ℕ) (logM : R),
      1 ≤ m ∧ 0 < c ∧ c^2 = 3 * m ∧ 0 < ρ ∧ 0 ≤ b ∧ 0 < η ∧ η ≤ 1 ∧ 1 ≤ t ∧
      logM = t * logD ∧ 64 * ((d : R) + 1) * b ≤ ρ ∧
      2 * (logM + ((d : R) - 1) * t * B) + 2 * ((↑(d^t) : R) - 1) * d * η ≤
        ((↑(d^t) : R) - 1) * b ∧
      c * (2 * (A + B + m * ρ) + 1) ≤ m * a := by
  obtain ⟨m, c, ρ, hm, hc, hs, hρ, _, hsign⟩ := sign_parameters arch ha A B
  obtain ⟨b, η, t, hb, he, hη, hη1, _, ht, hcoll⟩ := collision_parameters arch hd B logD hρ
  exact ⟨m, c, ρ, b, η, t, t * logD, hm, hc, hs, hρ, hb.le, hη, hη1, ht, rfl, he.le, hcoll, hsign⟩

end MortParameters

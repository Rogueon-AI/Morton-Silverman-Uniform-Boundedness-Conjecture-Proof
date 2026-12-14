import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

namespace MortCollision
open Finset
variable {α ν : Type*} [DecidableEq α]
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Sum over ordered pairs of distinct points. No symmetry or diagonal
condition is needed for the averaging argument. -/
def pairSum (T : Finset α) (c : α → α → R) : R :=
  ∑ p ∈ T, ∑ q ∈ T.erase p, c p q

section Counting

omit [LinearOrder R] [IsStrictOrderedRing R]

lemma pairSum_mul (T : Finset α) (c : α → α → R) (a : R) :
    pairSum T (fun p q => a * c p q) = a * pairSum T c := by
  simp only [pairSum, mul_sum]

lemma pairSum_swap (T : Finset α) (c : α → α → R) :
    pairSum T (fun p q => c q p) = pairSum T c := by
  have split (f : α → α → R) :
      pairSum T f = (∑ p ∈ T, ∑ q ∈ T, f p q) - ∑ p ∈ T, f p p := by
    rw [pairSum, ← sum_sub_distrib]
    exact sum_congr rfl fun p hp => sum_erase_eq_sub hp
  rw [split, split, sum_comm]

lemma pairSum_erase (T : Finset α) (c : α → α → R) {z : α} (hz : z ∈ T) :
    pairSum (T.erase z) c =
    pairSum T c - (∑ q ∈ T.erase z, c z q) - (∑ p ∈ T.erase z, c p z) := by
  unfold pairSum
  rw [← sum_erase_eq_sub (f := fun p => ∑ q ∈ T.erase p, c p q) hz, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [erase_right_comm]
  exact sum_erase_eq_sub (mem_erase.mpr ⟨(ne_of_mem_erase hp).symm, hz⟩)

/-- Deleting one point leaves each ordered pair exactly n - 2 times. -/
theorem sum_pairSum_erase (T : Finset α) (c : α → α → R) :
    (∑ z ∈ T, pairSum (T.erase z) c) = ((T.card : R) - 2) * pairSum T c := by
  rw [sum_congr rfl (fun _ hz => pairSum_erase T c hz),
    sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  change T.card * pairSum T c - pairSum T c - pairSum T (fun p q => c q p) = _
  rw [pairSum_swap]
  ring

end Counting

/-- A bound on the ordered pair mean on every M-subset holds on the
whole set. Repeated deletion performs the averaging without factorials. -/
theorem average_subsets (T : Finset α) (c : α → α → R) {M : ℕ} (b : R)
    (hM : 2 ≤ M) (hn : M ≤ T.card)
    (block : ∀ U ⊆ T, U.card = M → pairSum U c ≤ (M : R) * (M - 1 : R) * b) :
    pairSum T c ≤ (T.card : R) * (T.card - 1 : R) * b := by
  induction T using Finset.eraseInduction with
  | H T ih =>
    rcases hn.eq_or_lt with he | hlt
    · rw [← he]
      exact block T (Subset.refl T) he.symm
    have hpos : (0 : R) < (T.card : R) - 2 := by
      rw [sub_pos, ← Nat.cast_ofNat, Nat.cast_lt]
      exact lt_of_le_of_lt hM hlt
    apply le_of_mul_le_mul_left _ hpos
    rw [← sum_pairSum_erase]
    calc
      _ ≤ ∑ _z ∈ T, ((T.card : R) - 1) * (T.card - 2 : R) * b := by
        apply sum_le_sum
        intro z hz
        have hcard := card_erase_of_mem hz
        have h := ih z hz (by omega)
          (fun U hU => block U (hU.trans (erase_subset z T)))
        rw [hcard, Nat.cast_sub (by omega), Nat.cast_one] at h
        rw [show (T.card : R) - 1 - 1 = T.card - 2 by ring] at h
        exact h
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Weighted logarithm of the evaluation determinant after removing row
scalings. Both inputs already include their place weights. -/
def ell (d t : ℕ) (logDet : Finset α → ν → R) (logNorm : α → ℕ → ν → R)
    (U : Finset α) (v : ν) : R :=
  logDet U v - ((d : R) - 1) * ∑ p ∈ U, ∑ s ∈ range t, logNorm p s v

/-- Finite support data for §6, with M = d^t. At good places ord is the
valuation of the wedge of locally primitive representatives. It is zero by
convention elsewhere. The disjunction in localDet distinguishes the good
place factorization from the general determinant estimate. arch is the
infinite-place weight, extended by zero at finite places. The arithmetic
facts about the determinants and heights are inputs to this calculation. -/
structure Data (T : Finset α) (V : Finset ν) (d t : ℕ) (B H η logM : R) where
  ord : ν → α → α → ℕ
  mass : ν → R
  mass_nonneg : ∀ v ∈ V, 0 ≤ mass v
  logNorm : α → ℕ → ν → R
  logDet : Finset α → ν → R
  arch : ν → R
  logFact : R
  arch_sum : ∑ v ∈ V, arch v = 1
  logFact_le : logFact ≤ (↑(d^t) : R) * logM
  productFormula : ∀ U ⊆ T, U.card = d^t → ∑ v ∈ V, logDet U v = 0
  iterate : ∀ p ∈ T, ∀ s ∈ range t,
    (∑ v ∈ V, logNorm p s v) ≤ B * H + (d : R)^s * d * η * H
  localDet : ∀ U ⊆ T, U.card = d^t → ∀ v ∈ V,
    (arch v = 0 ∧
      pairSum U (fun p q => mass v * (ord v p q : R)) = -2 * ell d t logDet logNorm U v) ∨
    ((∀ p ∈ U, ∀ q ∈ U, p ≠ q → ord v p q = 0) ∧
      ell d t logDet logNorm U v ≤ arch v * logFact)

variable {T : Finset α} {V : Finset ν} {d t : ℕ} {B H η logM b : R}

namespace Data

/-- Charge the prime once per distinct pair whose wedge has positive order. -/
def cost (D : Data T V d t B H η logM) (p q : α) : R :=
  ∑ v ∈ V, if D.ord v p q = 0 then 0 else D.mass v

lemma cost_nonneg (D : Data T V d t B H η logM) (p q : α) : 0 ≤ D.cost p q := by
  apply sum_nonneg
  intro v hv
  split
  · exact le_rfl
  · exact D.mass_nonneg v hv

/-- Each pair is counted separately. Higher orders of vanishing only
increase the contribution on the determinant side. -/
lemma local_cost_le (D : Data T V d t B H η logM)
    {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t) {v : ν} (hv : v ∈ V) :
    pairSum U (fun p q => if D.ord v p q = 0 then 0 else D.mass v) ≤
      2 * (D.arch v * D.logFact - ell d t D.logDet D.logNorm U v) := by
  rcases D.localDet U hU hc v hv with ⟨ha, he⟩ | ⟨hz, he⟩
  · calc
      _ ≤ pairSum U (fun p q => D.mass v * (D.ord v p q : R)) := by
        apply sum_le_sum
        intro p _
        apply sum_le_sum
        intro q _
        by_cases h : D.ord v p q = 0
        · simp [h]
        simp only [ite_eq_right h]
        have h1 : (1 : R) ≤ (D.ord v p q : R) := by
          rw [← Nat.cast_one, Nat.cast_le]
          exact Nat.one_le_iff_ne_zero.mpr h
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (D.mass_nonneg v hv)
      _ = _ := by rw [he, ha]; ring
  · have hz' : pairSum U (fun p q => if D.ord v p q = 0 then 0 else D.mass v) = 0 := by
      apply sum_eq_zero
      intro p hp
      apply sum_eq_zero
      intro q hq
      exact ite_eq_left (hz p hp q (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm)
    rw [hz']
    exact mul_nonneg two_pos.le (sub_nonneg.mpr he)

omit [IsStrictOrderedRing R] in
/-- The sign of the sum of normalized log determinants follows from the
product formula for the unnormalized determinant. -/
lemma sum_ell (D : Data T V d t B H η logM)
    {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t) :
    (∑ v ∈ V, ell d t D.logDet D.logNorm U v) =
      -(((d : R) - 1) * ∑ p ∈ U, ∑ s ∈ range t, ∑ v ∈ V, D.logNorm p s v) := by
  simp only [ell, sum_sub_distrib, ← mul_sum, D.productFormula U hU hc, zero_sub]
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun p _ => sum_comm

/-- Sum the local estimates over the support before using any height bounds. -/
theorem block_cost_le (D : Data T V d t B H η logM)
    {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t) :
    pairSum U D.cost ≤ 2 * (D.logFact +
      ((d : R) - 1) * ∑ p ∈ U, ∑ s ∈ range t, ∑ v ∈ V, D.logNorm p s v) := by
  calc
    _ = ∑ v ∈ V, pairSum U (fun p q => if D.ord v p q = 0 then 0 else D.mass v) := by
      unfold cost pairSum
      rw [sum_comm (s := V)]
      exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ v ∈ V, 2 * (D.arch v * D.logFact - ell d t D.logDet D.logNorm U v) :=
      sum_le_sum fun _ hv => D.local_cost_le hU hc hv
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, ← sum_mul, D.arch_sum, one_mul, D.sum_ell hU hc, sub_neg_eq_add]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma geometric_cost (d B H η : R) (t : ℕ) :
    (d - 1) * (∑ s ∈ range t, (B * H + d^s * d * η * H)) =
      (d - 1) * t * B * H + (d^t - 1) * d * η * H := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ, Nat.cast_succ]
    ring

lemma height_row_le (D : Data T V d t B H η logM)
    (hd : 2 ≤ d) {p : α} (hp : p ∈ T) :
    ((d : R) - 1) * (∑ s ∈ range t, ∑ v ∈ V, D.logNorm p s v) ≤
      ((d : R) - 1) * t * B * H + ((↑(d^t) : R) - 1) * d * η * H := by
  rw [Nat.cast_pow, ← geometric_cost]
  have hd' : (0 : R) ≤ (d : R) - 1 := by
    rw [sub_nonneg, ← Nat.cast_one, Nat.cast_le]
    exact le_trans (by decide : 1 ≤ 2) hd
  exact mul_le_mul_of_nonneg_left (sum_le_sum (D.iterate p hp)) hd'

/-- Insert the orbit estimates into the bound for one block, retaining
the factorial term and the exact geometric sum. -/
theorem block_cost_explicit (D : Data T V d t B H η logM) (hd : 2 ≤ d)
    {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t) :
    pairSum U D.cost ≤ 2 * (D.logFact + (↑(d^t) : R) *
      (((d : R) - 1) * t * B * H + ((↑(d^t) : R) - 1) * d * η * H)) := by
  apply le_trans (D.block_cost_le hU hc)
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply add_le_add le_rfl
  have h := sum_le_sum (s := U) fun p hp => D.height_row_le hd (hU hp)
  rw [← mul_sum, sum_const, nsmul_eq_mul, hc] at h
  exact h

end Data

private lemma block_pos (hd : 2 ≤ d) (ht : 1 ≤ t) :
    0 < (↑(d^t) : R) - 1 := by
  rw [sub_pos, ← Nat.cast_one, Nat.cast_lt]
  exact Nat.one_lt_pow (Nat.ne_of_gt ht) hd

/-- Section 6, inequality (2), without division. This bounds the sum over
all ordered pairs. The factor n(n-1) on the right is the number of such
pairs. The remaining factor M-1 on the left clears the error denominator. -/
theorem collision_estimate (D : Data T V d t B H η logM)
    (hd : 2 ≤ d) (ht : 1 ≤ t) (hn : d^t ≤ T.card) (hH : 1 ≤ H) (hlog : 0 ≤ logM) :
    ((↑(d^t) : R) - 1) * pairSum T D.cost ≤ (T.card : R) * (T.card - 1 : R) *
      ((2 * (logM + ((d : R) - 1) * t * B) + 2 * ((↑(d^t) : R) - 1) * d * η) * H) := by
  have hM := hd.trans (Nat.le_self_pow (Nat.ne_of_gt ht) d)
  rw [← pairSum_mul]
  apply average_subsets _ _ _ hM hn
  intro U hU hc
  rw [pairSum_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (D.block_cost_explicit hd hU hc) (block_pos hd ht).le)
  have hfact : D.logFact ≤ (↑(d^t) : R) * logM * H := by
    apply le_trans D.logFact_le
    exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hlog) hH
  let M : R := ↑(d^t)
  calc
    _ ≤ (M - 1) * (2 * (M * logM * H + M *
        (((d : R) - 1) * t * B * H + (M - 1) * d * η * H))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hfact le_rfl) two_pos.le) (block_pos hd ht).le
    _ = _ := by dsimp [M]; ring

/-- The form used for the next step. The scalar condition hb says the
chosen b covers both the logarithmic and canonical height errors. -/
theorem collision_bound (D : Data T V d t B H η logM)
    (hd : 2 ≤ d) (ht : 1 ≤ t) (hn : d^t ≤ T.card) (hH : 1 ≤ H) (hlog : 0 ≤ logM)
    (hb : 2 * (logM + ((d : R) - 1) * t * B) + 2 * ((↑(d^t) : R) - 1) * d * η ≤
      ((↑(d^t) : R) - 1) * b) :
    pairSum T D.cost ≤ (T.card : R) * (T.card - 1 : R) * (b * H) := by
  have hcount : 0 ≤ (T.card : R) * (T.card - 1 : R) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [sub_nonneg, ← Nat.cast_one, Nat.cast_le]
    exact (Nat.one_lt_pow (Nat.ne_of_gt ht) hd).le.trans hn
  apply le_of_mul_le_mul_left _ (block_pos hd ht)
  apply le_trans (collision_estimate D hd ht hn hH hlog)
  calc
    _ ≤ (T.card : R) * (T.card - 1 : R) * ((((↑(d^t) : R) - 1) * b) * H) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (zero_le_one.trans hH)) hcount
    _ = _ := by ring

end MortCollision

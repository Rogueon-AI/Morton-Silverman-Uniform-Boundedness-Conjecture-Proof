import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

/-!
# Anchor selection and contact pruning

The collision sum is over ordered pairs.  We average over ordered quadruples
without replacement by exchanging adjacent indices of nested finite sums.
This avoids division, so the estimates hold in a linearly ordered ring.
-/

namespace MortAnchors
open Finset

variable {P R : Type*} [DecidableEq P] [CommRing R]

/-- An ordered choice of three different points of `T`. -/
def Valid (T : Finset P) (x y z : P) : Prop :=
  x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- A fourth point, distinct from all three anchors. -/
def Off (x y z p : P) : Prop := p ≠ x ∧ p ≠ y ∧ p ≠ z

/-- The six pair costs in a quadruple. -/
def six (c : P → P → R) (x y z p : P) : R :=
  c x y + c x z + c y z + c x p + c y p + c z p

/-- The remaining points once three anchors have been chosen. -/
def rest (T : Finset P) (x y z : P) : Finset P :=
  ((T.erase x).erase y).erase z

lemma mem_rest {T : Finset P} {x y z p : P} :
    p ∈ rest T x y z ↔ p ∈ T ∧ Off x y z p := by
  simp only [rest, mem_erase, Off, and_assoc, and_left_comm, and_comm]

private lemma sum_pair_comm (T : Finset P) (F : P → P → R) :
    (∑ x ∈ T, ∑ y ∈ T.erase x, F x y) = ∑ y ∈ T, ∑ x ∈ T.erase y, F x y := by
  simp_rw [← filter_ne', sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [ne_comm]

private def quad (T : Finset P) (F : P → P → P → P → R) : R :=
  ∑ x ∈ T, ∑ y ∈ T.erase x, ∑ z ∈ (T.erase x).erase y, ∑ p ∈ rest T x y z, F x y z p

private lemma swap01 (T : Finset P) (F : P → P → P → P → R) :
    quad T F = quad T (fun x y z p => F y x z p) := by
  unfold quad rest
  rw [sum_pair_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [erase_right_comm]

private lemma swap12 (T : Finset P) (F : P → P → P → P → R) :
    quad T F = quad T (fun x y z p => F x z y p) := by
  unfold quad rest
  apply sum_congr rfl
  intro x _
  rw [sum_pair_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  rw [erase_right_comm]

private lemma swap23 (T : Finset P) (F : P → P → P → P → R) :
    quad T F = quad T (fun x y z p => F x y p z) := by
  unfold quad rest
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact sum_pair_comm _ _

private lemma quad_pair (T : Finset P) (c : P → P → R) :
    quad T (fun x y _ _ => c x y) =
      ((T.card - 2 : ℕ) : R) * ((T.card - 3 : ℕ) : R) *
        (∑ x ∈ T, ∑ y ∈ T.erase x, c x y) := by
  unfold quad rest
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  have he : ((T.erase x).erase y).card = T.card - 2 := by
    rw [card_erase_of_mem hy, card_erase_of_mem hx]
    omega
  rw [mul_assoc, ← nsmul_eq_mul, ← he, ← sum_const]
  apply sum_congr rfl
  intro z hz
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hz, he,
    show T.card - 2 - 1 = T.card - 3 by omega]

/-- All six marginals of an ordered distinct quadruple are uniform. -/
private lemma quad_six (T : Finset P) (c : P → P → R) :
    quad T (six c) =
      6 * (((T.card - 2 : ℕ) : R) * ((T.card - 3 : ℕ) : R) *
        (∑ x ∈ T, ∑ y ∈ T.erase x, c x y)) := by
  let A := quad T (fun x y _ _ => c x y)
  have h02 : quad T (fun x _ z _ => c x z) = A :=
    swap12 T (fun x _ z _ => c x z)
  have h12 : quad T (fun _ y z _ => c y z) = A :=
    (swap01 T (fun _ y z _ => c y z)).trans h02
  have h03 : quad T (fun x _ _ p => c x p) = A :=
    (swap23 T (fun x _ _ p => c x p)).trans h02
  have h13 : quad T (fun _ y _ p => c y p) = A :=
    (swap23 T (fun _ y _ p => c y p)).trans h12
  have h23 : quad T (fun _ _ z p => c z p) = A :=
    (swap12 T (fun _ _ z p => c z p)).trans h13
  rw [← quad_pair]
  have h : quad T (six c) = A + quad T (fun x _ z _ => c x z) +
      quad T (fun _ y z _ => c y z) + quad T (fun x _ _ p => c x p) +
      quad T (fun _ y _ p => c y p) + quad T (fun _ _ z p => c z p) := by
    simp only [A, quad, six, sum_add_distrib]
  rw [h, h02, h12, h03, h13, h23]
  change A + A + A + A + A + A = 6 * A
  ring

private lemma triple_const (T : Finset P) (B : R) :
    (∑ x ∈ T, ∑ y ∈ T.erase x, ∑ _z ∈ (T.erase x).erase y, B) =
      (T.card : R) * (((T.card - 1 : ℕ) : R) * (((T.card - 2 : ℕ) : R) * B)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [← nsmul_eq_mul, ← card_erase_of_mem hx, ← sum_const]
  apply sum_congr rfl
  intro y hy
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hy, card_erase_of_mem hx,
    show T.card - 1 - 1 = T.card - 2 by omega]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Ordered triple averaging, with no repeats among any of the four points.
The conclusion is equation (3) for the six-pair majorant itself. -/
theorem average (T : Finset P) (c : P → P → R) (b : R) (hn : 3 ≤ T.card)
    (havg : (∑ p ∈ T, ∑ q ∈ T.erase p, c p q) ≤
      (T.card : R) * ((T.card : R) - 1) * b) :
    ∃ x y z, Valid T x y z ∧
      (∑ p ∈ rest T x y z, six c x y z p) ≤ 6 * ((T.card - 3 : ℕ) : R) * b := by
  let B := 6 * ((T.card - 3 : ℕ) : R) * b
  have htotal : quad T (six c) ≤
      ∑ x ∈ T, ∑ y ∈ T.erase x, ∑ _z ∈ (T.erase x).erase y, B := by
    rw [quad_six, triple_const, Nat.cast_sub (by omega : 1 ≤ T.card), Nat.cast_one]
    have he := mul_le_mul_of_nonneg_left havg
      (mul_nonneg (Nat.cast_nonneg (α := R) (T.card - 2))
        (Nat.cast_nonneg (α := R) (T.card - 3)))
    refine (mul_le_mul_of_nonneg_left he (by norm_num : (0 : R) ≤ 6)).trans ?_
    apply le_of_eq
    unfold B
    ring
  by_contra h
  apply (not_lt_of_ge htotal)
  unfold quad
  apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
  intro x hx
  apply sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
  intro y hy
  apply sum_lt_sum_of_nonempty (card_pos.mp (by
    rw [card_erase_of_mem hy, card_erase_of_mem hx]; omega))
  intro z hz
  obtain ⟨hyx, hyT⟩ := mem_erase.mp hy
  obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
  obtain ⟨hzx, hzT⟩ := mem_erase.mp hz'
  apply lt_of_not_ge
  exact fun he => h ⟨x, y, z, ⟨hx, hyT, hzT, hyx.symm, hzx.symm, hzy.symm⟩, he⟩

omit [DecidableEq P] in
/-- Apply a height interpolation bound on exactly `2*d+1` distinct inputs.
`L` is the additive interpolation cost and `a` the scaled height cutoff. -/
theorem low_count (S : Finset P) (f : P → P) (d : ℕ) (h : P → R) (H a L : R)
    (hH : 0 < H) (hL : 4 * (1 + L) ≤ H)
    (ha : 4 * ((2 * d + 1 : ℕ) : R) * ((d : R) + 1) * a ≤ H)
    (hint : ∀ A : Finset P, A ⊆ S → A.card = 2 * d + 1 →
      H - 1 ≤ L + ∑ p ∈ A, ((d : R) * h p + h (f p)))
    (A : Finset P) (hA : A ⊆ S)
    (hlo : ∀ p ∈ A, ¬a < h p ∧ ¬a < h (f p)) : A.card ≤ 2 * d := by
  by_contra hlarge
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (by omega : 2 * d + 1 ≤ A.card)
  have hsum : (∑ p ∈ B, ((d : R) * h p + h (f p))) ≤
      ((2 * d + 1 : ℕ) : R) * (((d : R) + 1) * a) := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hx, hy⟩ := hlo p (hB hp)
    rw [add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_of_not_gt hx) (Nat.cast_nonneg _))
      (le_of_not_gt hy)
  have hbound := (hint B (hB.trans hA) hcard).trans (add_le_add_right hsum L)
  have himpossible : 4 * H ≤ H + H := by
    calc
      4 * H = 4 * (1 + (H - 1)) := by ring
      _ ≤ 4 * (1 + (L + ((2 * d + 1 : ℕ) : R) * (((d : R) + 1) * a))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hbound 1) (by norm_num)
      _ = 4 * (1 + L) + 4 * ((2 * d + 1 : ℕ) : R) * ((d : R) + 1) * a := by ring
      _ ≤ H + H := add_le_add hL ha
  exact (not_lt_of_ge himpossible) ((lt_add_of_pos_right (H + H)
    (add_pos hH hH)).trans_eq (by ring))

/-- Cover the original inputs by low-low edges, high points, and inverse
images of high points. Repeated outputs are allowed. -/
theorem high_count (S T : Finset P) (f : P → P) (d : ℕ) (high : P → Prop)
    [DecidablePred high] (hT : T = S ∪ S.image f) (hq : 4 * d ≤ S.card)
    (hf : ∀ y ∈ T, (S.filter fun x => f x = y).card ≤ d)
    (hlo : ∀ A : Finset P, A ⊆ S →
      (∀ p ∈ A, ¬high p ∧ ¬high (f p)) → A.card ≤ 2 * d) :
    T.card ≤ 4 * (d + 1) * (T.filter high).card := by
  let H := T.filter high
  let L := S.filter fun x => ¬high x ∧ ¬high (f x)
  let F := S.filter fun x => high (f x)
  have hs : S ⊆ T := by rw [hT]; exact subset_union_left
  have hi : ∀ p ∈ S, f p ∈ T := fun p hp => by
    rw [hT]
    exact mem_union_right _ (mem_image_of_mem f hp)
  have hL : L.card ≤ 2 * d := hlo L (filter_subset _ _)
    (fun _ hx => (mem_filter.mp hx).2)
  have hF : F.card ≤ d * H.card := by
    have hmap : ∀ p ∈ F, f p ∈ H := by
      intro p hp
      obtain ⟨hpS, he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hi p hpS, he⟩
    apply card_le_mul_card_image_of_maps_to hmap
    intro y hy
    refine le_trans (card_le_card ?_) (hf y (mem_filter.mp hy).1)
    intro p hp
    obtain ⟨hpF, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hpF).1, he⟩
  have hcover : S ⊆ L ∪ (H ∪ F) := by
    intro p hp
    by_cases h : high p
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs hp, h⟩))
    by_cases h' : high (f p)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, h'⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hp, h, h'⟩)
  have hS := (card_le_card hcover).trans (card_union_le L (H ∪ F))
  have hHF := card_union_le H F
  have hbound : T.card ≤ S.card + (S.image f).card := by
    rw [hT]
    exact card_union_le _ _
  have himage : (S.image f).card ≤ S.card := card_image_le
  change T.card ≤ 4 * (d + 1) * H.card
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  omega

omit [DecidableEq P] in
/-- The number of points where a nonnegative majorant can exceed the
contact threshold. Here `ρ` stands for the full threshold, including height. -/
private lemma prune (U : Finset P) (d n : ℕ) (w : P → R) (b ρ : R)
    (hb : 0 ≤ b) (hr : 0 < ρ) (hbudget : 64 * ((d : R) + 1) * b ≤ ρ)
    (hsum : (∑ p ∈ U, w p) ≤ 6 * ((n - 3 : ℕ) : R) * b)
    (hbad : ∀ p ∈ U, ρ ≤ w p) :
    8 * (d + 1) * U.card ≤ n := by
  have hcount : (U.card : R) * ρ ≤ (∑ p ∈ U, w p) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hbad
  have hsmall : (U.card : R) * ρ ≤ 8 * (n : R) * b := by
    refine (hcount.trans hsum).trans (mul_le_mul_of_nonneg_right ?_ hb)
    have hsix : (6 : R) ≤ 8 := by
      exact_mod_cast (by decide : (6 : ℕ) ≤ 8)
    apply mul_le_mul hsix (Nat.cast_le.mpr (Nat.sub_le n 3))
      (Nat.cast_nonneg _) (by norm_num)
  apply (Nat.cast_le (α := R)).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  apply le_of_mul_le_mul_right _ hr
  calc
    8 * ((d : R) + 1) * U.card * ρ =
        8 * ((d : R) + 1) * ((U.card : R) * ρ) := by ring
    _ ≤ 8 * ((d : R) + 1) * (8 * (n : R) * b) :=
      mul_le_mul_of_nonneg_left hsmall (mul_nonneg (by norm_num)
        (add_nonneg (Nat.cast_nonneg _) zero_le_one))
    _ = (n : R) * (64 * ((d : R) + 1) * b) := by ring
    _ ≤ (n : R) * ρ := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)

/-- Select one triple of anchors and retain at least `n / (8(d+1))`
high points off the anchors with small contact, as in (4). The input `b`
is a bound for the mean collision cost and `ρ` is a contact threshold,
both already multiplied by the height scale. -/
theorem select (S T : Finset P) (f : P → P) (d : ℕ) (c : P → P → R)
    (high : P → P → P → P → Prop) (g : P → P → P → P → R) (b ρ : R)
    (hT : T = S ∪ S.image f) (hq : 4 * d ≤ S.card) (hn : 8 ≤ T.card)
    (hb : 0 ≤ b) (hr : 0 < ρ) (hbudget : 64 * ((d : R) + 1) * b ≤ ρ)
    (hc : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → 0 ≤ c p q)
    (havg : (∑ p ∈ T, ∑ q ∈ T.erase p, c p q) ≤
      (T.card : R) * ((T.card : R) - 1) * b)
    (hf : ∀ y ∈ T, (S.filter fun x => f x = y).card ≤ d)
    (hlo : ∀ x y z, Valid T x y z → ∀ A : Finset P, A ⊆ S →
      (∀ p ∈ A, ¬high x y z p ∧ ¬high x y z (f p)) → A.card ≤ 2 * d)
    (hoff : ∀ x y z, Valid T x y z → ∀ p ∈ T, high x y z p → Off x y z p)
    (hg : ∀ x y z, Valid T x y z → ∀ p ∈ T, Off x y z p →
      g x y z p ≤ six c x y z p) :
    ∃ x y z, Valid T x y z ∧ ∃ U : Finset P, U ⊆ T ∧
      T.card ≤ 8 * (d + 1) * U.card ∧
      ∀ p ∈ U, Off x y z p ∧ high x y z p ∧ g x y z p ≤ ρ := by
  classical
  obtain ⟨x, y, z, hv, hsum⟩ := average T c b (by omega) havg
  let H := T.filter (high x y z)
  let U := H.filter fun p => g x y z p ≤ ρ
  let B := H.filter fun p => ¬g x y z p ≤ ρ
  have high_many : T.card ≤ 4 * (d + 1) * H.card :=
    high_count S T f d (high x y z) hT hq hf (hlo x y z hv)
  have hrest : H ⊆ rest T x y z := by
    intro p hp
    obtain ⟨hpT, hhigh⟩ := mem_filter.mp hp
    exact mem_rest.mpr ⟨hpT, hoff x y z hv p hpT hhigh⟩
  have hB : B ⊆ rest T x y z := fun _ hp => hrest (mem_filter.mp hp).1
  have hnn : ∀ p ∈ rest T x y z, 0 ≤ six c x y z p := by
    intro p hp
    obtain ⟨hpT, hpx, hpy, hpz⟩ := mem_rest.mp hp
    obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := hv
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (hc x hx y hy hxy) (hc x hx z hz hxz))
      (hc y hy z hz hyz)) (hc x hx p hpT hpx.symm))
      (hc y hy p hpT hpy.symm)) (hc z hz p hpT hpz.symm)
  have hbad : 8 * (d + 1) * B.card ≤ T.card := by
    apply prune B d T.card (six c x y z) b ρ hb hr hbudget
    · exact (sum_le_sum_of_subset_of_nonneg hB (fun p hp _ => hnn p hp)).trans hsum
    · intro p hp
      obtain ⟨hpT, ho⟩ := mem_rest.mp (hB hp)
      exact (le_of_not_ge (mem_filter.mp hp).2).trans (hg x y z hv p hpT ho)
  have hsplit : U.card + B.card = H.card :=
    card_filter_add_card_filter_not (s := H) (fun p => g x y z p ≤ ρ)
  refine ⟨x, y, z, hv, U, ?_, ?_, ?_⟩
  · exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  · rw [← hsplit, Nat.mul_assoc, Nat.mul_add] at high_many
    rw [Nat.mul_assoc] at hbad ⊢
    omega
  · intro p hp
    obtain ⟨hpH, hsmall⟩ := mem_filter.mp hp
    exact ⟨(mem_rest.mp (hrest hpH)).2, (mem_filter.mp hpH).2, hsmall⟩

end MortAnchors

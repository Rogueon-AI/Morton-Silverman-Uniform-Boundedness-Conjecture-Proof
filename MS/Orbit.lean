import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Field.Basic

/-!
# Preperiodic and wandering points

A bound on finite sets of points of small canonical height yields a finite
set containing exactly the preperiodic points. A wandering point and its
first L images give the strict lower bound for its height.
-/

namespace MortOrbit
open Finset

variable {A I : Type*} {P : I → Type*}

/-- The initial segment before the first repetition may be nonempty. -/
def Preperiodic (f : A → A) (p : A) : Prop :=
  ∃ m n : ℕ, m < n ∧ f^[m] p = f^[n] p

lemma orbit_injective {f : A → A} {p : A} (hw : ¬Preperiodic f p) :
    Function.Injective (fun n : ℕ => f^[n] p) := by
  intro m n h
  rcases Nat.lt_trichotomy m n with hmn | hmn | hmn
  · exact (hw ⟨m, n, hmn, h⟩).elim
  · exact hmn
  · exact (hw ⟨n, m, hmn, h.symm⟩).elim

/-- A uniform finite-subset bound gives an exact finite enumeration, even
when no finiteness assumption is made on the ambient type. -/
theorem enumerate (Q : A → Prop) (L : ℕ)
    (hb : ∀ S : Finset A, (∀ p ∈ S, Q p) → S.card ≤ L) :
    ∃ S : Finset A, S.card ≤ L ∧ ∀ p, p ∈ S ↔ Q p := by
  classical
  by_contra h
  have build (n : ℕ) : ∃ S : Finset A, S.card = n ∧ ∀ p ∈ S, Q p := by
    induction n with
    | zero => exact ⟨∅, card_empty, by simp⟩
    | succ n ih =>
      obtain ⟨S, hS, hQ⟩ := ih
      have hmiss : ∃ p, Q p ∧ p ∉ S := by
        by_contra hno
        apply h
        refine ⟨S, hb S hQ, fun p => ⟨hQ p, ?_⟩⟩
        exact fun hp => Classical.byContradiction fun he => hno ⟨p, hp, he⟩
      obtain ⟨p, hp, hpS⟩ := hmiss
      refine ⟨insert p S, by rw [card_insert_of_notMem hpS, hS], ?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hp
      · exact hQ q hq
  obtain ⟨S, hS, hQ⟩ := build (L+1)
  have htoo := hb S hQ
  omega

section OrderedRing
variable {R : Type*} [CommRing R]
variable {f : A → A} {h : A → R} {d L : ℕ} {p : A} {B : R}

lemma iterate_height (hscale : ∀ x, h (f x) = (d : R) * h x) (p : A) (n : ℕ) :
    h (f^[n] p) = (d : R)^n * h p := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ n ih => rw [Function.iterate_succ_apply', hscale, ih, pow_succ', mul_assoc]

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem height_zero (hd : 2 ≤ d) (hnn : 0 ≤ h p)
    (hscale : ∀ x, h (f x) = (d : R) * h x) (hp : Preperiodic f p) : h p = 0 := by
  obtain ⟨m, n, hmn, he⟩ := hp
  have heq := congrArg h he
  rw [iterate_height hscale, iterate_height hscale] at heq
  have hd' : 1 < (d : R) := Nat.one_lt_cast.mpr hd
  by_contra hne
  exact (ne_of_lt (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hd' hmn)
    (lt_of_le_of_ne hnn (Ne.symm hne)))) heq

/-- A wandering orbit contributes L+1 distinct points through time L. -/
theorem wandering (hd : 2 ≤ d) (hnn : 0 ≤ h p)
    (hscale : ∀ x, h (f x) = (d : R) * h x)
    (hb : ∀ S : Finset A, (∀ x ∈ S, h x ≤ B) → S.card ≤ L)
    (hw : ¬Preperiodic f p) : B < (d : R)^L * h p := by
  classical
  by_contra hsmall
  let S := (range (L+1)).image (fun n => f^[n] p)
  have hS : S.card = L + 1 := by
    unfold S
    rw [card_image_of_injective _ (orbit_injective hw), card_range]
  have hd' : 1 < (d : R) := Nat.one_lt_cast.mpr hd
  have hcard : S.card ≤ L := by
    apply hb
    intro q hq
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
    rw [iterate_height hscale]
    have hnL := Nat.le_of_lt_succ (mem_range.mp hn)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd'.le hnL) hnn).trans
      (le_of_not_gt hsmall)
  omega

/-- Uniformity across a family whose point type may vary with the index. -/
theorem family (f : (i : I) → P i → P i) (h : (i : I) → P i → R)
    (H : I → R) (d L : ℕ) (η : R) (hd : 2 ≤ d) (hη : 0 < η)
    (hH : ∀ i, 1 ≤ H i) (hnn : ∀ i p, 0 ≤ h i p)
    (hscale : ∀ i p, h i (f i p) = (d : R) * h i p)
    (hb : ∀ i, ∀ S : Finset (P i), (∀ p ∈ S, h i p ≤ η * H i) → S.card ≤ L) :
    ∀ i, (∀ p, Preperiodic (f i) p ↔ h i p = 0) ∧
      (∃ S : Finset (P i), S.card ≤ L ∧ ∀ p, p ∈ S ↔ Preperiodic (f i) p) ∧
      (∀ p, ¬Preperiodic (f i) p → η * H i < (d : R)^L * h i p) := by
  intro i
  have hpos := mul_pos hη (lt_of_lt_of_le zero_lt_one (hH i))
  have hz (p : P i) := height_zero hd (hnn i p) (hscale i)
  have hw (p : P i) := wandering hd (hnn i p) (hscale i) (hb i)
  refine ⟨fun p => ⟨hz p, ?_⟩, enumerate (Preperiodic (f i)) L ?_, hw⟩
  · intro he
    by_contra hnot
    have ht := hw p hnot
    rw [he, mul_zero] at ht
    exact (not_lt_of_ge hpos.le) ht
  · intro S hS
    apply hb i
    intro p hp
    rw [hz p (hS p hp)]
    exact hpos.le

end OrderedRing

section OrderedField
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The field-valued form has the explicit uniform coefficient η / d^L. -/
theorem normalize {d L : ℕ} {η H h : R} (hd : 2 ≤ d)
    (hw : η * H < (d : R)^L * h) : (η / (d : R)^L) * H < h := by
  have hd' : 0 < (d : R) := Nat.cast_pos.mpr (by omega)
  have hpow : 0 < (d : R)^L := pow_pos hd' L
  apply lt_of_mul_lt_mul_left _ hpow.le
  rw [← mul_assoc, mul_div_cancel₀ _ hpow.ne']
  exact hw

end OrderedField

end MortOrbit

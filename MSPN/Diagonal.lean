import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Ordinary diagonal subsequences and fields of sequences

The scalar construction in §3. The fields at different indices may have different
types. All tests are made along the original, strictly increasing index labels.
-/

open Filter

namespace MSPN

private theorem diagonalNat (P : ℕ → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, (∀ᶠ i in atTop, P j (φ i)) ∨
      (∀ᶠ i in atTop, ¬ P j (φ i)) := by
  let U := {s : Set ℕ // ∃ᶠ i in atTop, i ∈ s}
  have step (j : ℕ) (s : U) : ∃ t : U, t.val ⊆ s.val ∧
      ((∀ i ∈ t.val, P j i) ∨ (∀ i ∈ t.val, ¬ P j i)) := by
    have hs : ∃ᶠ i in atTop, (i ∈ s.val ∧ P j i) ∨ (i ∈ s.val ∧ ¬ P j i) := by
      apply s.property.mono
      intro i hi
      exact (em (P j i)).imp (And.intro hi) (And.intro hi)
    rcases frequently_or_distrib.mp hs with h | h
    · exact ⟨⟨{i | i ∈ s.val ∧ P j i}, h⟩, fun _ hi => hi.1, .inl fun _ hi => hi.2⟩
    · exact ⟨⟨{i | i ∈ s.val ∧ ¬ P j i}, h⟩, fun _ hi => hi.1, .inr fun _ hi => hi.2⟩
  choose nextSet hsub hdec using step
  let S : ℕ → U := Nat.rec ⟨Set.univ, (Eventually.of_forall fun _ => Set.mem_univ _).frequently⟩
    nextSet
  have hS : Antitone (fun j => (S j).val) :=
    antitone_nat_of_succ_le fun j => hsub j (S j)
  obtain ⟨φ, hφ, hmem⟩ := extraction_forall_of_frequently fun j => (S j).property
  refine ⟨φ, hφ, fun j => ?_⟩
  have ht : ∀ᶠ i in atTop, φ i ∈ (S (j + 1)).val :=
    (eventually_ge_atTop (j + 1)).mono fun i hi => hS hi (hmem i)
  exact (hdec j (S j)).imp (fun h => ht.mono fun i hi => h (φ i) hi)
    (fun h => ht.mono fun i hi => h (φ i) hi)

/-- One strictly increasing subsequence eventually decides every test in a
countable family. The start of the tail may depend on the individual test. -/
theorem diagonalSubsequence {ι : Type*} [Countable ι] (P : ι → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, (∀ᶠ i in atTop, P j (φ i)) ∨
      (∀ᶠ i in atTop, ¬ P j (φ i)) := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨id, strictMono_id, fun j => isEmptyElim j⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨φ, hφ, hd⟩ := diagonalNat (P ∘ e)
  refine ⟨φ, hφ, fun j => ?_⟩
  obtain ⟨n, rfl⟩ := he j
  exact hd n

noncomputable section

variable (F : ℕ → Type*) [∀ i, Field (F i)]

/-- The ideal of sequences with finite support. -/
def tailIdeal : Ideal (∀ i, F i) where
  carrier := {x | ∀ᶠ i in atTop, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' {x y} hx hy := by
    change ∀ᶠ i in atTop, x i + y i = 0
    exact (Eventually.and hx hy).mono fun i hi => by rw [hi.1, hi.2, zero_add]
  smul_mem' c x hx := by
    change ∀ᶠ i in atTop, c i * x i = 0
    exact Eventually.mono hx fun i hi => by rw [hi, mul_zero]

/-- Dependent sequences modulo eventual equality, usually with zero divisors. -/
abbrev TailRing := (∀ i, F i) ⧸ tailIdeal F

/-- Send a sequence to its class modulo eventual equality. -/
abbrev tailClass : (∀ i, F i) →+* TailRing F := Ideal.Quotient.mk (tailIdeal F)

theorem tailClass_eq (x y : ∀ i, F i) :
    tailClass F x = tailClass F y ↔ ∀ᶠ i in atTop, x i = y i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in atTop, x i - y i = 0) ↔ _
  simp only [sub_eq_zero]

theorem tailClass_zero (x : ∀ i, F i) :
    tailClass F x = 0 ↔ ∀ᶠ i in atTop, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem tailClass_unit_iff (x : ∀ i, F i) :
    IsUnit (tailClass F x) ↔ ∀ᶠ i in atTop, x i ≠ 0 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hm : tailClass F (x * z) = tailClass F 1 := by
      rw [map_mul, map_one]
      exact hy
    exact ((tailClass_eq F _ _).mp hm).mono fun i hi => by
      change x i * z i = 1 at hi
      exact left_ne_zero_of_mul_eq_one hi
  · intro h
    apply IsUnit.of_mul_eq_one (tailClass F fun i => (x i)⁻¹)
    rw [← map_mul, ← map_one (tailClass F), tailClass_eq]
    exact h.mono fun i hi => mul_inv_cancel₀ hi

local instance tailNontrivial : Nontrivial (TailRing F) := by
  refine ⟨0, 1, fun h => ?_⟩
  rw [← map_zero (tailClass F), ← map_one (tailClass F), tailClass_eq] at h
  obtain ⟨i, hi⟩ := h.exists
  exact zero_ne_one (α := F i) hi

/-- Restriction to a further ordinary subsequence is well-defined on classes. -/
def tailRestrict (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    TailRing F →+* TailRing (fun i => F (φ i)) :=
  Ideal.Quotient.lift (tailIdeal F)
    ((tailClass (fun i => F (φ i))).comp (RingHom.pi fun i => Pi.evalRingHom F (φ i)))
    (fun _ hx => (tailClass_zero _ _).mpr (hφ.tendsto_atTop.eventually hx))

theorem tailRestrict_apply (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : ∀ i, F i) :
    tailRestrict F φ hφ (tailClass F x) = tailClass (fun i => F (φ i)) (fun i => x (φ i)) := rfl

/-- Further restriction preserves every previously embedded field. -/
theorem tailRestrict_field_injective {K : Type*} [Field K] (e : K →+* TailRing F)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    Function.Injective ((tailRestrict F φ hφ).comp e) :=
  RingHom.injective _

/-- For any finite list of pairs of represented field elements, all equalities
and inequalities hold at once on a common tail. -/
theorem specializeFinite {K ι : Type*} [Field K] [Finite ι] (e : K →+* TailRing F)
    (a b : ι → K) (x y : ι → ∀ i, F i)
    (hx : ∀ j, tailClass F (x j) = e (a j)) (hy : ∀ j, tailClass F (y j) = e (b j)) :
    ∀ᶠ i in atTop, ∀ j, x j i = y j i ↔ a j = b j := by
  apply eventually_all.mpr
  intro j
  by_cases h : a j = b j
  · have ht := (tailClass_eq F (x j) (y j)).mp (by rw [hx, hy, h])
    exact ht.mono fun _ hi => iff_of_true hi h
  · have hu : IsUnit (tailClass F (x j - y j)) := by
      rw [map_sub, hx, hy, ← map_sub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map e
    have ht := (tailClass_unit_iff F _).mp hu
    exact ht.mono fun _ hi => iff_of_false (sub_ne_zero.mp hi) h

variable [∀ i, CharZero (F i)]

local instance tailCharZero : CharZero (TailRing F) := by
  let f : ℚ →+* TailRing F := (tailClass F).comp (RingHom.pi fun i => Rat.castHom (F i))
  exact (RingHom.charZero_iff f.injective).mp inferInstance

/-- If every nonzero element of a subring is an ambient unit, its fraction
field embeds in the same ring, extending the original inclusion. -/
theorem fractionFieldOfTailSubring (R : Subring (TailRing F))
    (hu : ∀ x : R, x ≠ 0 → IsUnit (x : TailRing F)) :
    IsDomain R ∧ CharZero (FractionRing R) ∧
      ∃ e : FractionRing R →+* TailRing F, Function.Injective e ∧
        ∀ x : R, e (algebraMap R (FractionRing R) x) = (x : TailRing F) := by
  have : NoZeroDivisors R := by
    constructor
    intro a b hab
    refine or_iff_not_imp_left.mpr fun ha => ?_
    apply Subtype.ext
    apply (hu a ha).mul_left_cancel
    change ((a * b : R) : TailRing F) = _ * 0
    rw [hab, mul_zero]
    rfl
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have h : ∀ y : nonZeroDivisors R, IsUnit (R.subtype y.val) :=
    fun y => hu y.val (nonZeroDivisors.ne_zero y.property)
  let e : FractionRing R →+* TailRing F := IsLocalization.lift h
  exact ⟨inferInstance, e.charZero, e, e.injective, fun x => IsLocalization.lift_eq h x⟩

variable {ι : Type*}

/-- Evaluate all polynomials in a family of scalars, and take classes on the tail. -/
def tailEval (u : ∀ i, ι → F i) : MvPolynomial ι ℚ →+* TailRing F :=
  (tailClass F).comp (RingHom.pi fun i => MvPolynomial.eval₂Hom (Rat.castHom (F i)) (u i))

theorem tailEval_X (u : ∀ i, ι → F i) (j : ι) :
    tailEval F u (MvPolynomial.X j) = tailClass F (fun i => u i j) := by
  unfold tailEval
  simp only [RingHom.comp_apply]
  congr 1
  funext i
  exact MvPolynomial.eval₂Hom_X' _ _ _

/-- The subring generated by a countable family over ℚ becomes a domain on
one common subsequence. Its fraction field has characteristic zero and embeds
into the ambient ring of dependent sequences modulo eventual equality. -/
theorem existsSequenceField [Countable ι] (u : ∀ i, ι → F i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      let R := (tailEval (fun i => F (φ i)) (fun i => u (φ i))).range
      (∀ x : R, x ≠ 0 → IsUnit (x : TailRing (fun i => F (φ i)))) ∧
      IsDomain R ∧ CharZero (FractionRing R) ∧
      ∃ e : FractionRing R →+* TailRing (fun i => F (φ i)), Function.Injective e ∧
        ∀ x : R, e (algebraMap R (FractionRing R) x) = (x : TailRing (fun i => F (φ i))) := by
  have : Countable (MvPolynomial ι ℚ) :=
    (AddMonoidAlgebra.coeff_injective (R := ℚ) (M := ι →₀ ℕ)).countable
  let v (p : MvPolynomial ι ℚ) (i : ℕ) := MvPolynomial.eval₂Hom (Rat.castHom (F i)) (u i) p
  obtain ⟨φ, hφ, hd⟩ := diagonalSubsequence fun p i => v p i = 0
  let R := (tailEval (fun i => F (φ i)) (fun i => u (φ i))).range
  have hu : ∀ x : R, x ≠ 0 → IsUnit (x : TailRing (fun i => F (φ i))) := by
    rintro ⟨x, p, rfl⟩ hx
    rcases hd p with hp | hp
    · exact (hx (Subtype.ext ((tailClass_zero (fun i => F (φ i)) (fun i => v p (φ i))).mpr hp))).elim
    · exact (tailClass_unit_iff (fun i => F (φ i)) (fun i => v p (φ i))).mpr hp
  exact ⟨φ, hφ, hu, fractionFieldOfTailSubring (fun i => F (φ i)) R hu⟩

end
end MSPN

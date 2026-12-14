import MS.Vandermonde
import MS.Reduction
import Mathlib.Algebra.Polynomial.Roots

/-!
# Good-place digit determinant

Evaluate on rows (x^i,1), with x left indeterminate. The rescaled
evaluation determinant and the pair product are integral polynomials.
The residue test x = X in the rational function field ensures both
reduce to nonzero polynomials. Their ratio is constant by Vandermonde.
Reading a unit coefficient on each side gives both valuation inequalities.
-/

namespace Morton.Local.Good
open Finset MortBasis Morton.Interpolation Vandermonde
noncomputable section
open scoped Classical

variable {K L S R ν : Type*} [Field K] [Field L] [CommRing S]
  {d t n : ℕ} {F : Presentation K d} {a : K}

/-- A polynomial identity linking the original field and one residue-field
test. Only finitely many distinct powers of z will be needed. -/
def Linked (u : S →+* K) (r : S →+* L) (z : L) (f : K → K) (b : L) : Prop :=
  ∃ p : Polynomial S,
    (∀ x, Polynomial.eval x (p.map u) = f x) ∧ Polynomial.eval z (p.map r) = b

variable {u : S →+* K} {r : S →+* L} {z : L}

namespace Linked

variable {f g : K → K} {b c : L}

lemma const (s : S) : Linked u r z (fun _ => u s) (r s) := by
  exact ⟨Polynomial.C s, by simp, by simp⟩

lemma arg : Linked u r z (fun x => x) z :=
  ⟨Polynomial.X, by simp, by simp⟩

lemma one : Linked u r z (fun _ => 1) 1 := ⟨1, by simp, by simp⟩
lemma zero : Linked u r z (fun _ => 0) 0 := ⟨0, by simp, by simp⟩

lemma add (hf : Linked u r z f b) (hg : Linked u r z g c) :
    Linked u r z (fun x => f x + g x) (b+c) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨p+q, by simp [hp,hq], by simp [hp',hq']⟩

lemma sub (hf : Linked u r z f b) (hg : Linked u r z g c) :
    Linked u r z (fun x => f x - g x) (b-c) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨p-q, by simp [hp,hq], by simp [hp',hq']⟩

lemma mul (hf : Linked u r z f b) (hg : Linked u r z g c) :
    Linked u r z (fun x => f x * g x) (b*c) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨p*q, by simp [hp,hq], by simp [hp',hq']⟩

lemma pow (hf : Linked u r z f b) (n : ℕ) :
    Linked u r z (fun x => f x ^ n) (b^n) := by
  obtain ⟨p,hp,hp'⟩ := hf
  exact ⟨p^n, by simp [hp], by simp [hp']⟩

lemma sum {ι : Type*} (I : Finset ι) {a : K → ι → K} {b : ι → L}
    (h : ∀ i, Linked u r z (fun x => a x i) (b i)) :
    Linked u r z (fun x => ∑ i ∈ I, a x i) (∑ i ∈ I, b i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

lemma prod {ι : Type*} (I : Finset ι) {a : K → ι → K} {b : ι → L}
    (h : ∀ i, Linked u r z (fun x => a x i) (b i)) :
    Linked u r z (fun x => ∏ i ∈ I, a x i) (∏ i ∈ I, b i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty]; exact one
  | @insert i I hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

lemma combination (a : ℕ → S) (d : ℕ) {Y : K → K × K} {Z : L × L}
    (h₁ : Linked u r z (fun x => (Y x).1) Z.1)
    (h₂ : Linked u r z (fun x => (Y x).2) Z.2) :
    Linked u r z (fun x => comb d (u ∘ a) (Y x)) (comb d (r ∘ a) Z) := by
  unfold comb
  apply sum
  intro j
  exact (const (a j)).mul ((h₁.pow j).mul (h₂.pow (d-j)))

lemma digit (a b : ℕ → S) (d : ℕ) (w : List ℕ) {Y : K → K × K} {Z : L × L}
    (h₁ : Linked u r z (fun x => (Y x).1) Z.1)
    (h₂ : Linked u r z (fun x => (Y x).2) Z.2) :
    Linked u r z (fun x => Q (d-1) (pair d (u ∘ a) (u ∘ b)) w (Y x))
      (Q (d-1) (pair d (r ∘ a) (r ∘ b)) w Z) := by
  induction w generalizing Y Z with
  | nil => exact one
  | cons i w ih =>
    exact ((h₁.pow i).mul (h₂.pow (d-1-i))).mul
      (ih (Y := fun x => pair d (u ∘ a) (u ∘ b) (Y x)) (Z := pair d (r ∘ a) (r ∘ b) Z)
        (combination a d h₁ h₂) (combination b d h₁ h₂))

lemma expanded {κ : Type*} {a : K → κ → K} {b : κ → L} (l : List κ)
    (ha : ∀ j, Linked u r z (fun x => a x j) (b j))
    {D : K → List κ → K} {E : List κ → L}
    (hD : ∀ s, Linked u r z (fun x => D x s) (E s)) :
    Linked u r z (fun x => expand (a x) (D x) l) (expand b E l) := by
  induction l generalizing D E with
  | nil => exact zero
  | cons j l ih =>
    exact ((ha j).mul (hD l)).sub
      (ih (D := fun x s => D x (j::s)) (E := fun s => E (j::s)) (fun s => hD (j::s)))

lemma determinant {ι κ : Type*} {A : K → ι → κ → K} {B : ι → κ → L}
    (s : List ι) (l : List κ) (h : ∀ i j, Linked u r z (fun x => A x i j) (B i j)) :
    Linked u r z (fun x => minor (A x) s l) (minor B s l) := by
  induction s generalizing l with
  | nil => exact one
  | cons i s ih =>
    exact expanded (a := fun x => A x i) (b := B i) (D := fun x => minor (A x) s)
      (E := minor B s) l (h i) ih

end Linked

def powers (x : K) (i : ℕ) : K × K := (x^i,1)

def evaluation (d t : ℕ) (G : K × K → K × K) (x : K) : K :=
  minor (fun i w => Q (d-1) G w (powers x i))
    (range (d^t)).toList (words (d-1) t).toList

lemma eval_link (a b : ℕ → S) :
    Linked u r z (evaluation d t (pair d (u ∘ a) (u ∘ b)))
      (evaluation d t (pair d (r ∘ a) (r ∘ b)) z) := by
  unfold evaluation
  apply Linked.determinant
  intro i w
  exact Linked.digit a b d w (Y := fun x => powers x i) (Z := powers z i)
    (Linked.arg.pow i) Linked.one

lemma pairs_link :
    Linked u r z (fun x => pairs (powers x) (range n)) (pairs (powers z) (range n)) := by
  unfold pairs
  apply Linked.prod
  intro i
  apply Linked.prod
  intro j
  exact ((Linked.arg.pow i).mul Linked.one).sub (Linked.one.mul (Linked.arg.pow j))

lemma distinct_powers {z : L} (hz : ∀ i < n, ∀ j < n, z^i = z^j → i = j) :
    Distinct (range n) (powers z) := by
  constructor
  · intro i _ he
    exact one_ne_zero (α := L) (congrArg Prod.snd he)
  intro i hi j hj h
  simp only [wedge,powers,mul_one,one_mul]
  exact sub_ne_zero.mpr (fun e => h (hz _ (mem_range.mp hi) _ (mem_range.mp hj) e))

/-- The reduced determinant cannot vanish on a separated grid, including
when the reduction is inseparable. Only the Sylvester property is used. -/
lemma eval_ne {G : L × L → L × L} (hd : 2 ≤ d)
    (hs : Sylvester (d-1) G) (hz : Distinct (range (d^t)) (powers z)) :
    evaluation d t G z ≠ 0 := by
  let U := range (d^t)
  let W := words (d-1) t
  let A := fun i w => Q (d-1) G w (powers z i)
  have hc : U.card = (d-1+1)^t := by
    unfold U
    rw [card_range, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hr : RowsIndependent U W A := row_independent hs t hz hc
  have he : U.card = W.card := by rw [hc]; exact (card_words _ _).symm
  obtain ⟨s,hm,hl,hn⟩ := nonzero_minor hr he _ (nodup_toList W) (fun _ h => mem_toList.mp h)
  have hnd := minor_nodup hn
  have heq : s.toFinset = U := by
    apply eq_of_subset_of_card_le (fun i hi => hm i (List.mem_toFinset.mp hi))
    rw [List.toFinset_card_of_nodup hnd, hl, length_toList, he]
  have hp : s.Perm U.toList := (List.perm_ext_iff_of_nodup hnd (nodup_toList _)).mpr
    fun i => by rw [← List.mem_toFinset,heq,mem_toList]
  obtain ⟨ε,_,hε⟩ := perm_sign A hp
  intro h
  change minor A U.toList W.toList = 0 at h
  exact hn (by rw [hε,h,mul_zero])

def rescaled (a : K) (F : Presentation K d) (Y : K × K) : K × K :=
  (a * (F.F Y).1,a * (F.F Y).2)

lemma digit_scale (a : K) (F : Presentation K d) (s : ℕ)
    {w : List ℕ} (hw : w ∈ words (d-1) t) {Y Z : K × K}
    (h₁ : Z.1 = scale d a s * Y.1) (h₂ : Z.2 = scale d a s * Y.2) :
    Q (d-1) (rescaled a F) w Z =
      (∏ i ∈ range t, (scale d a (s+i))^(d-1)) * Q (d-1) F.F w Y := by
  induction t generalizing w Y Z s with
  | zero =>
    rw [words, mem_singleton] at hw
    simp [hw,Q]
  | succ t ih =>
    rw [words] at hw
    obtain ⟨⟨i,w⟩,hw',rfl⟩ := mem_map.mp hw
    obtain ⟨hi,hw⟩ := mem_product.mp hw'
    change Q (d-1) (rescaled a F) (i::w) Z =
      _ * Q (d-1) F.F (i::w) Y
    have hs₁ : (rescaled a F Z).1 = scale d a (s+1) * (F.F Y).1 := by
      unfold rescaled
      rw [scale]
      change a * (F.F Z).1 = _
      rw [form_homogeneous F.fst _ Z Y h₁ h₂,mul_assoc]
    have hs₂ : (rescaled a F Z).2 = scale d a (s+1) * (F.F Y).2 := by
      unfold rescaled
      rw [scale]
      change a * (F.F Z).2 = _
      rw [form_homogeneous F.snd _ Z Y h₁ h₂,mul_assoc]
    have hm := form_homogeneous (mono_form (Nat.le_of_lt_succ (mem_range.mp hi))) _ Z Y h₁ h₂
    rw [Q,Q,hm,ih (s+1) hw hs₁ hs₂,prod_range_succ']
    simp only [Nat.add_zero,Nat.add_succ,Nat.succ_add]
    ring

private lemma expand_scaled {κ : Type*} (l : List κ) (a b : K) (f g : κ → K)
    (D E : List κ → K) (hf : ∀ j ∈ l, f j = a * g j)
    (hD : ∀ s, (∀ j ∈ s, j ∈ l) → D s = b * E s) :
    expand f D l = (a*b) * expand g E l := by
  induction l generalizing D E with
  | nil => simp [expand]
  | cons i l ih =>
    rw [List.forall_mem_cons] at hf
    rw [expand,expand,hf.1,hD l (fun j h => List.mem_cons_of_mem _ h)]
    rw [ih (fun s => D (i::s)) (fun s => E (i::s)) hf.2]
    · ring
    intro s hs
    apply hD
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (hs j hj)

lemma minor_scaled {ι κ : Type*} (s : List ι) (l : List κ)
    (a : K) (A B : ι → κ → K) (h : ∀ i, ∀ j ∈ l, A i j = a * B i j) :
    minor A s l = a^s.length * minor B s l := by
  induction s generalizing l with
  | nil => simp [minor]
  | cons i s ih =>
    rw [minor, minor, List.length_cons, pow_succ']
    exact expand_scaled _ _ _ _ _ _ _ (h i) (fun _ hs => ih _ fun k j hj => h k j (hs j hj))

lemma eval_scale (a : K) (F : Presentation K d) (t : ℕ) (x : K) :
    evaluation d t (rescaled a F) x =
      rowScale d t a ^ (d^t) * det F (powers x) t (range (d^t)).toList := by
  unfold evaluation det
  have he : (range (d^t)).toList.length = d^t := by rw [length_toList,card_range]
  apply Eq.trans (minor_scaled _ _ (rowScale d t a) _ (eval F (powers x)) ?_)
  · rw [he]
  intro i j hj
  have h := digit_scale a F 0 (mem_toList.mp hj) (Y := powers x i) (Z := powers x i)
    (by simp [scale]) (by simp [scale])
  simpa only [Nat.zero_add,eval,rowScale] using h

section Transfer

variable [CharZero K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : Places K R ν} {v : ν}

private lemma nonzero_coeff {p : Polynomial S} (h : Polynomial.eval z (p.map r) ≠ 0) :
    ∃ n, r (p.coeff n) ≠ 0 := by
  by_contra he
  have hz : p.map r = 0 := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    exact Classical.byContradiction fun hn => he ⟨n,hn⟩
  exact h (by rw [hz,Polynomial.eval_zero])

/-- Comparison of two integral polynomials which remain nonzero on
reduction. A constant ratio over the fraction field is a local unit. -/
lemma ratio_unit {f g : K → K} {b c : L} {q : K}
    (inside : ∀ y, u y ≠ 0 → P.log v (u y) ≤ 0)
    (units : ∀ y, r y ≠ 0 → u y ≠ 0 ∧ P.log v (u y) = 0)
    (hf : Linked u r z f b) (hg : Linked u r z g c)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (he : ∀ n : ℕ, 2 ≤ n → f n = q * g n) :
    P.log v q = 0 := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨s,hs,hs'⟩ := hg
  have hpoly : p.map u = Polynomial.C q * s.map u := by
    apply Polynomial.eq_of_infinite_eval_eq
    let e (n : ℕ) := (↑(n+2) : K)
    have hinj : Function.Injective e := by
      intro i j hij
      exact Nat.add_right_cancel (Nat.cast_injective (R := K) hij)
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n,rfl⟩
    change Polynomial.eval (e n) _ = Polynomial.eval (e n) _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hp, hs]
    exact he (n+2) (by omega)
  have hcoeff (n : ℕ) : u (p.coeff n) = q * u (s.coeff n) := by
    have h := congrArg (fun d : Polynomial K => d.coeff n) hpoly
    simpa only [Polynomial.coeff_map, Polynomial.coeff_C_mul] using h
  obtain ⟨i,hi⟩ := nonzero_coeff (z := z) (r := r) (p := p) (by rwa [hp'])
  obtain ⟨j,hj⟩ := nonzero_coeff (z := z) (r := r) (p := s) (by rwa [hs'])
  obtain ⟨hpi,hui⟩ := units _ hi
  obtain ⟨hsj,huj⟩ := units _ hj
  have hne := hpi
  rw [hcoeff] at hne
  obtain ⟨hq,hsi⟩ := mul_ne_zero_iff.mp hne
  have hpj : u (p.coeff j) ≠ 0 := by rw [hcoeff]; exact mul_ne_zero hq hsj
  have hupper := inside _ hpj
  rw [hcoeff,P.mul _ _ _ hq hsj,huj,add_zero] at hupper
  rw [hcoeff,P.mul _ _ _ hq hsi] at hui
  exact le_antisymm hupper (hui.symm.le.trans (add_le_of_nonpos_right (inside _ hsi)))

/-- Good reduction test. The ground ring S maps to K and to a residue
extension L. The two coefficient arrays in S present the scaled lift.
The construction tests the reduced Sylvester map over L, using z with
enough distinct powers, even for small residue characteristics. -/
theorem unit_of_reduction
    (hd : 2 ≤ d) (a : K) (F : Presentation K d) (t : ℕ)
    (ha : a ≠ 0) (u : S →+* K) (r : S →+* L) (z : L)
    (inside : ∀ y, u y ≠ 0 → P.log v (u y) ≤ 0)
    (units : ∀ y, r y ≠ 0 → u y ≠ 0 ∧ P.log v (u y) = 0)
    (A B : ℕ → S)
    (hmodel : pair d (u ∘ A) (u ∘ B) = rescaled a F)
    (hs : Sylvester (d-1) (pair d (r ∘ A) (r ∘ B)))
    (hz : ∀ i < d^t, ∀ j < d^t, z^i = z^j → i = j) :
    P.log v (scalar F t * rowScale d t a ^ (d^t)) = 0 := by
  let c := scalar F t * rowScale d t a ^ (d^t)
  have hsep := distinct_powers hz
  have hf := eval_link (d := d) (t := t) (u := u) (r := r) (z := z) A B
  rw [hmodel] at hf
  have hg := pairs_link (u := u) (r := r) (z := z) (n := d^t)
  have hn := eval_ne hd hs hsep
  have hw := pairs_ne hsep
  have hq : P.log v (c^4) = 0 := by
    apply ratio_unit inside units (hf.pow 4) (hg.pow 2) (pow_ne_zero _ hn) (pow_ne_zero _ hw)
    intro n hn'
    have hx : Distinct (range (d^t)) (powers (n : K)) := by
      apply distinct_powers
      intro i _ j _ he
      rw [← Nat.cast_pow,← Nat.cast_pow] at he
      exact Nat.pow_right_injective hn' (Nat.cast_injective he)
    have h := factorization F hd hx (Subset.refl _) (card_range _)
      (nodup_toList _) (toList_toFinset _)
    change det F (powers (n : K)) t (range (d^t)).toList ^ 2 =
      pairSign (d^t) * scalar F t ^ 2 * pairs (powers (n : K)) (range (d^t)) at h
    change evaluation d t (rescaled a F) n ^ 4 =
      c^4 * pairs (powers (n : K)) (range (d^t)) ^ 2
    rw [eval_scale, mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul (det _ _ _ _), h]
    unfold c
    rcases pairSign_cases (K := K) (d^t) with he|he <;> rw [he] <;> ring
  have hrow : rowScale d t a ≠ 0 := by
    exact prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (scale_ne d ha s)
  have hc : c ≠ 0 := mul_ne_zero (scalar_ne F hd t) (pow_ne_zero _ hrow)
  rw [log_pow P v hc, Nat.cast_ofNat] at hq
  exact (mul_eq_zero.mp hq).resolve_left (by norm_num)

end Transfer

section FinitePlace
open NumberField MortAbsolute

variable {E : Type} [Field E] [NumberField E]

abbrev Integers (v : FinitePlace E) := (v.maximalIdeal.valuation E).valuationSubring

abbrev Residue (v : FinitePlace E) := IsLocalRing.ResidueField (Integers v)

/-- A single transcendental element gives an arbitrarily large test grid
over the residue field. Its powers remain separated in characteristic p. -/
abbrev TestField (v : FinitePlace E) := FractionRing (Polynomial (Residue v))

def reduction (v : FinitePlace E) : Integers v →+* TestField v :=
  (algebraMap (Polynomial (Residue v)) (TestField v)).comp
    (Polynomial.C.comp (IsLocalRing.residue (Integers v)))

def testPoint (v : FinitePlace E) : TestField v :=
  algebraMap (Polynomial (Residue v)) (TestField v) Polynomial.X

lemma testPoint_powers (v : FinitePlace E) {i j : ℕ}
    (he : testPoint v ^ i = testPoint v ^ j) : i = j := by
  unfold testPoint at he
  rw [← map_pow, ← map_pow] at he
  have e := IsFractionRing.injective _ _ he
  simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree e

lemma abs_integral (v : FinitePlace E) (x : Integers v) :
    v ((Integers v).subtype x) ≤ 1 := by
  have hv := ((v.maximalIdeal.valuation E).mem_valuationSubring_iff _).mp x.property
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hh := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).monotone hv
  rw [map_one] at hh
  exact_mod_cast hh

lemma log_inside (V : Finset (FinitePlace E)) (bad : FinitePlace E → Bool)
    (v : FinitePlace E) (x : Integers v) :
    (places V bad).log (.inr v) ((Integers v).subtype x) ≤ 0 := by
  rw [finite_log]
  exact div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (v.val.nonneg _) (abs_integral v x)) degree_pos.le

lemma log_of_residue_ne (V : Finset (FinitePlace E)) (bad : FinitePlace E → Bool)
    (v : FinitePlace E) (x : Integers v) (hx : reduction v x ≠ 0) :
    (Integers v).subtype x ≠ 0 ∧
    (places V bad).log (.inr v) ((Integers v).subtype x) = 0 := by
  have hu : IsUnit x := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro h
    exact hx (by simp only [reduction,RingHom.comp_apply,h,map_zero])
  obtain ⟨y,hy⟩ := hu.exists_right_inv
  have h := congrArg (Integers v).subtype hy
  rw [map_mul,map_one] at h
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp (h.symm ▸ one_ne_zero : (Integers v).subtype x *
    (Integers v).subtype y ≠ (0:E))
  have hsum := (places V bad).mul (.inr v) _ _ hx' hy'
  rw [h,(places V bad).one] at hsum
  exact ⟨hx',le_antisymm (log_inside V bad v x)
    (hsum.le.trans (add_le_of_nonpos_right (log_inside V bad v y)))⟩

/-- A primitive integral coefficient model whose reduction has surjective
Sylvester map over the rational function field of the residue field. -/
def GoodReduction (v : FinitePlace E) (F : Presentation E d) (a : E) : Prop :=
  ∃ A B : ℕ → Integers v,
    pair d ((Integers v).subtype ∘ A) ((Integers v).subtype ∘ B) = rescaled a F ∧
    Sylvester (d-1) (pair d (reduction v ∘ A) (reduction v ∘ B))

theorem finite_unit (V : Finset (FinitePlace E)) (bad : FinitePlace E → Bool)
    (v : FinitePlace E) (hd : 2 ≤ d) (F : Presentation E d) (t : ℕ)
    {a : E} (ha : a ≠ 0) (h : GoodReduction v F a) :
    (places V bad).log (.inr v) (Vandermonde.scalar F t * rowScale d t a ^ (d^t)) = 0 := by
  obtain ⟨A,B,hmodel,hs⟩ := h
  exact unit_of_reduction hd a F t ha (Integers v).subtype (reduction v) (testPoint v)
    (fun x _ => log_inside V bad v x) (log_of_residue_ne V bad v)
    A B hmodel hs (fun _ _ _ _ he => testPoint_powers v he)

/-- Direct unit argument of Morton.Local.Input.ofDigits for number fields.
The support may include any additional places. -/
theorem unit (V : Finset (FinitePlace E)) (bad : FinitePlace E → Bool)
    (hd : 2 ≤ d) (F : Presentation E d) (t : ℕ) (a : Place E → E)
    (ha : ∀ v ∈ (places V bad).V, a v ≠ 0)
    (hgood : ∀ v ∈ V, bad v = false → GoodReduction v F (a (.inr v))) :
    ∀ v ∈ (places V bad).V, good (places V bad) v →
      (places V bad).log v (Vandermonde.scalar F t * rowScale d t (a v) ^ (d^t)) = 0 := by
  intro v hv hg
  cases v with
  | inl w => exact (hg.2 rfl).elim
  | inr v =>
    exact finite_unit V bad v hd F t (ha _ hv) (hgood v (inr_mem_disjSum.mp hv) hg.1)

end FinitePlace

end
end Morton.Local.Good

namespace Morton.Local.Good
open MortBasis Morton.Interpolation Morton.OneStep Finset
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] {d : ℕ}

private lemma minor_zero {ι κ : Type*} {A : ι → κ → K} {i : ι} (s : List ι)
    (l : List κ) (hi : i ∈ s) (hz : ∀ j ∈ l, A i j = 0) :
    minor A s l = 0 := by
  have go (r : κ → K) (D : List κ → K) (l : List κ)
      (h : ∀ j ∈ l, r j = 0) : expand r D l = 0 := by
    induction l generalizing D with
    | nil => rfl
    | cons j l ih =>
      rw [List.forall_mem_cons] at h
      rw [expand,h.1,ih _ h.2,zero_mul,sub_zero]
  obtain ⟨p,q,he⟩ := List.mem_iff_append.mp hi
  have hp : s.Perm (i :: (p ++ q)) := by
    rw [he]
    exact List.perm_middle
  obtain ⟨a,_,h⟩ := Vandermonde.perm_sign A hp
  rw [h,minor,go _ _ _ hz,mul_zero]

lemma independent_of_minor {ι κ : Type*} [DecidableEq ι] {A : ι → κ → K}
    {I : Finset ι} {J : Finset κ} {s : List ι} (hnd : s.Nodup) (hs : s.toFinset = I)
    (hn : minor A s J.toList ≠ 0) : RowsIndependent I J A := by
  intro c hz i hi
  let B := fun p j => if p = i then ∑ q ∈ I, c q * A q j else A p j
  have hr := row_replacement (A := A) (B := B) hnd hs J.toList i hi c
    (by funext j; simp [B]) (by intro j hj; funext k; simp [B,hj])
  have hm : i ∈ s := List.mem_toFinset.mp (hs.symm ▸ hi)
  have he : minor B s J.toList = 0 := minor_zero _ _ hm (fun j hj => by
    simp only [B,ite_true,hz j (mem_toList.mp hj)])
  rw [hr] at he
  exact (mul_eq_zero.mp he).resolve_right hn

/-- A nonzero reduced Sylvester determinant suffices for the reduced
form spanning condition. No counting argument over a finite field is used. -/
theorem sylvester_of_minor {a b : ℕ → K} (hd : 1 ≤ d)
    {s : List ℕ} (hnd : s.Nodup) (hs : s.toFinset = range (2*d))
    (hn : minor (matrix d a b) s (slots d).toList ≠ 0) :
    Sylvester (d-1) (pair d a b) := by
  have hr := independent_of_minor hnd hs hn
  have hc : (range (2*d)).card = (slots d).card := by rw [card_range,slots_card]
  intro f hf
  rw [show d-1+1+(d-1) = 2*d-1 by omega] at hf
  obtain ⟨c,he⟩ := mono_span hf
  obtain ⟨g,hg⟩ := (hr.transpose hc).span hc.symm c
  let a' := fun i => g (false,i)
  let b' := fun i => g (true,i)
  have hg' : coeff a' b' = g := by
    funext j
    rcases j with ⟨_|_,i⟩ <;> rfl
  refine ⟨_,_,comb_form _ a',comb_form _ b',fun Y => ?_⟩
  rw [he,show 2*d-1+1 = 2*d by omega]
  calc
    _ = ∑ i ∈ range (2*d), mono (2*d-1) i Y *
        ∑ j ∈ slots d, g j * matrix d a b i j := by
      apply sum_congr rfl
      intro i hi
      rw [hg i hi]
    _ = ∑ j ∈ slots d, g j * (comb d (block a b j.1) Y * mono (d-1) j.2 Y) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← column_eval d a b j hj,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← hg',rhs_eval hd]; rfl

open NumberField MortAbsolute
variable {E : Type} [Field E] [NumberField E]

lemma integral_iff (v : FinitePlace E) (x : E) :
    x ∈ Integers v ↔ v x ≤ 1 := by
  rw [Integers, Valuation.mem_valuationSubring_iff,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hh := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).le_iff_le
    (a := v.maximalIdeal.valuation E x) (b := 1)
  rw [map_one] at hh
  exact_mod_cast hh.symm

lemma nonzero_reduction (v : FinitePlace E) {x : Integers v}
    (hx : v.maximalIdeal.valuation E ((Integers v).subtype x) = 1) :
    reduction v x ≠ 0 := by
  have hr : IsLocalRing.residue (Integers v) x ≠ 0 := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
    apply isUnit_iff_exists_inv.mpr
    have hne : (Integers v).subtype x ≠ 0 := by
      intro h
      rw [h,map_zero] at hx
      exact zero_ne_one hx
    have hm : ((Integers v).subtype x)⁻¹ ∈ Integers v := by
      apply ((v.maximalIdeal.valuation E).mem_valuationSubring_iff _).mpr
      rw [map_inv₀,hx,inv_one]
    refine ⟨⟨_,hm⟩,Subtype.ext ?_⟩
    exact mul_inv_cancel₀ hne
  intro h
  apply hr
  apply Polynomial.C_injective
  apply IsFractionRing.injective (Polynomial (Residue v)) (TestField v)
  rw [map_zero,map_zero]
  exact h

lemma integral_coefficients (v : FinitePlace E) {a : E} {b : ℕ → E}
    (h : ∀ i ≤ d, v (a * b i) ≤ 1) :
    ∃ B : ℕ → Integers v, ∀ i ≤ d, (Integers v).subtype (B i) = a * b i := by
  let B : ℕ → Integers v := fun i =>
    if hi : i ≤ d then ⟨a * b i,(integral_iff _ _).mpr (h _ hi)⟩ else 0
  exact ⟨B,fun i hi => by dsimp [B]; rw [dite_eq_left hi]⟩

lemma comb_scaled {b c : ℕ → K} {a : K} (h : ∀ i ≤ d, c i = a * b i) (Y : K × K) :
    comb d c Y = a * comb d b Y := by
  unfold comb
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [h _ (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]

/-- A primitive resultant of valuation zero supplies the reduced
Sylvester condition used by the polynomial argument above. -/
theorem good_of_resultant (V : Finset (FinitePlace E)) (bad : FinitePlace E → Bool)
    (v : FinitePlace E) (hd : 2 ≤ d) (F : Presentation E d)
    {b c : ℕ → E} (D : OneStep.Resultant d b c) (hF : pair d b c = F.F)
    {a : E} (ha : a ≠ 0)
    (hb : ∀ i ≤ d, v (a * b i) ≤ 1) (hc : ∀ i ≤ d, v (a * c i) ≤ 1)
    (hres : (places V bad).log (.inr v) (a^(2*d) * D.value) = 0) :
    GoodReduction v F a := by
  let u := (Integers v).subtype
  let r := reduction v
  obtain ⟨B,hB⟩ := integral_coefficients v hb
  obtain ⟨C,hC⟩ := integral_coefficients v hc
  refine ⟨B,C,?_,?_⟩
  · funext Y
    unfold rescaled
    rw [← hF]
    exact Prod.ext (comb_scaled hB Y) (comb_scaled hC Y)
  have links (i : ℕ) (j : Bool × ℕ) :
      Linked u r 0 (fun _ => matrix d (u ∘ B) (u ∘ C) i j)
        (matrix d (r ∘ B) (r ∘ C) i j) := by
    unfold matrix
    split
    · unfold block
      split
      · exact Linked.const _
      · exact Linked.const _
    exact Linked.zero
  have he (i : ℕ) (j : Bool × ℕ) :
      matrix d (u ∘ B) (u ∘ C) i j = a * matrix d b c i j := by
    unfold matrix
    split
    · rename_i h
      unfold block
      split
      · exact hC _ h.2
      · exact hB _ h.2
    rw [mul_zero]
  have hlink := Linked.determinant (A := fun _ => matrix d (u ∘ B) (u ∘ C))
    (B := matrix d (r ∘ B) (r ∘ C)) D.rows (slots d).toList links
  obtain ⟨p,hup,hdown⟩ := hlink
  let x := Polynomial.eval 0 p
  have hscale : u x = a^(2*d) * D.value := by
    have h := hup (u 0)
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, minor_scaled _ _ a _ (matrix d b c)
      (fun i j _ => he i j), ← List.toFinset_card_of_nodup D.nodup, D.full,card_range] at h
    exact h
  have hn : a^(2*d) * D.value ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) D.nz
  have hv := (finite_log_zero V bad v hn).mp hres
  rw [← hscale] at hv
  have hred := nonzero_reduction v hv
  have hp : r x = minor (matrix d (r ∘ B) (r ∘ C)) D.rows (slots d).toList := by
    unfold x
    rw [← Polynomial.eval₂_at_apply r, map_zero, ← Polynomial.eval_map]
    exact hdown
  exact sylvester_of_minor (le_trans (by decide) hd) D.nodup D.full (hp ▸ hred)

lemma normalized_integral {b c : ℕ → E} (hn : coeffVector d b c ≠ 0)
    (v : FinitePlace E) (j : Bool) (i : ℕ) (hi : i ≤ d) :
    v (Reduction.normalizer d b c (.inr v) * block b c j i) ≤ 1 := by
  let w : Place E := .inr v
  obtain ⟨k,he,hs⟩ := Reduction.normalizer_spec d b c w
  change abv w (Reduction.normalizer d b c w * block b c j i) ≤ 1
  rw [hs,map_mul,map_inv₀,he,inv_mul_le_iff₀ (coeff_norm_pos hn w),mul_one]
  have h := Finite.le_ciSup (fun k : CoeffIndex d => abv w (coeffVector d b c k))
    (j,⟨i,Nat.lt_succ_of_le hi⟩)
  cases j <;> exact h

/-- The unit condition in Input.ofDigits with the normalizer and bad-set
classifier from the same Sylvester determinant. No separate reduction,
residue-size or determinant-unit hypothesis is needed. -/
theorem number_unit (V : Finset (FinitePlace E)) {b c : ℕ → E}
    (D : OneStep.Resultant d b c) (hd : 2 ≤ d) (F : Presentation E d)
    (hF : pair d b c = F.F) (t : ℕ) :
    ∀ v ∈ (places V (Reduction.bad D)).V, good (places V (Reduction.bad D)) v →
      (places V (Reduction.bad D)).log v
        (Vandermonde.scalar F t * rowScale d t (Reduction.normalizer d b c v) ^ (d^t)) = 0 := by
  have hs : Sylvester (d-1) (pair d b c) := by rw [hF]; exact F.sylvester
  have hn := coeff_ne (le_trans (by decide) hd) hs
  apply unit V (Reduction.bad D) hd F t _ (fun v _ => Reduction.normalizer_ne hn v)
  intro v hv hg
  have hv' : (.inr v : Place E) ∈ (places V (Reduction.bad D)).V := inr_mem_disjSum.mpr hv
  have hgood : good (places V (Reduction.bad D)) (.inr v) :=
    ⟨hg,(mass_pos V (Reduction.bad D) v).ne'⟩
  exact good_of_resultant V (Reduction.bad D) v hd F D hF (Reduction.normalizer_ne hn (.inr v))
    (normalized_integral hn v false) (normalized_integral hn v true)
    (Reduction.unit_log V D hn (.inr v) hv' hgood)

end
end Morton.Local.Good

import MS.Height
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Fin.Tuple.Basic

/-!
# From homogeneous polynomial coefficients to an exceptional equation

The monomial exponents have the same type `Fin n →₀ ℕ` as the indices of a
multivariate polynomial. We evaluate its finite support explicitly. All
coefficient, degree and nonvanishing claims below concern this finite sum.
-/

namespace MortPolynomial
open Finset Morton MortGrid

variable {K : Type*} [Field K] {n m e : ℕ}

section Horner
variable {f g : K → K}

lemma constant (n : ℕ) (c : K) : Poly n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact ⟨c, fun _ => rfl⟩
  | succ n ih => exact ⟨c, fun _ => 0, ih 0, by simp⟩

lemma linear : Poly 1 (fun t : K => t) :=
  ⟨0, fun _ => 1, constant 0 1, by simp⟩

lemma lift_degree (hf : Poly n f) : Poly (n+1) f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, hc⟩ := hf
    exact ⟨c, fun _ => 0, constant 0 0, by simp [hc]⟩
  | succ n ih =>
    obtain ⟨a, p, hp, he⟩ := hf
    exact ⟨a, p, ih hp, he⟩

lemma weaken (hf : Poly n f) (hle : n ≤ m) : Poly m f := by
  induction m, hle using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact lift_degree ih

lemma plus (hf : Poly n f) (hg : Poly n g) : Poly n (fun t => f t + g t) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a+b, fun t => by simp only [ha, hb]⟩
  | succ n ih =>
    obtain ⟨a, p, hp, he⟩ := hf
    obtain ⟨b, q, hq, he'⟩ := hg
    exact ⟨a+b, _, ih hp hq, fun t => by simp only [he, he']; ring⟩

lemma scale (a : K) (hf : Poly n f) : Poly n (fun t => a * f t) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨b, hb⟩ := hf
    exact ⟨a*b, fun _ => by simp only [hb]⟩
  | succ n ih =>
    obtain ⟨b, p, hp, he⟩ := hf
    exact ⟨a*b, _, ih hp, fun t => by simp only [he]; ring⟩

lemma minus (hf : Poly n f) (hg : Poly n g) : Poly n (fun t => f t - g t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using plus hf (scale (-1) hg)

lemma times (hf : Poly n f) (hg : Poly m g) : Poly (n+m) (fun t => f t * g t) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a, ha⟩ := hf
    simp only [ha, Nat.zero_add]
    exact scale a hg
  | succ n ih =>
    obtain ⟨a, p, hp, he⟩ := hf
    have ht : Poly (n+m+1) (fun t => t * (p t * g t)) :=
      ⟨0, _, ih hp, fun _ => (zero_add _).symm⟩
    have h := plus (weaken (scale a hg) (by omega : m ≤ n+m+1)) ht
    rw [Nat.succ_add]
    simpa only [he, add_mul, mul_assoc] using h

lemma power (hf : Poly 1 f) (r : ℕ) : Poly r (fun t => f t ^ r) := by
  induction r with
  | zero => simpa only [pow_zero] using (constant 0 (1 : K))
  | succ r ih => simpa only [pow_succ] using times ih hf

lemma add_terms {ι : Type*} (A : Finset ι) (F : ι → K → K)
    (h : ∀ j ∈ A, Poly e (F j)) : Poly e (fun t => ∑ j ∈ A, F j t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant _ _
  | @insert j A hj ih =>
    simp only [sum_insert hj]
    exact plus (h j (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))

lemma multiply_terms {ι : Type*} (A : Finset ι) (F : ι → K → K) (deg : ι → ℕ)
    (h : ∀ j, Poly (deg j) (F j)) :
    Poly (∑ j ∈ A, deg j) (fun t => ∏ j ∈ A, F j t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty]; exact constant _ _
  | @insert j A hj ih =>
    simp only [sum_insert hj, prod_insert hj]
    exact times (h j) ih
end Horner

/-- An affine dependence on one variable, separately at each list entry. -/
def Affine (u : K → List K) : Prop :=
  ∀ j : ℕ, Poly 1 (fun t => ((u t)[j]?).getD 0)

lemma fixed (xs : List K) : Affine (fun _ : K => xs) := fun _ => constant _ _

lemma cons {x : K → K} {u : K → List K} (hx : Poly 1 x) (hu : Affine u) :
    Affine (fun t => x t :: u t) := by
  intro j
  cases j with
  | zero => exact hx
  | succ j => exact hu j

lemma sep_of_affine (e n : ℕ) (F : List K → K)
    (hf : ∀ u : K → List K, Affine u → Poly e (fun t => F (u t))) : Sep e n F := by
  induction n generalizing F with
  | zero => trivial
  | succ n ih =>
    rw [MortGrid.Sep]
    exact ⟨fun ys _ => hf _ (cons linear (fixed ys)),
      fun y => ih _ (fun u hu => hf _ (cons (constant 1 y) hu))⟩

/-- After the varying factor has been used, every remaining prefix product
and every consecutive difference depends affinely on the initial value. -/
lemma affine_suffix (xs : List K) (p : K → K) (hp : Poly 1 p) :
    Affine (fun t => differences (p t) xs) := by
  induction xs generalizing p with
  | nil => exact fixed []
  | cons x xs ih =>
    have hm : Poly 1 (fun t => p t * x) := by
      simpa only [mul_comm x] using scale x hp
    exact cons (minus hp hm) (ih _ hm)

omit [Field K] in
lemma head_update (x : Fin (m+1) → K) (t : K) :
    List.ofFn (Function.update x 0 t) = t :: List.ofFn (fun j : Fin m => x j.succ) := by
  rw [List.ofFn_succ, Function.update_self]
  simp only [Function.update_of_ne (Fin.succ_ne_zero _)]

omit [Field K] in
lemma tail_update (x : Fin (m+1) → K) (i : Fin m) (t : K) :
    List.ofFn (Function.update x i.succ t) =
      x 0 :: List.ofFn (Function.update (fun j : Fin m => x j.succ) i t) := by
  rw [List.ofFn_succ, Function.update_of_ne (i.succ_ne_zero.symm)]
  congr 2
  funext j
  by_cases h : j = i
  · subst j
    simp
  · rw [Function.update_of_ne (show j.succ ≠ i.succ from fun he => h (Fin.succ_injective _ he)),
      Function.update_of_ne h]

lemma affine_differences (p : K) (x : Fin m → K) (i : Fin m) :
    Affine (fun t => differences p (List.ofFn (Function.update x i t))) := by
  induction m generalizing p with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [head_update, differences]
      exact cons (minus (constant 1 p) (scale p linear)) (affine_suffix _ _ (scale p linear))
    | succ i =>
      simp only [tail_update, differences]
      exact cons (constant 1 _) (ih _ _ i)

theorem affine_parts (x : Fin m → K) (i : Fin m) :
    Affine (fun t => parts (List.ofFn (Function.update x i t))) :=
  cons (constant 1 (-1)) (affine_differences 1 x i)

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ

def monomial (a : Exponent n) (x : Fin n → K) : K :=
  ∏ i, (x i)^(a i)

def evaluate (A : Finset (Exponent n)) (c : Exponent n → K) (x : Fin n → K) : K :=
  ∑ a ∈ A, c a * monomial a x

def coords (xs : List K) (i : Fin n) : K := (xs[i.val]?).getD 0

def evalList (A : Finset (Exponent n)) (c : Exponent n → K) (xs : List K) : K :=
  evaluate A c (coords xs)

/-- The weight condition is exactly homogeneity of the given support. -/
def Homogeneous (A : Finset (Exponent n)) (e : ℕ) : Prop :=
  ∀ a ∈ A, ∑ i, a i = e

lemma evalList_ofFn (A : Finset (Exponent n)) (c : Exponent n → K) (x : Fin n → K) :
    evalList A c (List.ofFn x) = evaluate A c x := by
  have he : coords (List.ofFn x) = x := by
    funext i
    simp [coords, i.isLt]
  rw [evalList, he]

theorem homogeneous_eval (A : Finset (Exponent n)) (c : Exponent n → K)
    (he : Homogeneous A e) (r : K) (xs : List K) :
    evalList A c (xs.map (fun x => r*x)) = r^e * evalList A c xs := by
  have hvars (i : Fin n) : coords (xs.map (fun x => r*x)) i = r * coords xs i := by
    unfold coords
    rw [List.getElem?_map]
    cases xs[i.val]? <;> simp
  unfold evalList evaluate
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  unfold monomial
  simp only [hvars, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, he a ha]
  ring

/-- Restricting a homogeneous polynomial to a line gives a univariate
polynomial of degree at most its total degree, even for a constant line. -/
theorem affine_eval (A : Finset (Exponent n)) (c : Exponent n → K)
    (he : Homogeneous A e) (u : K → List K) (hu : Affine u) :
    Poly e (fun t => evalList A c (u t)) := by
  apply add_terms A (fun a t => c a * monomial a (coords (u t)))
  intro a ha
  apply scale
  rw [← he a ha]
  exact multiply_terms univ (fun i t => coords (u t) i ^ a i) a
    (fun i => power (hu i.val) _)

theorem triangular (A : Finset (Exponent (m+1))) (c : Exponent (m+1) → K)
    (he : Homogeneous A e) (x : Fin m → K) (i : Fin m) :
    Poly e (fun t => evalList A c (parts (List.ofFn (Function.update x i t)))) :=
  affine_eval A c he _ (affine_parts x i)

private lemma update_monomial (a : Exponent n) (x : Fin n → K) (i : Fin n) (u : K) :
    monomial a (Function.update x i (u * x i)) = u^(a i) * monomial a x := by
  unfold monomial
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_pow,
    ← mul_prod_erase univ (fun j => x j ^ a j) (mem_univ i), mul_assoc]
  have he : (∏ j ∈ univ.erase i, Function.update x i (u*x i) j ^ a j) =
      ∏ j ∈ univ.erase i, x j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [he]

private lemma eliminate (A : Finset (Exponent n)) (c : Exponent n → K)
    (b : Exponent n) (i : Fin n) (u : K) (x : Fin n → K) :
    evaluate (A.erase b) (fun a => (u ^ (a i) - u ^ (b i)) * c a) x =
      evaluate A c (Function.update x i (u*x i)) - u ^ (b i) * evaluate A c x := by
  unfold evaluate
  rw [sum_erase A (a := b) (by simp), mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [update_monomial]
  ring

variable [CharZero K]

private lemma two_pow_ne {j k : ℕ} (h : j ≠ k) : (2 : K)^j ≠ (2 : K)^k := by
  have hne : (2 : ℕ)^j ≠ 2^k := by
    rcases Nat.lt_or_gt_of_ne h with hj | hk
    · exact (Nat.pow_lt_pow_right (by decide) hj).ne
    · exact (Nat.pow_lt_pow_right (by decide) hk).ne'
  intro he
  apply hne
  apply Nat.cast_injective (R := K)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using he

/-- Separate two exponent vectors by doubling one variable. Subtracting
the corresponding multiple of the original polynomial eliminates one
term while keeping the distinguished coefficient nonzero. -/
theorem nonvanishing (A : Finset (Exponent n)) (c : Exponent n → K)
    (a : Exponent n) (ha : a ∈ A) (hne : c a ≠ 0) :
    ∃ x : Fin n → K, evaluate A c x ≠ 0 := by
  induction A using Finset.eraseInduction generalizing c with
  | H A ih =>
    by_cases hb : ∃ b ∈ A, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hb
      have hi : ∃ i, a i ≠ b i := by
        by_contra he
        exact hba (Finsupp.ext (fun i => (Classical.byContradiction
          (fun h => he ⟨i, h⟩) : a i = b i).symm))
      obtain ⟨i, hi⟩ := hi
      let c' := fun r : Exponent n => ((2:K)^(r i) - 2^(b i)) * c r
      have hne' : c' a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (two_pow_ne hi)) hne
      obtain ⟨x, hx⟩ := ih b hb c' (mem_erase.mpr ⟨hba.symm, ha⟩) hne'
      by_contra hz
      have he (w : Fin n → K) : evaluate A c w = 0 :=
        Classical.byContradiction fun h => hz ⟨w, h⟩
      apply hx
      unfold c'
      rw [eliminate, he, he, mul_zero, sub_zero]
    · refine ⟨fun _ => 1, ?_⟩
      unfold evaluate
      rw [sum_eq_single_of_mem a ha (fun b h hne => (hb ⟨b, h, hne⟩).elim)]
      simpa [monomial] using hne

/-- All four fields of `Morton.Equation` follow from one nonzero coefficient
and the weights of the supported monomials. -/
def equation (A : Finset (Exponent (m+1))) (c : Exponent (m+1) → K)
    (he : Homogeneous A e) (hne : ∃ a ∈ A, c a ≠ 0) : Equation K m e where
  eval := evalList A c
  hom := fun r xs _ => homogeneous_eval A c he r xs
  sep := sep_of_affine _ _ _ (affine_eval A c he)
  triangular := triangular A c he
  witness := by
    obtain ⟨a, ha, hca⟩ := hne
    obtain ⟨x, hx⟩ := nonvanishing A c a ha hca
    have h : evalList A c (List.ofFn x) ≠ 0 := by
      rw [evalList_ofFn]
      exact hx
    rw [List.ofFn_succ] at h
    exact ⟨x 0, List.ofFn (fun i : Fin m => x i.succ), List.length_ofFn, h⟩

/-- The coefficient function `P.coeff` of a rational multivariate polynomial
in n variables, represented as a finitely supported function. -/
abbrev RationalPolynomial (n : ℕ) := Exponent n →₀ ℚ

lemma homogeneous_iff (Q : RationalPolynomial n) :
    Homogeneous Q.support e ↔
      ∀ a, Q a ≠ 0 → a.sum (fun _ k => k) = e := by
  have hw (a : Exponent n) : a.sum (fun _ k => k) = ∑ i, a i :=
    Finsupp.sum_fintype _ _ (fun _ => rfl)
  simp only [Homogeneous, hw, Finsupp.mem_support_iff]

/-- Evaluation as the usual sum of coefficient times monomial. -/
def evalRat (Q : RationalPolynomial n) (x : Fin n → K) : K :=
  Q.sum fun a c => (c : K) * a.prod (fun i k => x i ^ k)

omit [CharZero K] in
lemma evalRat_eq (Q : RationalPolynomial n) (x : Fin n → K) :
    evalRat Q x = evaluate Q.support (fun a => (Q a : K)) x := by
  unfold evalRat evaluate Finsupp.sum
  apply sum_congr rfl
  intro a _
  exact congrArg (fun z => (Q a : K) * z)
    (Finsupp.prod_fintype a (fun i k => x i ^ k) (by simp))

/-- The same rational coefficients work in every characteristic-zero field. -/
def ofRat (K : Type*) [Field K] [CharZero K] (Q : RationalPolynomial (m+1))
    (hne : Q ≠ 0) (he : Homogeneous Q.support e) : Equation K m e :=
  equation Q.support (fun a => (Q a : K)) he (by
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne
    exact ⟨a, ha, Rat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)⟩)

/-- Alignment with the first m+1 coordinates of the input to higher abc. -/
theorem eval_prefix (Q : RationalPolynomial (m+1)) (hne : Q ≠ 0)
    (he : Homogeneous Q.support e) (ys : List K) (hy : ys.length = m+1)
    (t : K) (a : Fin (m+2) → K) (ha : List.ofFn a = ys ++ [t]) :
    (ofRat K Q hne he).eval ys = evalRat Q (a ∘ Fin.castSucc) := by
  have hv : coords ys = a ∘ Fin.castSucc := by
    funext i
    have hi : i.val < ys.length := by rw [hy]; exact i.isLt
    have hj : i.val < m+2 := Nat.lt_succ_of_lt i.isLt
    unfold coords
    rw [← List.getElem?_append_left (l₂ := [t]) hi, ← ha,
      List.getElem?_ofFn, dite_eq_left hj]
    rfl
  rw [evalRat_eq, ← hv]
  rfl

omit [CharZero K] in
lemma tuple_sum (a : Fin n → K) : (List.ofFn a).sum = ∑ i, a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, ih, Fin.univ_succ, Finset.sum_cons, sum_map]
    rfl

omit [Field K] [CharZero K] in
private lemma as_tuple (xs : List K) (hlen : xs.length = n) :
    ∃ a : Fin n → K, List.ofFn a = xs := by
  subst n
  exact ⟨xs.get, List.ofFn_get xs⟩

/-- Convert the finite-index form of the height inequality to the chart
used in §8. The support predicate and the numerical height inequality
remain arithmetic inputs. The sum, nonzero tests and omitted final
coordinate follow from the list data. -/
theorem sharp_of_tuple {R ν : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : Morton.Places K R ν) (Q : RationalPolynomial (m+1)) (hne : Q ≠ 0)
    (he : Homogeneous Q.support e) (covered : List K → Prop) (charge C : R)
    (abc : ∀ a : Fin (m+2) → K, (∑ i, a i) = 0 → (∀ i, a i ≠ 0) →
      evalRat Q (a ∘ Fin.castSucc) ≠ 0 → covered (List.ofFn a) →
      M.ht (List.ofFn a) ≤ 2 * (M.rad (List.ofFn a) + charge) + C) :
    M.Sharp (ofRat K Q hne he) covered charge C := by
  intro ys t hy _ hsum hnon hval hcov
  obtain ⟨a, ha⟩ := as_tuple (ys ++ [t]) (by simp [hy] : (ys ++ [t]).length = m+2)
  rw [eval_prefix Q hne he ys hy t a ha] at hval
  rw [← ha] at hsum hnon hcov ⊢
  rw [tuple_sum] at hsum
  exact abc a hsum (fun i => hnon _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) hval hcov

end MortPolynomial

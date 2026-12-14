import MS.Grid
import MS.Signs

/-! The prefix relation, its zero set, and simultaneous avoidance. -/
namespace Morton
open MortGrid
variable {K : Type*} [Field K]

def patterns : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => ((patterns n).image (List.cons true)) ∪ ((patterns n).image (List.cons false))

lemma patterns_card (n : ℕ) : (patterns n).card ≤ 2^n := by
  induction n with
  | zero => simp [patterns]
  | succ n ih =>
    rw [patterns, pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans ih) (Finset.card_image_le.trans ih))

lemma patterns_mem (b : List Bool) : b ∈ patterns b.length := by
  induction b with
  | nil => simp [patterns]
  | cons f b ih =>
    rw [List.length_cons, patterns]
    cases f
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ih)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ih)

def differences : K → List K → List K
  | _, [] => []
  | p, x::xs => (p - p*x) :: differences (p*x) xs

def parts (xs : List K) := (-1 : K) :: differences 1 xs
def relation (xs : List K) := parts xs ++ [xs.prod]
def oriented (b : List Bool) (zs : List K) := b.zipWith signed zs

lemma differences_sum (p : K) (xs : List K) :
    (differences p xs).sum + p * xs.prod = p := by
  induction xs generalizing p with
  | nil => simp [differences]
  | cons x xs ih =>
    simp only [differences, List.sum_cons, List.prod_cons]
    rw [add_assoc, ← mul_assoc, ih]
    ring

lemma relation_sum (xs : List K) : (relation xs).sum = 0 := by
  have h := differences_sum (1:K) xs
  simp only [one_mul] at h
  simp [relation, parts, h]

lemma differences_length (p : K) (xs : List K) :
    (differences p xs).length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [differences, ih]

lemma parts_length (xs : List K) : (parts xs).length = xs.length + 1 := by
  simp [parts, differences_length]

def regular (z : K) := z ≠ 0 ∧ z ≠ 1

lemma oriented_regular {b : List Bool} {zs : List K}
    (h : ∀ z ∈ zs, regular z) : ∀ z ∈ oriented b zs, regular z := by
  induction b generalizing zs with
  | nil => simp [oriented]
  | cons f b ih =>
    cases zs with
    | nil => simp [oriented]
    | cons z zs =>
      rw [List.forall_mem_cons] at h
      change ∀ x ∈ signed f z :: oriented b zs, regular x
      rw [List.forall_mem_cons]
      exact ⟨⟨signed_ne f h.1.1, by cases f <;> simp [signed, h.1.2]⟩, ih h.2⟩

lemma regular_prod {xs : List K} (h : ∀ z ∈ xs, regular z) : xs.prod ≠ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons]
    exact mul_ne_zero h.1.1 (ih h.2)

lemma differences_ne (p : K) (hp : p ≠ 0) (xs : List K)
    (h : ∀ z ∈ xs, regular z) : ∀ x ∈ differences p xs, x ≠ 0 := by
  induction xs generalizing p with
  | nil => simp [differences]
  | cons z zs ih =>
    rw [List.forall_mem_cons] at h
    rw [differences, List.forall_mem_cons]
    refine ⟨?_, ih _ (mul_ne_zero hp h.1.1) h.2⟩
    rw [← mul_one p, mul_assoc, one_mul, ← mul_sub]
    exact mul_ne_zero hp (sub_ne_zero.mpr (Ne.symm h.1.2))

lemma relation_ne {xs : List K} (h : ∀ z ∈ xs, regular z) :
    ∀ x ∈ relation xs, x ≠ 0 := by
  have ht := differences_ne 1 one_ne_zero xs h
  have hr := regular_prod h
  simp [relation, parts]
  intro a ha
  rcases ha with h'|rfl
  · exact ht a h'
  · exact hr

lemma output_true (p : K) (zs : List K) :
    output p (List.replicate zs.length true) zs = differences p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons z zs ih => simp [List.replicate_succ, output, differences, signed, ih]

/-- Polynomial information used by the selection step. The last bound is separate
degree after the unsigned triangular substitution. -/
structure Equation (K : Type*) [Field K] (m e : ℕ) where
  eval : List K → K
  hom : ∀ (a : K) (xs : List K), xs.length = m+1 →
      eval (xs.map (fun x => a*x)) = a^e * eval xs
  sep : Sep e (m+1) eval
  witness : ∃ y ys, List.length ys = m ∧ eval (y::ys) ≠ 0
  triangular : ∀ (x : Fin m → K) (i : Fin m),
    Poly e (fun t => eval (parts (List.ofFn (Function.update x i t))))

def bit {m : ℕ} (b : List Bool) (i : Fin m) : Bool := b[i.val]?.getD false

lemma oriented_ofFn {m : ℕ} (b : List Bool) (hb : b.length = m) (z : Fin m → K) :
    oriented b (List.ofFn z) = List.ofFn (fun i => signed (bit b i) (z i)) := by
  apply List.ext_getElem
  · simp [oriented, hb]
  · intro i h₁ h₂
    have hi : i < b.length := by simpa [hb] using h₂
    simp [oriented, List.getElem_zipWith, bit, List.getElem?_eq_getElem hi]

lemma select_tuple {m e : ℕ} (P : Equation K m e) (U : Finset K)
    (h1 : e+1 < U.card) (h2 : 2^m*e < U.card) :
    ∃ zs : List K, zs.length = m ∧ (∀ z ∈ zs, z ∈ U) ∧
      ∀ b : List Bool, b.length = m → P.eval (parts (oriented b zs)) ≠ 0 := by
  classical
  obtain ⟨y,ys,hys,hy⟩ := P.witness
  obtain ⟨zs,hl,_,hne⟩ := homogeneous_pullback U e h1 (List.replicate m true)
    P.eval e (by simpa using P.hom) (by simpa using P.sep) y ys (by simpa) hy
  rw [List.length_replicate] at hl
  have hw : ∃ x : Fin m → K, P.eval (parts (List.ofFn x)) ≠ 0 := by
    clear hys
    subst m
    refine ⟨zs.get, ?_⟩
    rw [List.ofFn_get]
    rw [output_true] at hne
    exact hne
  obtain ⟨z,hz,ha⟩ := simultaneous_grid U e (patterns m) (@bit m)
    (lt_of_le_of_lt (Nat.mul_le_mul_right e (patterns_card m)) h2)
    (fun x => P.eval (parts (List.ofFn x))) P.triangular hw Finset.univ
  refine ⟨List.ofFn z, by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hz i (Finset.mem_univ _)
  · intro b hb
    obtain ⟨x,hx,hval⟩ := ha b (by rw [← hb]; exact patterns_mem b)
    rw [oriented_ofFn b hb, ← show x = fun i => signed (bit b i) (z i) from
      funext fun i => hval i (Finset.mem_univ _)]
    exact hx

end Morton

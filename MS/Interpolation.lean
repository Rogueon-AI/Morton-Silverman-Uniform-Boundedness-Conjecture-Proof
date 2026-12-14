import MS.CrossRatio
import MS.Height
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Height of an interpolated projective map

A signed Laplace expansion constructs the kernel vector of a full-row-rank
matrix. We bound its nonzero entries locally. The triangle loss for a sum
of n terms is charged once in each dimension, giving the log-factorial
bound at the archimedean places.
-/
namespace Morton.Interpolation
open Finset MortBasis MortAnchors MortCross
noncomputable section
open scoped Classical
variable {K R ν ι κ : Type*} [Field K]

section Minors
/-- Exterior multiplication, written as a signed Laplace expansion. -/
def expand (r : κ → K) (D : List κ → K) : List κ → K
  | [] => 0
  | j::l => r j * D l - expand r (fun s => D (j::s)) l

def minor (A : ι → κ → K) : List ι → List κ → K
  | [], _ => 1
  | i::s, l => expand (A i) (minor A s) l

lemma expand_zero (r : κ → K) (l : List κ) : expand r (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [expand,ih,mul_zero,sub_zero]

lemma expand_linear (r : κ → K) (D E : List κ → K) (a : K) (l : List κ) :
    expand r (fun s => a * D s - E s) l = a*expand r D l - expand r E l := by
  induction l generalizing D E with
  | nil => simp [expand]
  | cons j l ih =>
    simp only [expand]
    rw [ih (fun s => D (j::s)) (fun s => E (j::s))]
    ring

lemma expand_twice (r q : κ → K) (D : List κ → K) (j : κ) (l : List κ) :
    expand r (expand q D) (j::l) =
    r j * expand q D l - q j * expand r D l + expand r (expand q (fun s => D (j::s))) l := by
  rw [expand,show (fun s => expand q D (j::s)) =
      (fun s => q j * D s - expand q (fun t => D (j::t)) s) by rfl,
    expand_linear]
  ring

lemma expand_swap (r q : κ → K) (D : List κ → K) (l : List κ) :
    expand r (expand q D) l = -expand q (expand r D) l := by
  induction l generalizing D with
  | nil => simp [expand]
  | cons j l ih =>
    rw [expand_twice, expand_twice q, ih]
    ring

lemma expand_repeat (r : κ → K) (D : List κ → K) (l : List κ) :
    expand r (expand r D) l = 0 := by
  induction l generalizing D with
  | nil => rfl
  | cons j l ih => rw [expand_twice,ih,sub_self,add_zero]

variable {A : ι → κ → K} {S : Finset ι} {T : Finset κ}

lemma minor_repeat (A : ι → κ → K) (i : ι) {s : List ι} (hi : i ∈ s) :
    expand (A i) (minor A s) = (fun _ => 0) := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    funext l
    change expand (A i) (expand (A j) (minor A s)) l = 0
    rcases List.mem_cons.mp hi with rfl | he
    · exact expand_repeat _ _ _
    · rw [expand_swap,ih he,expand_zero,neg_zero]

lemma minor_nodup {s : List ι} {l : List κ} (hne : minor A s l ≠ 0) : s.Nodup := by
  induction s generalizing l with
  | nil => simp
  | cons i s ih =>
    rw [minor] at hne
    apply List.nodup_cons.mpr
    refine ⟨fun hi => hne (congrFun (minor_repeat A i hi) l),?_⟩
    by_contra h
    have he : minor A s = (fun _ => 0) := by
      funext r
      exact Classical.byContradiction (fun hh => h (ih hh))
    rw [he,expand_zero] at hne
    exact hne rfl

lemma expand_sum (S : Finset ι) (A : ι → κ → K) (c : ι → K)
    (r : κ → K) (D : List κ → K) (l : List κ)
    (he : ∀ j ∈ l, (∑ i ∈ S, c i * A i j) = r j) :
    (∑ i ∈ S, c i * expand (A i) D l) = expand r D l := by
  induction l generalizing D with
  | nil => simp [expand]
  | cons j l ih =>
    rw [List.forall_mem_cons] at he
    simp only [expand,mul_sub,sum_sub_distrib]
    rw [ih (fun s => D (j::s)) he.2,← he.1,sum_mul]
    simp only [mul_assoc]

def unit (j : κ) (k : κ) : K := if k = j then 1 else 0

lemma expand_missing (j : κ) (D : List κ → K) {l : List κ} (h : j ∉ l) :
    expand (unit j) D l = 0 := by
  induction l generalizing D with
  | nil => rfl
  | cons i l ih =>
    have hai : i ≠ j := fun e => h (List.mem_cons.mpr (Or.inl e.symm))
    have hal : j ∉ l := fun he => h (List.mem_cons.mpr (Or.inr he))
    rw [expand,ih _ hal]
    simp [unit,hai]

/-- An independent square matrix has a nonvanishing full minor. Use the
coordinate indicators in the row span one at a time. -/
lemma nonzero_minor (h : RowsIndependent S T A) (hc : S.card = T.card)
    (l : List κ) (hnd : l.Nodup) (hl : ∀ j ∈ l, j ∈ T) :
    ∃ s : List ι, (∀ i ∈ s, i ∈ S) ∧ s.length = l.length ∧ minor A s l ≠ 0 := by
  induction l with
  | nil => exact ⟨[],by simp,rfl,one_ne_zero⟩
  | cons j l ih =>
    obtain ⟨hj,hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨s,hs,hsl,hne⟩ := ih hnd (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    obtain ⟨c,hc'⟩ := h.span hc (unit j)
    have he := expand_sum S A c (unit j) (minor A s) (j::l) (fun k hk => hc' k (hl k hk))
    simp only [expand] at he
    rw [expand_missing _ _ hj,sub_zero,
      show unit j j = (1:K) by simp [unit],one_mul] at he
    by_contra hz
    apply hne
    rw [← he]
    apply sum_eq_zero
    intro i hi
    have hi' : minor A (i::s) (j::l) = 0 := Classical.byContradiction (fun hn =>
      hz ⟨i::s,List.forall_mem_cons.mpr ⟨hi,hs⟩,by simp [hsl],hn⟩)
    exact mul_eq_zero_of_right _ hi'

/-- First coordinate cofactor and the remaining signed minors. -/
def cofactor (A : ι → κ → K) (s : List ι) (l : List κ) (j : κ) :=
  expand (unit j) (minor A s) l

lemma cofactor_kernel {s : List ι} (l : List κ) (hl : ∀ j ∈ l, j ∈ T)
    (i : ι) (hi : i ∈ s) :
    ∑ j ∈ T, A i j * cofactor A s l j = 0 := by
  have he := expand_sum T (fun j => unit j) (A i) (A i) (minor A s) l (by
    intro j hj
    rw [sum_eq_single_of_mem j (hl j hj)]
    · simp [unit]
    · intro k _ hkj
      simp [unit,Ne.symm hkj])
  exact he.trans (congrFun (minor_repeat A i hi) _)
end Minors

section Bounds
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- At a finite place take zero step cost. At an archimedean place the
step for n nonempty summands is the weighted logarithm of n. -/
def loss (step : ν → ℕ → R) (v : ν) : ℕ → R
  | 0 => 0
  | n+1 => step v (n+1) + loss step v n

structure Triangle (P : Places K R ν) (step : ν → ℕ → R) : Prop where
  bound : ∀ v, ∀ l : List K, ∀ u : R, l.sum ≠ 0 →
    (∀ x ∈ l, x ≠ 0 → P.log v x ≤ u) → P.log v l.sum ≤ step v l.length + u

def terms (r : κ → K) (D : List κ → K) : List κ → List K
  | [] => []
  | j::l => r j * D l :: (terms r (fun s => D (j::s)) l).map (fun x => -x)

lemma terms_sum (r : κ → K) (D : List κ → K) (l : List κ) :
    (terms r D l).sum = expand r D l := by
  have hn (u : List K) : (u.map (fun x => -x)).sum = -u.sum := by
    induction u with
    | nil => simp
    | cons i u ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  induction l generalizing D with
  | nil => rfl
  | cons j l ih => rw [terms,List.sum_cons,hn,ih,expand,sub_eq_add_neg]

lemma terms_length (r : κ → K) (D : List κ → K) (l : List κ) :
    (terms r D l).length = l.length := by
  induction l generalizing D with
  | nil => rfl
  | cons j l ih => simp [terms,ih]

variable {P : Places K R ν} {step : ν → ℕ → R}

lemma terms_bound (r : κ → K) (D : List κ → K) (l : List κ)
    (v : ν) (x : K) (hx : x ∈ terms r D l) (hne : x ≠ 0)
    (u b : R) (hr : ∀ j ∈ l, r j ≠ 0 → P.log v (r j) ≤ u)
    (hD : ∀ s : List κ, (∀ j ∈ s, j ∈ l) → s.length+1 = l.length →
      D s ≠ 0 → P.log v (D s) ≤ b) : P.log v x ≤ u + b := by
  induction l generalizing D x with
  | nil => simp [terms] at hx
  | cons j l ih =>
    rw [terms] at hx
    rcases List.mem_cons.mp hx with rfl|he
    · have h1 : r j ≠ 0 := fun e => hne (by rw [e,zero_mul])
      have h2 : D l ≠ 0 := fun e => hne (by rw [e,mul_zero])
      rw [P.mul v _ _ h1 h2]
      exact add_le_add (hr _ (List.mem_cons_self ..) h1)
        (hD _ (fun _ hk => List.mem_cons_of_mem _ hk) rfl h2)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
      rw [P.neg]
      apply ih _ y hy (neg_ne_zero.mp hne)
        (fun k hk => hr k (List.mem_cons_of_mem _ hk))
      intro s hs hsz
      apply hD
      · intro k hk
        rcases List.mem_cons.mp hk with rfl|h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hs _ h)
      · simp [hsz]

lemma minor_bound (tr : Triangle P step) (v : ν)
    (A : ι → κ → K) (w : ι → R) (s : List ι) (l : List κ) (hc : s.length = l.length)
    (hr : ∀ i ∈ s, ∀ j ∈ l, A i j ≠ 0 → P.log v (A i j) ≤ w i)
    (hne : minor A s l ≠ 0) :
    P.log v (minor A s l) ≤ loss step v s.length + (s.map w).sum := by
  induction s generalizing l with
  | nil => simp [minor,P.one,loss]
  | cons i s ih =>
    have hs : (terms (A i) (minor A s) l).sum ≠ 0 := by rw [terms_sum]; exact hne
    have h := tr.bound v _ (w i + (loss step v s.length + (s.map w).sum)) hs (by
      intro x hx hne'
      apply terms_bound _ _ _ _ _ hx hne' _ _ (hr i (List.mem_cons_self ..))
      intro u hu hsz hnu
      apply ih u (by simp only [List.length_cons] at hc; omega) _ hnu
      exact fun k hk j hj => hr k (List.mem_cons_of_mem _ hk) j (hu j hj))
    rw [terms_length,terms_sum,← hc,List.length_cons] at h
    rw [minor,List.map_cons,List.sum_cons,List.length_cons,loss]
    exact h.trans_eq (by ring)

/-- A signed cofactor is a single minor, with no additional triangle loss. -/
lemma single_term (D : List κ → K) (j : κ) {l : List κ} (hnd : l.Nodup)
    (hne : expand (unit j) D l ≠ 0) :
    ∃ t : List κ, (∀ k ∈ t, k ∈ l) ∧ t.length+1 = l.length ∧
      (expand (unit j) D l = D t ∨ expand (unit j) D l = -D t) := by
  induction l generalizing D with
  | nil => exact (hne rfl).elim
  | cons k l ih =>
    obtain ⟨hk,hnd⟩ := List.nodup_cons.mp hnd
    by_cases e : k = j
    · subst k
      refine ⟨l,fun _ hh => List.mem_cons_of_mem _ hh,rfl,Or.inl ?_⟩
      rw [expand,expand_missing _ _ hk]
      simp [unit]
    · have he : expand (unit j) D (k::l) = -expand (unit j) (fun s => D (k::s)) l := by
        rw [expand,show unit j k = (0:K) from ite_eq_right e,zero_mul,zero_sub]
      rw [he] at hne
      obtain ⟨t,ht,hlen,ht'⟩ := ih (fun s => D (k::s)) hnd (neg_ne_zero.mp hne)
      refine ⟨k::t,?_,by simp [hlen],?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ht _ h)
      · rw [he]
        rcases ht' with h|h
        · exact Or.inr (congrArg Neg.neg h)
        · exact Or.inl (by rw [h,neg_neg])

lemma cofactor_bound (tr : Triangle P step) (v : ν)
    (A : ι → κ → K) (w : ι → R) (s : List ι) (l : List κ) (hnd : l.Nodup)
    (hc : s.length+1 = l.length)
    (hr : ∀ i ∈ s, ∀ j ∈ l, A i j ≠ 0 → P.log v (A i j) ≤ w i)
    (j : κ) (hne : cofactor A s l j ≠ 0) :
    P.log v (cofactor A s l j) ≤ loss step v s.length + (s.map w).sum := by
  obtain ⟨t,ht,hlen,h⟩ := single_term (minor A s) j hnd hne
  have h' : minor A s t ≠ 0 := by
    intro e
    apply hne
    unfold cofactor
    rcases h with hm|hm <;> simp only [hm,e,neg_zero]
  have hle := minor_bound tr v A w s t (by omega)
    (fun i hi k hk => hr i hi k (ht k hk)) h'
  unfold cofactor
  rcases h with he|he
  · rw [he]; exact hle
  · rw [he,P.neg]; exact hle

/-- A vector of maximal minors bounds a nonzero element of the right kernel
simultaneously at every place. No bound on the inverse matrix is required. -/
theorem kernel_bound [DecidableEq κ] (tr : Triangle P step)
    {A : ι → κ → K} {S : Finset ι} {T : Finset κ}
    (j : κ) (hj : j ∈ T) (h : RowsIndependent S (T.erase j) A)
    (hc : T.card = S.card+1) (w : ν → ι → R)
    (hr : ∀ v, ∀ i ∈ S, ∀ k ∈ T, A i k ≠ 0 → P.log v (A i k) ≤ w v i) :
    ∃ c : κ → K, c j ≠ 0 ∧ (∀ i ∈ S, ∑ k ∈ T, A i k * c k = 0) ∧
      ∀ v, ∀ k, c k ≠ 0 → P.log v (c k) ≤ loss step v S.card + ∑ i ∈ S, w v i := by
  let l := (T.erase j).toList
  let u := j::l
  have hc' : S.card = (T.erase j).card := by rw [card_erase_of_mem hj,hc,Nat.add_sub_cancel]
  have hnd : l.Nodup := nodup_toList _
  have hm : j ∉ l := by simp [l]
  obtain ⟨s,hs,hsl,hne⟩ := nonzero_minor h hc' l hnd (fun _ hk => mem_toList.mp hk)
  have hns := minor_nodup hne
  have hlen : s.length = S.card := by rw [hsl, hc']; exact length_toList _
  have hset : s.toFinset = S := eq_of_subset_of_card_le
    (fun i hi => hs i (List.mem_toFinset.mp hi)) (by rw [List.toFinset_card_of_nodup hns,hlen])
  have hu : ∀ k ∈ u, k ∈ T := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk'
    · exact hj
    · exact mem_of_mem_erase (mem_toList.mp hk')
  refine ⟨cofactor A s u,?_,?_,?_⟩
  · unfold cofactor u
    rw [expand,expand_missing _ _ hm,sub_zero,show unit j j = (1:K) by simp [unit],one_mul]
    exact hne
  · intro i hi
    exact cofactor_kernel _ hu i (List.mem_toFinset.mp (hset.symm ▸ hi))
  · intro v k hk
    have hb := cofactor_bound tr v A (w v) s u (List.nodup_cons.mpr ⟨hm,hnd⟩)
      (by simp [u,hsl]) (fun i hi r hr' => hr v i (hs i hi) r (hu r hr')) k hk
    rw [← List.sum_toFinset _ hns,hset,hlen] at hb
    exact hb
end Bounds

section Matrix
variable {d : ℕ} {S : Finset ι} {X Y : ι → K × K}

def pair (D : ℕ) (a b : ℕ → K) (U : K × K) := (comb D a U,comb D b U)

def coeff (a b : ℕ → K) (j : Bool × ℕ) := if j.1 then b j.2 else a j.2

def row (D : ℕ) (U V : K × K) (j : Bool × ℕ) :=
  mono D j.2 U * (if j.1 then -V.1 else V.2)

lemma pivot_exists {a b : ℕ → K} (hs : Sylvester d (pair (d+1) a b)) :
    ∃ j ∈ columns d, coeff a b j ≠ 0 := by
  by_contra h
  have he (j : Bool × ℕ) (hj : j ∈ columns d) : coeff a b j = 0 :=
    Classical.byContradiction (fun ne => h ⟨j,hj,ne⟩)
  apply hs.nonzero (P := (1,0)) (by simp)
  apply Prod.ext
  · simp only [pair,comb]
    apply sum_eq_zero
    intro i hi
    have ha : a i = 0 := he (false,i) (mem_product.mpr ⟨by simp,hi⟩)
    rw [ha,zero_mul]
  · simp only [pair,comb]
    apply sum_eq_zero
    intro i hi
    have hb : b i = 0 := he (true,i) (mem_product.mpr ⟨by simp,hi⟩)
    rw [hb,zero_mul]

/-- Outputs need only represent the correct projective points. -/
lemma scaled_rows {a b : ℕ → K} (hs : Sylvester d (pair (d+1) a b))
    (hd : Distinct S X) (hy : ∀ i ∈ S, Y i ≠ (0,0))
    (hw : ∀ i ∈ S, wedge (Y i) (pair (d+1) a b (X i)) = 0) :
    ∃ u : ι → K, ∀ i ∈ S, u i ≠ 0 ∧ ∀ j,
      row (d+1) (X i) (Y i) j = u i * interpolationRow d a b (X i) j := by
  have he (i : ι) : ∃ c : K, i ∈ S → c ≠ 0 ∧ ∀ j,
      row (d+1) (X i) (Y i) j = c * interpolationRow d a b (X i) j := by
    by_cases hi : i ∈ S
    · obtain ⟨c,he₀,he₁⟩ := proportional (hs.nonzero (hd.1 i hi)) (hw i hi)
      refine ⟨c,fun _ => ⟨?_,?_⟩⟩
      · intro hc
        exact hy i hi (Prod.ext (by rw [he₀,hc,zero_mul]) (by rw [he₁,hc,zero_mul]))
      · rintro ⟨t,k⟩
        cases t <;> simp only [row,interpolationRow,Bool.false_eq_true,ite_true,ite_false,
          he₀,he₁,pair] <;> ring
    · exact ⟨0,fun h => (hi h).elim⟩
  exact ⟨_, fun i => Classical.choose_spec (he i)⟩

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Places K R ν} {step : ν → ℕ → R}

/-- The simultaneous bound is for one common multiple of the coefficients,
even when input and output representatives have been scaled independently. -/
theorem bounded_coefficients (tr : Triangle P step) {a b : ℕ → K}
    (hs : Sylvester d (pair (d+1) a b)) (hd : Distinct S X)
    (hc : S.card = 2*(d+1)+1) (hy : ∀ i ∈ S, Y i ≠ (0,0))
    (hw : ∀ i ∈ S, wedge (Y i) (pair (d+1) a b (X i)) = 0)
    (w : ν → ι → R)
    (hr : ∀ v, ∀ i ∈ S, ∀ k ∈ columns d, row (d+1) (X i) (Y i) k ≠ 0 →
      P.log v (row (d+1) (X i) (Y i) k) ≤ w v i) :
    ∃ r : K, r ≠ 0 ∧ ∀ v, ∀ k ∈ columns d, r * coeff a b k ≠ 0 →
      P.log v (r * coeff a b k) ≤ loss step v S.card + ∑ i ∈ S, w v i := by
  obtain ⟨j,hj,hj'⟩ := pivot_exists hs
  obtain ⟨u,hu⟩ := scaled_rows hs hd hy hw
  let A := fun i => row (d+1) (X i) (Y i)
  have hA : RowsIndependent S ((columns d).erase j) A := by
    intro c hz i hi
    have he : ∀ k ∈ (columns d).erase j,
        ∑ i ∈ S, c i * u i * interpolationRow d a b (X i) k = 0 := by
      intro k hk
      rw [← hz k hk]
      apply sum_congr rfl
      intro m hm
      rw [mul_assoc,← (hu m hm).2]
    have hz' := interpolation_rank a b hs hd hc j hj hj' (fun i => c i * u i) he i hi
    exact (mul_eq_zero.mp hz').resolve_right (hu i hi).1
  have hcard : (columns d).card = S.card+1 := by
    rw [columns,card_product,card_range,show ({false,true} : Finset Bool).card = 2 by simp]
    omega
  obtain ⟨c,hcj,hcz,hcb⟩ := kernel_bound tr j hj hA hcard w hr
  have he (i : ι) (hi : i ∈ S) :
      ∑ k ∈ columns d, c k * interpolationRow d a b (X i) k = 0 := by
    apply mul_left_cancel₀ (hu i hi).1
    rw [mul_zero,← hcz i hi,mul_sum]
    apply sum_congr rfl
    intro k _
    unfold A
    rw [(hu i hi).2]
    ring
  obtain ⟨r,hc'⟩ := interpolation_coefficients a b (fun i => c (false,i))
    (fun i => c (true,i)) hs hd hc
    (fun i hi => (interpolationRow_sum d a b (X i) c).symm.trans (he i hi))
  have hrc (k : Bool × ℕ) (hk : k ∈ columns d) : c k = r * coeff a b k := by
    obtain ⟨f,i⟩ := k
    have h := hc' i (mem_product.mp hk).2
    cases f
    · exact h.1
    · exact h.2
  refine ⟨r,fun h => hcj (by rw [hrc j hj,h,zero_mul]),?_⟩
  intro v k hk
  rw [← hrc k hk]
  exact hcb v k
end Matrix

section Weights
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Places K R ν} {T : Finset ι} {X : ι → K × K} {x y z p : ι}

/-- The chart uses (1,0) at infinity and (u,1) elsewhere. -/
def normalized (X : ι → K × K) (x y z p : ι) : K × K :=
  if (coords X x y z p).2 = 0 then (1,0) else (ratio X x y z p,1)

lemma normalized_ne (X : ι → K × K) (x y z p : ι) : normalized X x y z p ≠ (0,0) := by
  unfold normalized
  split <;> simp

lemma normalized_scale (X : ι → K × K) (x y z p : ι) :
    ∃ c : K, (coords X x y z p).1 = c*(normalized X x y z p).1 ∧
      (coords X x y z p).2 = c*(normalized X x y z p).2 := by
  by_cases h : (coords X x y z p).2 = 0
  · exact ⟨(coords X x y z p).1, by simp [normalized,h]⟩
  · exact ⟨(coords X x y z p).2, by simp [normalized,h,ratio,mul_div_cancel₀ _ h]⟩

lemma normalized_distinct (hd : Distinct T X) (hv : Valid T x y z) :
    Distinct T (normalized X x y z) := by
  refine ⟨fun i _ => normalized_ne X x y z i, fun i hi j hj hij hz => ?_⟩
  obtain ⟨a,ha,ha'⟩ := normalized_scale X x y z i
  obtain ⟨b,hb,hb'⟩ := normalized_scale X x y z j
  apply (coords_distinct hd hv).2 i hi j hj hij
  calc
    _ = a*b*wedge (normalized X x y z i) (normalized X x y z j) := by
      unfold wedge
      rw [ha,hb,ha',hb']
      ring
    _ = 0 := by rw [hz,mul_zero]

def weight (P : Places K R ν) (X : ι → K × K) (x y z : ι) (v : ν) (p : ι) :=
  max 0 (P.log v (ratio X x y z p))

lemma normalized_logs (hz : ∀ v, P.log v 0 = 0)
    (X : ι → K × K) (x y z : ι) (v : ν) (p : ι) :
    P.log v (normalized X x y z p).1 ≤ weight P X x y z v p ∧
      P.log v (normalized X x y z p).2 ≤ weight P X x y z v p := by
  unfold normalized weight
  split
  · simp only [P.one,hz]
    exact ⟨le_max_left _ _,le_max_left _ _⟩
  · exact ⟨le_max_right _ _,(P.one v).le.trans (le_max_left _ _)⟩

lemma log_power (P : Places K R ν) (v : ν) (c : K) (i : ℕ) (h : c^i ≠ 0) :
    P.log v (c^i) = (i:R)*P.log v c := by
  induction i with
  | zero => simp [P.one]
  | succ i ih =>
    rw [pow_succ] at h
    have h₁ : c^i ≠ 0 := fun e => h (by rw [e,zero_mul])
    have h₂ : c ≠ 0 := fun e => h (mul_eq_zero_of_right _ e)
    rw [pow_succ,P.mul v _ _ h₁ h₂,ih h₁,Nat.cast_succ,add_mul,one_mul]

lemma row_bound (P : Places K R ν) (v : ν) {D : ℕ}
    (U V : K × K) (u b : R)
    (hu : P.log v U.1 ≤ u ∧ P.log v U.2 ≤ u)
    (hb : P.log v V.1 ≤ b ∧ P.log v V.2 ≤ b)
    (k : Bool × ℕ) (hk : k.2 ≤ D) (hne : row D U V k ≠ 0) :
    P.log v (row D U V k) ≤ (D:R)*u + b := by
  let r := if k.1 then -V.1 else V.2
  change U.1^k.2 * U.2^(D-k.2) * r ≠ 0 at hne
  have ha : U.1^k.2 * U.2^(D-k.2) ≠ 0 := fun e => hne (by rw [e,zero_mul])
  have hr : r ≠ 0 := fun e => hne (by rw [e,mul_zero])
  have hx : U.1^k.2 ≠ 0 := fun e => ha (by rw [e,zero_mul])
  have hy : U.2^(D-k.2) ≠ 0 := fun e => ha (by rw [e,mul_zero])
  change P.log v (U.1^k.2 * U.2^(D-k.2) * r) ≤ _
  rw [P.mul v _ _ ha hr,P.mul v _ _ hx hy,log_power _ _ _ _ hx,log_power _ _ _ _ hy]
  apply add_le_add
  · apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg _)))
    rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le hk]
  · unfold r
    split
    · rw [P.neg]; exact hb.1
    · exact hb.2

lemma weight_sum (hd : Distinct T X) (hv : Valid T x y z)
    (hz : ∀ v, P.log v 0 = 0)
    (hb : ∀ p ∈ T, Off x y z p → ∑ v ∈ P.V, P.log v (ratio X x y z p) = 0)
    (hp : p ∈ T) :
    ∑ v ∈ P.V, weight P X x y z v p = P.h2 (ratio X x y z p) / 2 := by
  have hbal : ∑ v ∈ P.V, P.log v (ratio X x y z p) = 0 := by
    by_cases hpx : p = x
    · subst p; simp [ratio_zero,hz]
    by_cases hpy : p = y
    · subst p; simp [ratio,pole,hz]
    by_cases hpz : p = z
    · subst p; simp [ratio_one hd hv,P.one]
    exact hb p hp ⟨hpx,hpy,hpz⟩
  have hmax (u : R) : max 0 u * 2 = |u| + u := by
    rcases le_total 0 u with h|h
    · rw [max_eq_right h,abs_of_nonneg h]; ring
    · rw [max_eq_left h,abs_of_nonpos h]; ring
  apply (eq_div_iff (by norm_num : (2:R) ≠ 0)).mpr
  simp only [sum_mul,weight,hmax,sum_add_distrib,hbal,add_zero,Places.h2]
end Weights

section Coordinates
/-- Invertible changes of projective coordinates. -/
structure Change (K : Type*) [Field K] where
  a : K
  b : K
  c : K
  e : K
  nz : a*e - b*c ≠ 0

namespace Change
variable (M : Change K)

def act (P : K × K) : K × K := (M.a*P.1+M.b*P.2,M.c*P.1+M.e*P.2)
def det := M.a*M.e - M.b*M.c
def back (P : K × K) : K × K :=
  ((M.e*M.det⁻¹)*P.1+(-M.b*M.det⁻¹)*P.2,(-M.c*M.det⁻¹)*P.1+(M.a*M.det⁻¹)*P.2)
def conjugate (F : K × K → K × K) (P : K × K) := M.act (F (M.back P))

lemma back_act (P : K × K) : M.back (M.act P) = P := by
  have h : M.det * M.det⁻¹ = 1 := mul_inv_cancel₀ M.nz
  apply Prod.ext
  · calc
      _ = (M.det*M.det⁻¹)*P.1 := by simp only [back,act,det]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = (M.det*M.det⁻¹)*P.2 := by simp only [back,act,det]; ring
      _ = _ := by rw [h,one_mul]

lemma act_back (P : K × K) : M.act (M.back P) = P := by
  have h : M.det * M.det⁻¹ = 1 := mul_inv_cancel₀ M.nz
  apply Prod.ext
  · calc
      _ = (M.det*M.det⁻¹)*P.1 := by simp only [back,act,det]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = (M.det*M.det⁻¹)*P.2 := by simp only [back,act,det]; ring
      _ = _ := by rw [h,one_mul]

lemma wedge_act (P Q : K × K) : wedge (M.act P) (M.act Q) = M.det * wedge P Q := by
  unfold wedge
  simp only [act,det]
  ring

lemma comp_act {n : ℕ} {f : K × K → K} (h : Form n f) : Form n (fun P => f (M.act P)) := by
  simpa only [Nat.one_mul] using h.comp (F := M.act)
    (Form.linear M.a M.b) (Form.linear M.c M.e)

lemma comp_back {n : ℕ} {f : K × K → K} (h : Form n f) : Form n (fun P => f (M.back P)) := by
  simpa only [Nat.one_mul] using h.comp (F := M.back)
    (Form.linear (M.e*M.det⁻¹) (-M.b*M.det⁻¹)) (Form.linear (-M.c*M.det⁻¹) (M.a*M.det⁻¹))

lemma conjugate_forms {n : ℕ} {F : K × K → K × K}
    (hf : Form n (fun P => (F P).1)) (hg : Form n (fun P => (F P).2)) :
    Form n (fun P => (M.conjugate F P).1) ∧ Form n (fun P => (M.conjugate F P).2) :=
  ⟨((M.comp_back hf).scale M.a).add ((M.comp_back hg).scale M.b),
   ((M.comp_back hf).scale M.c).add ((M.comp_back hg).scale M.e)⟩

theorem sylvester {d : ℕ} {F : K × K → K × K} (hs : Sylvester d F) :
    Sylvester d (M.conjugate F) := by
  intro f hf
  obtain ⟨g,h,hg,hh,he⟩ := hs _ (M.comp_act hf)
  refine ⟨_,_, ((M.comp_back hg).scale (M.e*M.det⁻¹)).add
    ((M.comp_back hh).scale (-M.c*M.det⁻¹)),
    ((M.comp_back hg).scale (-M.b*M.det⁻¹)).add
    ((M.comp_back hh).scale (M.a*M.det⁻¹)),fun P => ?_⟩
  have e := he (M.back P)
  rw [act_back] at e
  rw [e]
  have e₁ : F (M.back P) = M.back (M.conjugate F P) := (M.back_act _).symm
  rw [e₁]
  simp only [back]
  ring

lemma conjugate_coefficients {n : ℕ} {F : K × K → K × K}
    (hf : Form n (fun P => (F P).1)) (hg : Form n (fun P => (F P).2)) :
    ∃ a b, pair n a b = M.conjugate F := by
  obtain ⟨h₀,h₁⟩ := M.conjugate_forms hf hg
  obtain ⟨a,ha⟩ := mono_span h₀
  obtain ⟨b,hb⟩ := mono_span h₁
  refine ⟨a,b,funext fun P => Prod.ext ?_ ?_⟩
  · simpa only [pair,comb,mul_comm] using (ha P).symm
  · simpa only [pair,comb,mul_comm] using (hb P).symm
end Change

lemma form_homogeneous {n : ℕ} {f : K × K → K} (h : Form n f) (u : K)
    (Q P : K × K) (h₀ : Q.1 = u*P.1) (h₁ : Q.2 = u*P.2) :
    f Q = u^n * f P := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c,hc⟩ := h
    rw [hc,hc,pow_zero,one_mul]
  | succ n ih =>
    obtain ⟨g,r,hg,hr,he⟩ := h
    rw [he,he,h₀,h₁,ih hg,ih hr,pow_succ]
    ring

variable {T : Finset ι} {X : ι → K × K} {x y z : ι}

def anchorChange (hd : Distinct T X) (hv : Valid T x y z) : Change K where
  a := - (X x).2 * wedge (X y) (X z)
  b := (X x).1 * wedge (X y) (X z)
  c := - (X y).2 * wedge (X x) (X z)
  e := (X y).1 * wedge (X x) (X z)
  nz := by
    obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := hv
    have ne := mul_ne_zero (mul_ne_zero (hd.2 x hx y hy hxy)
      (hd.2 y hy z hz hyz)) (hd.2 x hx z hz hxz)
    convert ne using 1
    unfold wedge
    ring

lemma anchor_act (hd : Distinct T X) (hv : Valid T x y z) (p : ι) :
    (anchorChange hd hv).act (X p) = coords X x y z p := by
  apply Prod.ext <;> simp only [anchorChange,Change.act,coords,wedge] <;> ring

lemma normalized_agrees {F : K × K → K × K} {D : ℕ}
    (hf : Form D (fun P => (F P).1)) (hg : Form D (fun P => (F P).2))
    (hd : Distinct T X) (hv : Valid T x y z)
    {p q : ι} (hp : p ∈ T) (hq : q ∈ T) (he : wedge (X q) (F (X p)) = 0) :
    wedge (normalized X x y z q)
      ((anchorChange hd hv).conjugate F (normalized X x y z p)) = 0 := by
  let M := anchorChange hd hv
  have h := M.conjugate_forms hf hg
  have hw : wedge (coords X x y z q) (M.conjugate F (coords X x y z p)) = 0 := by
    rw [← anchor_act hd hv,← anchor_act hd hv]
    change wedge (M.act (X q)) (M.act (F (M.back (M.act (X p))))) = 0
    rw [M.back_act,M.wedge_act,he,mul_zero]
  obtain ⟨a,ha,ha'⟩ := normalized_scale X x y z p
  obtain ⟨b,hb,hb'⟩ := normalized_scale X x y z q
  have hna : a ≠ 0 := fun e => (coords_distinct hd hv).1 p hp
    (Prod.ext (by rw [ha,e,zero_mul]) (by rw [ha',e,zero_mul]))
  have hnb : b ≠ 0 := fun e => (coords_distinct hd hv).1 q hq
    (Prod.ext (by rw [hb,e,zero_mul]) (by rw [hb',e,zero_mul]))
  have hu := form_homogeneous h.1 a _ _ ha ha'
  have hv' := form_homogeneous h.2 a _ _ ha ha'
  apply mul_left_cancel₀ (mul_ne_zero hnb (pow_ne_zero D hna))
  rw [mul_zero, ← hw]
  change b*a^D * wedge _ (M.conjugate F _) = _
  unfold wedge
  rw [hu,hv',hb,hb']
  ring
end Coordinates

section Height
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The lower bound for a minimizing frame. We may omit places outside V
when every nonzero coefficient of this lift has nonpositive log there.
A choice of a maximizing nonzero coefficient at each retained place gives
the witness j. -/
def Minimal (P : Places K R ν) (F : K × K → K × K) (D : ℕ) (H : R) : Prop :=
  ∀ M : Change K, ∀ a b, pair D a b = M.conjugate F →
    ∀ r : K, r ≠ 0 →
      (∀ v ∉ P.V, ∀ k ∈ columns (D-1), r * coeff a b k ≠ 0 → P.log v (r * coeff a b k) ≤ 0) →
      ∃ j : ν → Bool × ℕ, (∀ v ∈ P.V, j v ∈ columns (D-1) ∧ r * coeff a b (j v) ≠ 0) ∧
        H - 1 ≤ ∑ v ∈ P.V, P.log v (r * coeff a b (j v))

/-- Arithmetic data needed for interpolation. The sum of the step costs
up to 2D+1 is bounded by J, normally log((2D+1)!). All archimedean
places and the supports of the finitely many frame coordinates belong to V. -/
structure Data (P : Places K R ν) (T : Finset ι) (X : ι → K × K)
    (F : K × K → K × K) (D : ℕ) (H J : R) where
  step : ν → ℕ → R
  triangle : Triangle P step
  factorial : ∑ v ∈ P.V, loss step v (2*D+1) ≤ J
  outside : ∀ v ∉ P.V, loss step v (2*D+1) = 0
  support : ∀ x y z, Valid T x y z → ∀ p ∈ T, ∀ v ∉ P.V,
    P.log v (ratio X x y z p) ≤ 0
  minimal : Minimal P F D H

variable {P : Places K R ν} {S T : Finset ι} {X : ι → K × K} {F : K × K → K × K}
    {D : ℕ} {H J : R} {f : ι → ι}

/-- Interpolation height inequality for every triple and every sample of
2D+1 inputs. One triple may send an input or an output to infinity. -/
theorem height (W : Data P T X F D H J) (hD : 1 ≤ D)
    (hd : Distinct T X) (hS : S ⊆ T) (hT : ∀ p ∈ S, f p ∈ T)
    (hf : Form D (fun Q => (F Q).1)) (hg : Form D (fun Q => (F Q).2))
    (hs : Sylvester (D-1) F) (he : ∀ p ∈ S, wedge (X (f p)) (F (X p)) = 0)
    (hz : ∀ v, P.log v 0 = 0)
    (hb : ∀ x y z, Valid T x y z → ∀ p ∈ T, Off x y z p →
      ∑ v ∈ P.V, P.log v (ratio X x y z p) = 0)
    (x y z : ι) (hv : Valid T x y z) (I : Finset ι) (hi : I ⊆ S) (hc : I.card = 2*D+1) :
    H - 1 ≤ J + ∑ p ∈ I, ((D:R) * (P.h2 (ratio X x y z p) / 2) +
      P.h2 (ratio X x y z (f p)) / 2) := by
  cases D with
  | zero => omega
  | succ d =>
    let M := anchorChange hd hv
    obtain ⟨a,b,hpair⟩ := M.conjugate_coefficients hf hg
    have hsy : Sylvester d (pair (d+1) a b) := by
      rw [hpair]
      exact M.sylvester hs
    let U := normalized X x y z
    let Y := fun i => U (f i)
    have hu : Distinct I U := (normalized_distinct hd hv).mono (hi.trans hS)
    have hy : ∀ i ∈ I, Y i ≠ (0,0) := fun i _ => normalized_ne X x y z (f i)
    have hw : ∀ i ∈ I, wedge (Y i) (pair (d+1) a b (U i)) = 0 := by
      intro i h
      rw [hpair]
      exact normalized_agrees hf hg hd hv (hS (hi h)) (hT i (hi h)) (he i (hi h))
    let w := fun v i => (↑(d+1) : R) * weight P X x y z v i + weight P X x y z v (f i)
    have hr : ∀ v, ∀ i ∈ I, ∀ k ∈ columns d, row (d+1) (U i) (Y i) k ≠ 0 →
        P.log v (row (d+1) (U i) (Y i) k) ≤ w v i := by
      intro v i _ k hk
      exact row_bound P v (U i) (Y i) _ _ (normalized_logs hz X x y z v i)
        (normalized_logs hz X x y z v (f i)) (D := d+1) k
        (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hk).2))
    obtain ⟨r,hne,hrb⟩ := bounded_coefficients W.triangle hsy hu hc hy hw w hr
    have hout (v) (hV : v ∉ P.V) (k) (hk : k ∈ columns d) (hn : r * coeff a b k ≠ 0) :
        P.log v (r * coeff a b k) ≤ 0 := by
      apply (hrb v k hk hn).trans
      rw [hc,W.outside v hV,zero_add]
      apply le_of_eq
      apply sum_eq_zero
      intro i h
      unfold w weight
      rw [max_eq_left (W.support x y z hv i (hS (hi h)) v hV),
        max_eq_left (W.support x y z hv (f i) (hT i (hi h)) v hV),mul_zero,add_zero]
    obtain ⟨j,hj,hlo⟩ := W.minimal M a b hpair r hne hout
    apply hlo.trans
    apply le_trans (sum_le_sum (s := P.V) (fun v hV => hrb v (j v) (hj v hV).1 (hj v hV).2))
    rw [sum_add_distrib,hc,sum_comm (s := P.V) (t := I)]
    apply add_le_add W.factorial
    apply le_of_eq
    apply sum_congr rfl
    intro p hp
    unfold w
    rw [sum_add_distrib,← mul_sum,weight_sum hd hv hz (hb x y z hv) (hS (hi hp)),
      weight_sum hd hv hz (hb x y z hv) (hT p (hi hp))]

/-- A scalar has finite logarithmic support and obeys the product formula. -/
def ProductFormula (P : Places K R ν) : Prop :=
  ∀ r : K, r ≠ 0 → ∃ U : Finset ν, (∀ v ∉ U, P.log v r = 0) ∧
    ∑ v ∈ U, P.log v r = 0

/-- The conjugate coefficient height is at least H−1. The finite set W
contains the support of the coefficients, before any common rescaling. -/
def MinimumHeight (P : Places K R ν) (F : K × K → K × K) (D : ℕ) (H : R) : Prop :=
  ∀ M : Change K, ∀ a b, pair D a b = M.conjugate F →
    ∃ (W : Finset ν) (j : ν → Bool × ℕ),
      (∀ v, j v ∈ columns (D-1) ∧ coeff a b (j v) ≠ 0) ∧
      (∀ v ∉ W, P.log v (coeff a b (j v)) = 0) ∧
      H - 1 ≤ ∑ v ∈ W, P.log v (coeff a b (j v))

/-- The common multiple in Cramer's rule disappears by the product
formula. Its support need not be contained in the original set P.V. -/
theorem minimal_of_product (prod : ProductFormula P) (hmin : MinimumHeight P F D H) :
    Minimal P F D H := by
  intro M a b hab r hr hout
  obtain ⟨W,j,hj,hout',hs⟩ := hmin M a b hab
  obtain ⟨U,hu,hprod⟩ := prod r hr
  let L := P.V ∪ (U ∪ W)
  have hv : P.V ⊆ L := subset_union_left
  have huL : U ⊆ L := subset_union_left.trans subset_union_right
  have hwL : W ⊆ L := subset_union_right.trans subset_union_right
  have hj' (v : ν) : r * coeff a b (j v) ≠ 0 := mul_ne_zero hr (hj v).2
  refine ⟨j,fun v _ => ⟨(hj v).1,hj' v⟩,hs.trans ?_⟩
  calc
    _ = ∑ v ∈ L, P.log v (coeff a b (j v)) := sum_subset hwL (fun v _ => hout' v)
    _ = ∑ v ∈ L, P.log v (r * coeff a b (j v)) := by
      have hz : ∑ v ∈ L, P.log v r = 0 :=
        (sum_subset huL (fun v _ => hu v)).symm.trans hprod
      have he (v : ν) := P.mul v _ _ hr (hj v).2
      simp only [he,sum_add_distrib,hz,zero_add]
    _ ≤ _ := sum_le_sum_of_subset_of_nonpos hv
      (fun v _ hn => hout v hn _ (hj v).1 (hj' v))

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Logarithmic losses in dimension n add up to the weighted log of n!. -/
lemma log_factorial (w : ν → R) (logN : ℕ → R) (h₁ : logN 1 = 0)
    (hmul : ∀ i j, 0 < i → 0 < j → logN (i*j) = logN i + logN j) (v : ν) (n : ℕ) :
    loss (fun t i => w t * logN i) v n = w v * logN n.factorial := by
  induction n with
  | zero => simp [loss,h₁]
  | succ n ih =>
    rw [loss,ih,Nat.factorial_succ,hmul _ _ (Nat.succ_pos _) (Nat.factorial_pos n),mul_add]

/-- Standard arithmetic input. Here w vanishes at finite places and
the archimedean weights sum to one. -/
def Data.of_standard (w : ν → R) (logN : ℕ → R) (h₁ : logN 1 = 0)
    (hmul : ∀ i j, 0 < i → 0 < j → logN (i*j) = logN i + logN j)
    (tr : Triangle P (fun v n => w v * logN n))
    (hsum : ∑ v ∈ P.V, w v = 1) (hout : ∀ v ∉ P.V, w v = 0)
    (supp : ∀ x y z, Valid T x y z → ∀ p ∈ T, ∀ v ∉ P.V,
      P.log v (ratio X x y z p) ≤ 0)
    (prod : ProductFormula P) (hmin : MinimumHeight P F D H) :
    Data P T X F D H (logN (2*D+1).factorial) where
  step v n := w v * logN n
  triangle := tr
  factorial := by
    simp only [log_factorial w logN h₁ hmul,← sum_mul,hsum,one_mul,le_refl]
  outside v hv := by rw [log_factorial w logN h₁ hmul,hout v hv,zero_mul]
  support := supp
  minimal := minimal_of_product prod hmin

end Height
end
end Morton.Interpolation

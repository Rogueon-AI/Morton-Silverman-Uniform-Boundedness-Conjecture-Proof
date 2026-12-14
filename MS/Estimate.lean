import MS.Canonical
import MS.Local
import MS.Arch
import MS.Projective

/-!
# The one-step height estimate

The determinant of the Sylvester map controls the lower bound. Replace
the row for X^(2d−1) or Y^(2d−1) by the row obtained by evaluating the
homogeneous monomials. By alternation the resulting determinant is the
original determinant times that monomial. This gives both the adjugate
identity and the local bound with a single factorial loss.
-/
namespace Morton.OneStep
open Finset MortBasis Interpolation
noncomputable section
open scoped Classical

variable {K R ν α ι κ : Type*} [Field K]

section Replace

lemma expand_combination (r : κ → K) (D : ι → List κ → K) (c : ι → K)
    (S : Finset ι) (l : List κ) :
    expand r (fun t => ∑ i ∈ S, c i * D i t) l =
      ∑ i ∈ S, c i * expand r (D i) l := by
  induction l generalizing D with
  | nil => simp [expand]
  | cons j l ih =>
    simp only [expand,mul_sub,sum_sub_distrib]
    rw [ih (fun i t => D i (j::t)),mul_sum]
    apply congrArg (· - _)
    apply sum_congr rfl
    intro i _
    ring

lemma rows_congr {A B : ι → κ → K} (s : List ι)
    (h : ∀ i ∈ s, B i = A i) : minor B s = minor A s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.forall_mem_cons] at h
    funext l
    rw [minor,minor,h.1,ih h.2]

lemma splice {A B : ι → κ → K} {k : ι}
    (S : Finset ι) (c : ι → K) (p q : List ι) (l : List κ)
    (hk : B k = fun j => ∑ i ∈ S, c i * A i j)
    (hp : ∀ i ∈ p, B i = A i) (hq : ∀ i ∈ q, B i = A i) :
    minor B (p ++ k::q) l = ∑ i ∈ S, c i * minor A (p ++ i::q) l := by
  induction p generalizing l with
  | nil =>
    simp only [List.nil_append,minor,hk,rows_congr q hq]
    exact (expand_sum S A c _ _ l (fun _ _ => rfl)).symm
  | cons j p ih =>
    rw [List.forall_mem_cons] at hp
    have he : minor B (p ++ k::q) =
        (fun t => ∑ i ∈ S, c i * minor A (p ++ i::q) t) := funext fun t => ih t hp.2
    simp only [List.cons_append,minor,hp.1,he]
    exact expand_combination _ (fun i => minor A (p ++ i::q)) _ _ _

/-- Replacing a row with a linear combination of rows multiplies the
determinant by the coefficient at the replaced row. -/
theorem row_replacement [DecidableEq ι] {A B : ι → κ → K}
    {S : Finset ι} {s : List ι} (hnd : s.Nodup) (hs : s.toFinset = S)
    (l : List κ) (k : ι) (hk : k ∈ S) (c : ι → K)
    (he : B k = fun j => ∑ i ∈ S, c i * A i j)
    (hother : ∀ i, i ≠ k → B i = A i) :
    minor B s l = c k * minor A s l := by
  have hm : k ∈ s := List.mem_toFinset.mp (hs.symm ▸ hk)
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨_,hnd',hsep⟩ := List.nodup_append.mp hnd
  have hp (i) (hi : i ∈ p) : B i = A i := hother i (hsep i hi k (List.mem_cons_self ..))
  have hq (i) (hi : i ∈ q) : B i = A i := hother i (fun e => hnd'.notMem (e ▸ hi))
  rw [splice S c p q l he hp hq,sum_eq_single_of_mem k hk]
  intro i hi hik
  have hz : minor A (p ++ i::q) l = 0 := by
    by_contra hn
    have nd := minor_nodup hn
    have hmem : i ∈ p ++ k::q := List.mem_toFinset.mp (hs.symm ▸ hi)
    rcases List.mem_append.mp hmem with h|h
    · exact (List.nodup_append.mp nd).2.2 i h i (List.mem_cons_self ..) rfl
    · exact nd.of_append_right.notMem ((List.mem_cons.mp h).resolve_left hik)
  rw [hz,mul_zero]
end Replace

section SylvesterMatrix
variable {d : ℕ} {a b : ℕ → K}

/-- Columns represent F₀ or F₁ times a monomial of degree d−1. -/
def slots (d : ℕ) := ({false,true} : Finset Bool) ×ˢ range d

@[simp] lemma slots_card (d : ℕ) : (slots d).card = 2*d := by
  rw [slots,card_product,card_range,show ({false,true} : Finset Bool).card = 2 by simp]

def block (a b : ℕ → K) (t : Bool) := if t then b else a

def matrix (d : ℕ) (a b : ℕ → K) (i : ℕ) (j : Bool × ℕ) : K :=
  if j.2 ≤ i ∧ i-j.2 ≤ d then block a b j.1 (i-j.2) else 0

/-- Shift the coefficients by the monomial in a column. -/
lemma column_eval (d : ℕ) (a b : ℕ → K) (j : Bool × ℕ) (hj : j ∈ slots d)
    (U : K × K) :
    (∑ i ∈ range (2*d), mono (2*d-1) i U * matrix d a b i j) =
      comb d (block a b j.1) U * mono (d-1) j.2 U := by
  have hj' := mem_range.mp (mem_product.mp hj).2
  let A := (range (2*d)).filter fun i => j.2 ≤ i ∧ i-j.2 ≤ d
  have he : (∑ i ∈ range (2*d), mono (2*d-1) i U * matrix d a b i j) =
      ∑ i ∈ A, mono (2*d-1) i U * block a b j.1 (i-j.2) := by
    rw [show A = _ from rfl,sum_filter]
    apply sum_congr rfl
    intro i _
    unfold matrix
    split <;> simp
  rw [he,comb,sum_mul]
  symm
  apply sum_bij (fun i _ => j.2+i)
  · intro i hi
    have h := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro i hi k hk h
    exact Nat.add_left_cancel h
  · intro i hi
    obtain ⟨_,hi'⟩ := mem_filter.mp hi
    exact ⟨i-j.2,mem_range.mpr (by omega),Nat.add_sub_of_le hi'.1⟩
  · intro i hi
    have h := mem_range.mp hi
    have hn : 2*d-1-(j.2+i) = (d-i)+(d-1-j.2) := by omega
    simp only [mono,hn,pow_add,Nat.add_sub_cancel_left]
    ring

lemma rhs_eval (hd : 1 ≤ d) (a b u v : ℕ → K) (U : K × K) :
    (∑ j ∈ slots d, coeff u v j *
      (comb d (block a b j.1) U * mono (d-1) j.2 U)) =
    comb d a U * comb (d-1) u U + comb d b U * comb (d-1) v U := by
  rw [slots,sum_product,sum_insert (by simp),sum_singleton]
  simp only [coeff,block,ite_true,Bool.false_eq_true,ite_false]
  simp only [comb,Nat.sub_add_cancel hd]
  rw [mul_sum,mul_sum]
  apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro i _ <;> ring

lemma affine_distinct [CharZero K] (n : ℕ) :
    Distinct (range n) (fun i => ((i:K),1)) := by
  refine ⟨fun i _ => by simp,fun i _ j _ hij => ?_⟩
  simp only [wedge,mul_one,one_mul]
  exact sub_ne_zero.mpr (Nat.cast_injective (R := K) |>.ne hij)

/-- Surjectivity on binary forms gives coefficient vectors producing
each coordinate indicator of the output. -/
lemma sylvester_indicators [CharZero K] (hd : 1 ≤ d)
    (hs : Sylvester (d-1) (pair d a b)) (k : ℕ) (hk : k ∈ range (2*d)) :
    ∃ c : Bool × ℕ → K, ∀ i ∈ range (2*d),
      (∑ j ∈ slots d, c j * matrix d a b i j) = if i = k then 1 else 0 := by
  have hkm := mem_range.mp hk
  have hm : Form (d-1+1+(d-1)) (mono (2*d-1) k : K × K → K) := by
    rw [show d-1+1+(d-1) = 2*d-1 by omega]
    exact mono_form (by omega)
  obtain ⟨g,h,hg,hh,he⟩ := hs _ hm
  obtain ⟨u,hu⟩ := mono_span hg
  obtain ⟨v,hv⟩ := mono_span hh
  let c := coeff u v
  let q := fun i => (∑ j ∈ slots d, c j * matrix d a b i j) -
      (if i = k then 1 else 0)
  have hz (U : K × K) : comb (2*d-1) q U = 0 := by
    have hgu : comb (d-1) u U = g U := by simpa only [comb,mul_comm] using (hu U).symm
    have hhv : comb (d-1) v U = h U := by simpa only [comb,mul_comm] using (hv U).symm
    unfold comb q
    rw [show 2*d-1+1 = 2*d by omega]
    simp only [sub_mul,sum_sub_distrib,sum_mul]
    rw [sum_comm]
    have hδ : (∑ i ∈ range (2*d), (if i = k then (1:K) else 0) * mono (2*d-1) i U) =
        mono (2*d-1) k U := by
      rw [sum_eq_single_of_mem k hk]
      · simp
      · intro i _ hik
        simp [hik]
    rw [hδ]
    apply sub_eq_zero.mpr
    calc
      _ = ∑ j ∈ slots d, c j * (comb d (block a b j.1) U * mono (d-1) j.2 U) := by
        apply sum_congr rfl
        intro j hj
        rw [← column_eval d a b j hj,mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [show c = coeff u v from rfl,rhs_eval hd,hgu,hhv]; exact (he U).symm
  refine ⟨c,fun i hi => sub_eq_zero.mp ?_⟩
  exact comb_unique (d := 2*d-1) (affine_distinct (K := K) (2*d))
    (by rw [card_range]; omega) q hz i (mem_range.mpr (by have := mem_range.mp hi; omega))

theorem sylvester_independent [CharZero K] (hd : 1 ≤ d)
    (hs : Sylvester (d-1) (pair d a b)) :
    RowsIndependent (range (2*d)) (slots d) (matrix d a b) := by
  intro r hz k hk
  obtain ⟨c,hc⟩ := sylvester_indicators hd hs k hk
  calc
    r k = ∑ i ∈ range (2*d), r i * (∑ j ∈ slots d, c j * matrix d a b i j) := by
      rw [sum_eq_single_of_mem k hk]
      · simp [hc k hk]
      · intro i hi hik
        simp [hc i hi,hik]
    _ = ∑ j ∈ slots d, c j * (∑ i ∈ range (2*d), r i * matrix d a b i j) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    _ = 0 := sum_eq_zero (fun j hj => by rw [hz j hj,mul_zero])

/-- Fixed choice of row order and signed resultant for the whole map. -/
structure Resultant (d : ℕ) (a b : ℕ → K) where
  rows : List ℕ
  nodup : rows.Nodup
  full : rows.toFinset = range (2*d)
  nz : minor (matrix d a b) rows (slots d).toList ≠ 0

def Resultant.value (D : Resultant d a b) : K :=
  minor (matrix d a b) D.rows (slots d).toList

theorem has_resultant [CharZero K] (hd : 1 ≤ d) (hs : Sylvester (d-1) (pair d a b)) :
    Nonempty (Resultant d a b) := by
  obtain ⟨s,h₁,h₂,h₃⟩ := nonzero_minor (sylvester_independent hd hs)
    (by rw [card_range,slots_card]) _ (nodup_toList _) (fun _ hj => mem_toList.mp hj)
  have hn := minor_nodup h₃
  refine ⟨s,hn,eq_of_subset_of_card_le (fun i hi => h₁ i (List.mem_toFinset.mp hi)) ?_,h₃⟩
  rw [List.toFinset_card_of_nodup hn,h₂,length_toList,slots_card,card_range]
end SylvesterMatrix

section LocalBounds
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {d : ℕ} {a b : ℕ → K} {P : Places K R ν}

/-- Log sup norm, required to be achieved by a nonzero coordinate. The
other half of the sup norm condition is already in Local.Laws.coord. -/
def Attains (L : Local.Laws P) : Prop :=
  ∀ v ∈ P.V, ∀ U : K × K, U ≠ (0,0) →
    (U.1 ≠ 0 ∧ P.log v U.1 = L.norm v U) ∨
    (U.2 ≠ 0 ∧ P.log v U.2 = L.norm v U)

/-- A local upper bound for the nonzero coefficients of the two forms. -/
def CoeffBound (P : Places K R ν) (d : ℕ) (a b : ℕ → K) (v : ν) (C : R) : Prop :=
  ∀ t : Bool, ∀ i ≤ d, block a b t i ≠ 0 → P.log v (block a b t i) ≤ C

variable (L : Local.Laws P) {v : ν} {U : K × K} {C : R}

lemma eval_bound (hv : v ∈ P.V) (hb : CoeffBound P d a b v C) (t : Bool)
    (hne : comb d (block a b t) U ≠ 0) :
    P.log v (comb d (block a b t) U) ≤
      L.arch v * L.logNat (d+1) + (C + (d:R)*L.norm v U) := by
  let terms := fun i => block a b t i * mono d i U
  have he : ((range (d+1)).toList.map terms).sum = comb d (block a b t) U :=
    sum_map_toList _ _
  have h := L.triangle.bound v _ (C + (d:R)*L.norm v U) (he.symm ▸ hne) (by
    intro x hx hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hi' := Nat.le_of_lt_succ (mem_range.mp (mem_toList.mp hi))
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    unfold terms
    rw [P.mul v _ _ h₁ h₂]
    exact add_le_add (hb t i hi' h₁) (L.mono_le hv hi' h₂))
  rw [he,List.length_map,length_toList,card_range] at h
  exact h

lemma upper_local (ht : Attains L) (hv : v ∈ P.V) (hb : CoeffBound P d a b v C)
    (hn : pair d a b U ≠ (0,0)) :
    L.norm v (pair d a b U) ≤ L.arch v * L.logNat (d+1) + (C + (d:R)*L.norm v U) := by
  rcases ht v hv _ hn with ⟨h,e⟩|⟨h,e⟩
  · rw [← e]
    exact eval_bound L hv hb false h
  · rw [← e]
    exact eval_bound L hv hb true h

lemma matrix_bound (hb : CoeffBound P d a b v C) (i : ℕ) (j : Bool × ℕ)
    (hne : matrix d a b i j ≠ 0) : P.log v (matrix d a b i j) ≤ C := by
  unfold matrix at hne ⊢
  split
  · rename_i he
    exact hb _ _ he.2 (by simpa only [ite_eq_left he] using hne)
  · rename_i he
    rw [ite_eq_right he] at hne
    exact (hne rfl).elim

lemma evaluated_row_bound (hv : v ∈ P.V) (d : ℕ) (a b : ℕ → K) (U : K × K)
    (j : Bool × ℕ) (hj : j ∈ slots d)
    (hn : (∑ i ∈ range (2*d), mono (2*d-1) i U * matrix d a b i j) ≠ 0) :
    P.log v (∑ i ∈ range (2*d), mono (2*d-1) i U * matrix d a b i j) ≤
      L.norm v (pair d a b U) + (↑(d-1) : R)*L.norm v U := by
  rw [column_eval _ _ _ _ hj] at hn ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  rw [P.mul v _ _ h₁ h₂]
  apply add_le_add _ (L.mono_le hv (Nat.le_sub_one_of_lt (mem_range.mp (mem_product.mp hj).2)) h₂)
  have h := L.coord v hv (pair d a b U)
  cases hj₁ : j.1 with
  | false => exact h.1 (by simpa [block,hj₁,pair] using h₁)
  | true => exact h.2 (by simpa [block,hj₁,pair] using h₁)

lemma peak_monomial (ht : Attains L) (hv : v ∈ P.V) (hu : U ≠ (0,0)) (n : ℕ) :
    ∃ k ≤ n, mono n k U ≠ 0 ∧ P.log v (mono n k U) = (n:R)*L.norm v U := by
  rcases ht v hv _ hu with ⟨h,e⟩|⟨h,e⟩
  · refine ⟨n,le_refl _,?_⟩
    simp only [mono,Nat.sub_self,pow_zero,mul_one,Local.log_pow P v h,e]
    exact ⟨pow_ne_zero n h,True.intro⟩
  · refine ⟨0,Nat.zero_le _,?_⟩
    simp only [mono,Nat.sub_zero,pow_zero,one_mul,Local.log_pow P v h,e]
    exact ⟨pow_ne_zero n h,True.intro⟩

/-- The determinant bound for the matrix with one row changed.
This is the adjugate estimate, without an extra factor for the row sum. -/
theorem lower_local (D : Resultant d a b) (ht : Attains L)
    (hd : 1 ≤ d) (hv : v ∈ P.V) (hb : CoeffBound P d a b v C)
    (hu : U ≠ (0,0)) :
    P.log v D.value + (d:R)*L.norm v U ≤ L.arch v * L.logNat (2*d).factorial +
      (↑(2*d-1) : R)*C + L.norm v (pair d a b U) := by
  obtain ⟨k,hk,hkm,hkl⟩ := peak_monomial L ht hv hu (2*d-1)
  have hk' : k ∈ range (2*d) := mem_range.mpr (by omega)
  let Y := L.norm v (pair d a b U) + (↑(d-1) : R)*L.norm v U
  let w := fun i => if i = k then Y else C
  let A := fun i j => if i = k then ∑ r ∈ range (2*d), mono (2*d-1) r U * matrix d a b r j
    else matrix d a b i j
  have hdet : minor A D.rows (slots d).toList = mono (2*d-1) k U * D.value :=
    row_replacement (A := matrix d a b) D.nodup D.full _ k hk' (fun r => mono (2*d-1) r U)
      (by simp [A]) (fun i h => by simp [A,h])
  have hne : minor A D.rows (slots d).toList ≠ 0 := by rw [hdet]; exact mul_ne_zero hkm D.nz
  have hlen : D.rows.length = 2*d := by
    rw [← List.toFinset_card_of_nodup D.nodup,D.full,card_range]
  have hsum : (D.rows.map w).sum = (↑(2*d-1) : R)*C + Y := by
    rw [← List.sum_toFinset _ D.nodup,D.full,← sum_erase_add _ _ hk']
    have h : ∑ i ∈ (range (2*d)).erase k, w i =
        ∑ _ ∈ (range (2*d)).erase k, C := by
      apply sum_congr rfl
      exact fun _ hi => ite_eq_right (mem_erase.mp hi).1
    rw [h,sum_const,nsmul_eq_mul,card_erase_of_mem hk',card_range,ite_eq_left rfl]
  have hh := minor_bound L.triangle v A w D.rows (slots d).toList
    (by rw [hlen,length_toList,slots_card]) (by
      intro i _ j hj
      by_cases h : i = k
      · simp only [A,w,h,ite_true]
        exact evaluated_row_bound L hv d a b U j (mem_toList.mp hj)
      · simp only [A,w,ite_eq_right h]
        exact matrix_bound hb _ _) hne
  have hdv : D.value ≠ 0 := D.nz
  rw [hdet,P.mul _ _ _ hkm hdv,hkl,hsum,hlen,L.loss_eq] at hh
  apply le_of_add_le_add_right (a := (↑(d-1):R) * L.norm v U)
  calc
    _ = (↑(2*d-1):R)*L.norm v U + P.log v D.value := by
      rw [Nat.cast_sub hd, Nat.cast_sub (by omega : 1 ≤ 2*d),Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      ring
    _ ≤ _ := hh.trans_eq (by unfold Y; ring)

lemma norm_scale (ht : Attains L) (hv : v ∈ P.V)
    (hu : U ≠ (0,0)) {Y : K × K} (hy : Y ≠ (0,0)) {r : K} (hr : r ≠ 0)
    (h₀ : Y.1 = r*U.1) (h₁ : Y.2 = r*U.2) :
    L.norm v Y = P.log v r + L.norm v U := by
  apply le_antisymm
  · rcases ht v hv Y hy with ⟨ha,he⟩|⟨ha,he⟩
    · have hn : U.1 ≠ 0 := fun e => ha (by rw [h₀,e,mul_zero])
      rw [← he,h₀,P.mul v _ _ hr hn]
      exact add_le_add le_rfl ((L.coord v hv U).1 hn)
    · have hn : U.2 ≠ 0 := fun e => ha (by rw [h₁,e,mul_zero])
      rw [← he,h₁,P.mul v _ _ hr hn]
      exact add_le_add le_rfl ((L.coord v hv U).2 hn)
  · rcases ht v hv U hu with ⟨ha,he⟩|⟨ha,he⟩
    · rw [← he,← P.mul v _ _ hr ha,← h₀]
      exact (L.coord v hv Y).1 (by rw [h₀]; exact mul_ne_zero hr ha)
    · rw [← he,← P.mul v _ _ hr ha,← h₁]
      exact (L.coord v hv Y).2 (by rw [h₁]; exact mul_ne_zero hr ha)

end LocalBounds

section Global
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {d : ℕ} {a b : ℕ → K} {P : Places K R ν}
variable {U Y : K × K} {h h' H B : R}

/-- Arithmetic input for one arrow. The finite support may grow with the
input. Only the resultant, the change of representative and the input
coordinates are needed for the product formula. -/
structure Arrow (P : Places K R ν) (d : ℕ) (a b : ℕ → K)
    (U Y : K × K) (D r : K) (h h' H : R) extends Local.Laws P where
  attains : Attains toLaws
  C : ν → R
  bound : ∀ v ∈ P.V, CoeffBound P d a b v (C v)
  coefficients : ∑ v ∈ P.V, C v = H-1
  input : ∑ v ∈ P.V, norm v U = h
  output : ∑ v ∈ P.V, norm v Y = h'
  res : ∑ v ∈ P.V, P.log v D = 0
  scale : ∑ v ∈ P.V, P.log v r = 0
  fst : U.1 ≠ 0 → ∑ v ∈ P.V, P.log v U.1 = 0
  snd : U.2 ≠ 0 → ∑ v ∈ P.V, P.log v U.2 = 0

namespace Arrow
variable {D : Resultant d a b} {r : K} (W : Arrow P d a b U Y D.value r h h' H)
include W

lemma input_nonneg (hu : U ≠ (0,0)) : 0 ≤ h := by
  rw [← W.input]
  by_cases hx : U.1 = 0
  · have hy : U.2 ≠ 0 := fun e => hu (Prod.ext hx e)
    rw [← W.snd hy]
    exact sum_le_sum (fun v hv => (W.coord v hv _).2 hy)
  · rw [← W.fst hx]
    exact sum_le_sum (fun v hv => (W.coord v hv _).1 hx)

lemma output_sum (hu : pair d a b U ≠ (0,0)) (hy : Y ≠ (0,0)) (hr : r ≠ 0)
    (h₀ : Y.1 = r*(pair d a b U).1) (h₁ : Y.2 = r*(pair d a b U).2) :
    ∑ v ∈ P.V, W.norm v (pair d a b U) = h' := by
  have hh := sum_congr (s₁ := P.V) rfl (fun _ hv =>
    norm_scale W.toLaws W.attains hv hu hy hr h₀ h₁)
  rw [sum_add_distrib,W.scale,zero_add] at hh
  exact hh.symm.trans W.output

/-- Both global inequalities with the exact archimedean losses. -/
theorem inequalities (hd : 1 ≤ d) (hu : U ≠ (0,0)) (hne : pair d a b U ≠ (0,0))
    (hy : Y ≠ (0,0)) (hr : r ≠ 0)
    (h₀ : Y.1 = r*(pair d a b U).1) (h₁ : Y.2 = r*(pair d a b U).2) :
    h' ≤ W.logNat (d+1) + (H-1 + (d:R)*h) ∧
    (d:R)*h ≤ W.logNat (2*d).factorial + (↑(2*d-1):R)*(H-1) + h' := by
  have ho := W.output_sum hne hy hr h₀ h₁
  have up := sum_le_sum (s := P.V) (fun v hv =>
    upper_local W.toLaws W.attains hv (W.bound v hv) hne)
  have lo := sum_le_sum (s := P.V) (fun v hv =>
    lower_local W.toLaws D W.attains hd hv (W.bound v hv) hu)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,W.arch_sum,one_mul,
    W.coefficients,W.input,ho] at up
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,
    W.arch_sum,one_mul,W.res,zero_add,W.input,W.coefficients,ho] at lo
  exact ⟨up,lo⟩

theorem error (hd : 2 ≤ d) (hH : 1 ≤ H) (hB : (↑(2*d):R)^2 ≤ B)
    (hu : U ≠ (0,0)) (hne : pair d a b U ≠ (0,0))
    (hy : Y ≠ (0,0)) (hr : r ≠ 0)
    (h₀ : Y.1 = r*(pair d a b U).1) (h₁ : Y.2 = r*(pair d a b U).2) :
    h' ≤ (d:R)*h + B*H ∧ (d:R)*h ≤ h' + B*H := by
  obtain ⟨up,lo⟩ := W.inequalities (by omega) hu hne hy hr h₀ h₁
  have hd' : (1:R) ≤ (↑(2*d):R) := by rw [← Nat.cast_one,Nat.cast_le]; omega
  have hb : (↑(2*d):R) ≤ B := by
    rw [pow_two] at hB
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hd').trans hB
  have hlog : W.logNat (2*d).factorial ≤ B := by
    apply le_trans (W.toLaws.factorial_le _)
    apply le_trans (mul_le_mul_of_nonneg_left (W.log_le _ (by omega : 0 < 2*d)) (Nat.cast_nonneg _))
    rw [← pow_two]
    exact hB
  have hlog' : W.logNat (d+1) ≤ B :=
    (W.log_le _ (Nat.succ_pos _)).trans ((Nat.cast_le.mpr (by omega : d+1 ≤ 2*d)).trans hb)
  have hb' : (↑(2*d-1):R) ≤ B := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hb
  constructor
  · apply up.trans
    apply le_trans (add_le_add hlog' (add_le_add
      (le_mul_of_one_le_left (sub_nonneg.mpr hH) (hd'.trans hb)) le_rfl))
    exact le_of_eq (by ring)
  · apply lo.trans
    apply le_trans (add_le_add (add_le_add hlog
      (mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hH))) le_rfl)
    exact le_of_eq (by ring)
end Arrow

/-- It suffices to find a finite support for the two heights, the map
coefficients and a prescribed pair of nonzero scalars. The first scalar
will be the resultant, the second the change of output representative. -/
def Supported (ν : Type*) (d : ℕ) (a b : ℕ → K)
    (X : α → K × K) (f : α → α) (g : α → R) (H : R) : Prop :=
  ∀ (p : α) (D r : K), D ≠ 0 → r ≠ 0 → ∃ P : Places K R ν,
    Nonempty (Arrow P d a b (X p) (X (f p)) D r (g p) (g (f p)) H)

variable {X : α → K × K} {f : α → α} {g : α → R}

/-- The one-step comparison, with the sharp archimedean loss absorbed by
any B at least (2d)^2. No determinant or resultant is given as an input. -/
theorem estimate [CharZero K] (hd : 2 ≤ d) (hH : 1 ≤ H) (hB : (↑(2*d):R)^2 ≤ B)
    (hs : Sylvester (d-1) (pair d a b))
    (hx : ∀ p, X p ≠ (0,0))
    (he : ∀ p, wedge (X (f p)) (pair d a b (X p)) = 0)
    (supp : Supported ν d a b X f g H) : Estimate f g d (B*H) := by
  obtain ⟨D⟩ := has_resultant (by omega : 1 ≤ d) hs
  have hpos := mul_nonneg ((sq_nonneg _).trans hB) (zero_le_one.trans hH)
  have hdR : (2:R) ≤ (d:R) := by exact_mod_cast hd
  have hh : (B*H) + (B*H) ≤ (d:R)*(B*H) := by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right hdR hpos
  have bounds (p : α) : 0 ≤ g p ∧ g (f p) ≤ (d:R)*g p + B*H ∧
      (d:R)*g p ≤ g (f p) + B*H := by
    have hn := hs.nonzero (hx p)
    obtain ⟨r,hr₀,hr₁⟩ := proportional hn (he p)
    have hr : r ≠ 0 := fun e => hx (f p)
      (Prod.ext (by rw [hr₀,e,zero_mul]) (by rw [hr₁,e,zero_mul]))
    obtain ⟨Q,⟨W⟩⟩ := supp p D.value r D.nz hr
    exact ⟨Arrow.input_nonneg (D := D) W (hx p),
      Arrow.error (D := D) W hd hH hB (hx p) hn (hx (f p)) hr hr₀ hr₁⟩
  refine ⟨fun p => (bounds p).1,hpos,fun p => ?_,fun p => ?_⟩
  · calc
      _ ≤ (d:R)*g p + B*H + B*H := add_le_add (bounds p).2.1 le_rfl
      _ ≤ _ := by rw [add_assoc,mul_add]; exact add_le_add le_rfl hh
  · rw [mul_sub,sub_le_iff_le_add]
    calc
      _ ≤ g (f p) + B*H := (bounds p).2.2
      _ = g (f p) - B*H + (B*H + B*H) := by ring
      _ ≤ _ := add_le_add le_rfl hh

/-- The numerical constant from Section 3. -/
lemma ten_square (d : ℕ) : (↑(2*d):R)^2 ≤ 10*(d:R)^2 := by
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (2:ℕ)^2 ≤ 10 by decide)) (sq_nonneg _)

theorem canonical [CharZero K] (hd : 2 ≤ d) (hH : 1 ≤ H)
    (hs : Sylvester (d-1) (pair d a b)) (hx : ∀ p, X p ≠ (0,0))
    (he : ∀ p, wedge (X (f p)) (pair d a b (X p)) = 0)
    (supp : Supported ν d a b X f g H) (complete : HasInfima R) :
    ∃ h : α → R, Canonical f g h d (10*(d:R)^2*H) :=
  (estimate hd hH (ten_square d) hs hx he supp).construct hd complete

end Global

section NumberField
open NumberField MortAbsolute
variable {E : Type} [Field E] [NumberField E] {d : ℕ}
  {a b : ℕ → E} {S : Finset (FinitePlace E)} {bad : FinitePlace E → Bool}

/-- The abstract local norm is attained for the number field places. -/
lemma number_attains (S : Finset (FinitePlace E)) (bad : FinitePlace E → Bool) :
    Attains (laws S bad) := by
  intro v _ U hU
  have hne := pivot_ne v hU
  have he : (places S bad).log v (pivot v U) = (laws S bad).norm v U := by
    rw [log_eq,pivot_eq]; rfl
  unfold pivot at hne he
  split at he
  · rename_i h
    exact Or.inl ⟨by simpa only [ite_eq_left h] using hne,he⟩
  · rename_i h
    exact Or.inr ⟨by simpa only [ite_eq_right h] using hne,he⟩

lemma lifted_height (S : Finset (FinitePlace E)) (bad : FinitePlace E → Bool)
    (p : Option E)
    (hs : ∀ v ∉ S, max (v (lift p).1) (v (lift p).2) = 1) :
    (∑ v ∈ (places S bad).V, (laws S bad).norm v (lift p)) = ordinary p := by
  rw [pair_height S bad (lift_ne p) hs]
  cases p with
  | none =>
    change Height.logHeight ![(1:E),0] / (Module.finrank ℚ E : ℝ) = 0
    rw [← Height.logHeight₁_div_eq_logHeight,div_zero,Height.logHeight₁_zero,zero_div]
  | some x =>
    change Height.logHeight ![x,1] / (Module.finrank ℚ E : ℝ) =
      Height.logHeight₁ x / (Module.finrank ℚ E : ℝ)
    rw [Height.logHeight₁_eq_logHeight]

def coeffNorm (d : ℕ) (a b : ℕ → E) (v : Place E) : ℝ :=
  ⨆ i : CoeffIndex d, abv v (coeffVector d a b i)

def coeffLog (d : ℕ) (a b : ℕ → E) (v : Place E) : ℝ :=
  MortAbsolute.weight v * Real.log (coeffNorm d a b v)

lemma coeff_bound (S : Finset (FinitePlace E)) (bad : FinitePlace E → Bool)
    (d : ℕ) (a b : ℕ → E) (v : Place E) :
    CoeffBound (places S bad) d a b v (coeffLog d a b v) := by
  intro t i hi hne
  rw [log_eq,coeffLog]
  apply mul_le_mul_of_nonneg_left _ (weight_pos v).le
  apply Real.log_le_log ((abv v).pos hne)
  have h := Finite.le_ciSup (fun k : CoeffIndex d => abv v (coeffVector d a b k))
    (t,⟨i,Nat.lt_succ_of_le hi⟩)
  cases t <;> exact h

omit [NumberField E] in
lemma coeff_ne (hd : 1 ≤ d) (hs : Sylvester (d-1) (pair d a b)) :
    coeffVector d a b ≠ 0 := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨j,hj,hn⟩ := pivot_exists hs
    intro he
    exact hn (congrFun he (j.1,⟨j.2, mem_range.mp (mem_product.mp hj).2⟩))

lemma coeff_norm_pos (hne : coeffVector d a b ≠ 0) (v : Place E) :
    0 < coeffNorm d a b v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact lt_of_lt_of_le ((abv v).pos (show coeffVector d a b i ≠ 0 from hi))
    (Finite.le_ciSup (fun k => abv v (coeffVector d a b k)) i)

lemma coeff_log_sum (bad : FinitePlace E → Bool) (hne : coeffVector d a b ≠ 0)
    (hs : ∀ v ∉ S, ∀ i, coeffVector d a b i ≠ 0 → v (coeffVector d a b i) = 1) :
    (∑ v ∈ (places S bad).V, coeffLog d a b v) = coefficientHeight d a b := by
  have hout (v : FinitePlace E) (hv : v ∉ S) : coeffNorm d a b (.inr v) = 1 := by
    obtain ⟨i,hi⟩ := (Finite.isGreatest_ciSup
      (fun k => abv (.inr v) (coeffVector d a b k))).1
    change abv (.inr v) (coeffVector d a b i) = coeffNorm d a b (.inr v) at hi
    have hne' : coeffVector d a b i ≠ 0 := (abv (.inr v)).pos_iff.mp
      (by rw [hi]; exact coeff_norm_pos hne _)
    exact hi.symm.trans (hs v hv i hne')
  symm
  rw [coefficientHeight,Height.logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hne]
  apply (log_product S _ (coeff_norm_pos hne) hout).trans
  apply sum_congr rfl
  intro v _
  rw [coeffLog,MortAbsolute.weight,div_mul_eq_mul_div]

lemma max_unit (v : FinitePlace E) {Y : E × E} (hy : Y ≠ (0,0))
    (h₁ : Y.1 ≠ 0 → v Y.1 = 1) (h₂ : Y.2 ≠ 0 → v Y.2 = 1) :
    max (v Y.1) (v Y.2) = 1 := by
  by_cases h : Y.1 = 0
  · have hy' : Y.2 ≠ 0 := fun e => hy (Prod.ext h e)
    rw [h,map_zero,h₂ hy',max_eq_right zero_le_one]
  · rw [h₁ h]
    by_cases e : Y.2 = 0
    · rw [e,map_zero,max_eq_left zero_le_one]
    · rw [h₂ e,max_self]

/-- Simultaneously choose the finite support of a one-step comparison.
No finiteness or integrality is required of the set of all inputs. -/
theorem number_supported (hd : 1 ≤ d) (hs : Sylvester (d-1) (pair d a b))
    (f : Option E → Option E) :
    Supported (Place E) d a b lift f ordinary (1 + coefficientHeight d a b) := by
  intro p D r hD hr
  let U := lift p
  let Y := lift (f p)
  let bad := fun _ : FinitePlace E => false
  let A := (univ.image (coeffVector d a b)) ∪ ({D,r,U.1,U.2,Y.1,Y.2} : Finset E)
  obtain ⟨V,hV⟩ := exists_support (A.filter (· ≠ 0)).toList (fun _ h =>
    (mem_filter.mp (mem_toList.mp h)).2)
  have h (v : FinitePlace E) (hv : v ∉ V) (x : E) (hx : x ∈ A) (hn : x ≠ 0) : v x = 1 :=
    hV v hv x (mem_toList.mpr (mem_filter.mpr ⟨hx,hn⟩))
  have hcoord (v : FinitePlace E) (hv : v ∉ V) (i : CoeffIndex d)
      (hn : coeffVector d a b i ≠ 0) : v (coeffVector d a b i) = 1 :=
    h v hv _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))) hn
  have hu (v : FinitePlace E) (hv : v ∉ V) : max (v U.1) (v U.2) = 1 :=
    max_unit v (lift_ne p) (h v hv U.1 (by simp [A])) (h v hv U.2 (by simp [A]))
  have hy (v : FinitePlace E) (hv : v ∉ V) : max (v Y.1) (v Y.2) = 1 :=
    max_unit v (lift_ne (f p)) (h v hv Y.1 (by simp [A])) (h v hv Y.2 (by simp [A]))
  refine ⟨places V bad,⟨{
    toLaws := laws V bad
    attains := number_attains V bad
    C := coeffLog d a b
    bound := fun v _ => coeff_bound V bad d a b v
    coefficients := ?_
    input := lifted_height V bad p hu
    output := lifted_height V bad (f p) hy
    res := balance V bad hD (fun v hv => h v hv D (by simp [A]) hD)
    scale := balance V bad hr (fun v hv => h v hv r (by simp [A]) hr)
    fst := fun hn => balance V bad hn (fun v hv => h v hv U.1 (by simp [A]) hn)
    snd := fun hn => balance V bad hn (fun v hv => h v hv U.2 (by simp [A]) hn)
  }⟩⟩
  rw [coeff_log_sum bad (coeff_ne hd hs) hcoord]
  ring

theorem number_estimate (hd : 2 ≤ d) {B : ℝ} (hB : (↑(2*d):ℝ)^2 ≤ B)
    (hs : Sylvester (d-1) (pair d a b)) (f : Option E → Option E)
    (hf : ∀ p, f p = project (pair d a b (lift p))) :
    Estimate f ordinary d (B*(1 + coefficientHeight d a b)) := by
  have hH : 1 ≤ 1 + coefficientHeight d a b :=
    le_add_of_nonneg_right (div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _))
  exact estimate hd hH hB hs lift_ne (fun p => by rw [hf]; exact wedge_project _)
    (number_supported (by omega) hs f)

/-- The one-step height input to uniformity for any minimizing
presentation over a number field. -/
theorem minimizing_estimate {F : Presentation E d} (M : Minimizer F)
    (hd : 2 ≤ d) {B : ℝ} (hB : (↑(2*d):ℝ)^2 ≤ B)
    (f : Option E → Option E) (hf : ∀ p, f p = project (M.M.conjugate F.F (lift p))) :
    Estimate f ordinary d (B*M.height) := by
  have hs : Sylvester (d-1) (pair d M.a M.b) := by
    rw [M.rep]
    exact M.M.sylvester F.sylvester
  exact number_estimate hd hB hs f (fun p => by rw [M.rep,hf])

end NumberField
end
end Morton.OneStep

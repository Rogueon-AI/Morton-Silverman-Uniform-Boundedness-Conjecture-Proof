import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace MortGrid
variable {K : Type*} [Field K]
/-- Univariate functions represented in Horner form with degree at most n. -/
def Poly : ℕ → (K → K) → Prop
  | 0, f => ∃ c, ∀ x, f x = c
  | n+1, f => ∃ c g, Poly n g ∧ ∀ x, f x = c + x * g x

lemma div_diff (n : ℕ) {f : K → K} (hf : Poly (n+1) f) (a : K) :
    ∃ g, Poly n g ∧ ∀ x, f x - f a = (x-a) * g x := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c,g,hg,h⟩ := hf
    obtain ⟨k,hk⟩ := hg
    refine ⟨fun _ => k, ⟨k, fun _ => rfl⟩, fun x => ?_⟩
    rw [h, h, hk, hk]
    ring
  | succ n ih =>
    obtain ⟨c,g,hg,h⟩ := hf
    obtain ⟨q,hq,he⟩ := ih hg
    refine ⟨fun x => g a + x*q x, ⟨g a,q,hq,fun _ => rfl⟩, fun x => ?_⟩
    rw [h, h, show g x = (x-a)*q x + g a by rw [← he, sub_add_cancel]]
    ring

lemma univariate (U : Finset K) (n : ℕ) {f : K → K} (hf : Poly n f)
    (hU : n < U.card) (hz : ∀ x ∈ U, f x = 0) : ∀ x, f x = 0 := by
  classical
  induction n generalizing f U with
  | zero =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hU
    obtain ⟨c,hc⟩ := hf
    intro x
    rw [hc, ← hc a, hz a ha]
  | succ n ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    obtain ⟨g,hg,he⟩ := div_diff n hf a
    have hh : ∀ x ∈ U.erase a, g x = 0 := by
      intro x hx
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hx
      have h := he x
      rw [hz x hmem, hz a ha, sub_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hne)
    have hq := ih (U.erase a) hg (by rw [Finset.card_erase_of_mem ha]; omega) hh
    intro x
    have h := he x
    rw [hz a ha, sub_zero, hq x, mul_zero] at h
    exact h

/-- For a nonzero polynomial function with each separate degree ≤ n,
a grid of side length > n contains a nonzero value. -/
theorem grid {ι : Type*} [DecidableEq ι] (U : Finset K) (n : ℕ) (hU : n < U.card)
    (F : (ι → K) → K)
    (hp : ∀ (x : ι → K) (i : ι), Poly n (fun a => F (Function.update x i a)))
    (hne : ∃ x, F x ≠ 0) (A : Finset ι) :
    ∃ x, F x ≠ 0 ∧ ∀ i ∈ A, x i ∈ U := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx, by simp⟩
  | @insert i A hi ih =>
    obtain ⟨x,hx,hs⟩ := ih
    have he : ∃ a ∈ U, F (Function.update x i a) ≠ 0 := by
      by_contra h
      have hz : ∀ a ∈ U, F (Function.update x i a) = 0 := by
        intro a ha
        exact Classical.byContradiction (fun hne => h ⟨a, ha, hne⟩)
      have t := univariate U n (hp x i) hU hz (x i)
      exact hx (by simpa using t)
    obtain ⟨a,ha,hz⟩ := he
    refine ⟨Function.update x i a, hz, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · simpa using ha
    · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
      exact hs j h

def Sep (n : ℕ) : ℕ → (List K → K) → Prop
  | 0, _ => True
  | m+1, F => (∀ ys : List K, ys.length = m → Poly n (fun y => F (y :: ys))) ∧
      ∀ y, Sep n m (fun ys => F (y :: ys))

def signed (b : Bool) (x : K) := if b then x else x⁻¹

def output : K → List Bool → List K → List K
  | p, b::bs, z::zs => (p - p * signed b z) :: output (p * signed b z) bs zs
  | _, _, _ => []

lemma signed_inv (b : Bool) (x : K) : signed b (signed b x) = x := by
  cases b <;> simp [signed]

lemma signed_ne (b : Bool) {x : K} (h : x ≠ 0) : signed b x ≠ 0 := by
  cases b <;> simp [signed,h]

lemma choose_avoiding (U : Finset K) (n : ℕ) (hU : n+1 < U.card)
    (f : K → K) (hf : Poly n f) (a y : K) (hy : f y ≠ 0) :
    ∃ t, t ≠ a ∧ f t ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ t ∈ U.erase a, f t = 0 := by
    intro t ht
    exact Classical.byContradiction (fun hne => h ⟨t,(Finset.mem_erase.mp ht).1,hne⟩)
  have hu : n < (U.erase a).card := by
    by_cases ha : a ∈ U
    · rw [Finset.card_erase_of_mem ha]; omega
    · rw [Finset.erase_eq_of_notMem ha]; omega
  exact hy (univariate _ _ hf hu hz y)

/-- For any fixed signs a polynomial function nonzero somewhere pulls
back to a function nonzero on the torus. U only certifies field size. -/
theorem pullback (U : Finset K) (n : ℕ) (hU : n+1 < U.card)
    (F : List K → K) (bs : List Bool) (hf : Sep n bs.length F)
    (ys : List K) (hl : ys.length = bs.length) (hy : F ys ≠ 0)
    (p : K) (hp : p ≠ 0) :
    ∃ zs : List K, zs.length = bs.length ∧ (∀ z ∈ zs, z ≠ 0) ∧
      F (output p bs zs) ≠ 0 := by
  induction bs generalizing F ys p with
  | nil =>
    have he : ys = [] := by simpa using hl
    subst ys
    exact ⟨[],rfl,by simp,hy⟩
  | cons b bs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [List.length_cons, Sep] at hf
      obtain ⟨t,ht,hf'⟩ := choose_avoiding U n hU _ (hf.1 ys hl) p y hy
      have ht' := sub_ne_zero.mpr (Ne.symm ht)
      obtain ⟨zs,hzl,hzn,hze⟩ := ih _ (hf.2 t) ys hl hf' (p-t) ht'
      refine ⟨signed b ((p-t)/p) :: zs, by simp [hzl], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact signed_ne b (div_ne_zero ht' hp)
        · exact hzn z h
      · rw [output, signed_inv, mul_div_cancel₀ _ hp, sub_sub_cancel]
        exact hze

/-- Homogeneity and one nonzero evaluation suffice before any sign is chosen.
The list of arguments includes the initial coordinate. -/
theorem homogeneous_pullback (U : Finset K) (n : ℕ) (hU : n+1 < U.card)
    (bs : List Bool) (F : List K → K) (d : ℕ)
    (hom : ∀ (a : K) (xs : List K), xs.length = bs.length+1 →
      F (xs.map (fun x => a * x)) = a^d * F xs)
    (hf : Sep n (bs.length+1) F)
    (y : K) (ys : List K) (hl : ys.length = bs.length) (hy : F (y::ys) ≠ 0) :
    ∃ zs : List K, zs.length = bs.length ∧ (∀ z ∈ zs, z ≠ 0) ∧
      F ((-1) :: output 1 bs zs) ≠ 0 := by
  rw [Sep] at hf
  obtain ⟨t,ht,he⟩ := choose_avoiding U n hU _ (hf.1 ys hl) 0 y hy
  have ha : (-1 : K)/t ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) ht
  have hm := hom ((-1)/t) (t::ys) (by simp [hl])
  rw [List.map_cons, div_mul_cancel₀ _ ht] at hm
  have hn := mul_ne_zero (pow_ne_zero d ha) he
  rw [← hm] at hn
  exact pullback U n hU _ bs (hf.2 (-1)) _ (by simp [hl]) hn 1 one_ne_zero

omit [Field K] in
/-- A finite family of exceptional sets of size at most d cannot cover
a grid side with more than card(B) * d elements. -/
lemma avoid_family {β : Type*} (B : Finset β) (d : ℕ)
    (bad : β → K → Prop) (U : Finset K) (large : B.card*d < U.card)
    (small : ∀ b ∈ B, ∀ T : Finset K, (∀ x ∈ T, bad b x) → T.card ≤ d) :
    ∃ x ∈ U, ∀ b ∈ B, ¬bad b x := by
  classical
  induction B using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    exact ⟨x,hx,by simp⟩
  | @insert b B hb ih =>
    have hx := small b (Finset.mem_insert_self _ _) (U.filter (bad b))
      (fun _ ht => (Finset.mem_filter.mp ht).2)
    have hc := Finset.card_filter_add_card_filter_not (s := U) (p := bad b)
    rw [Finset.card_insert_of_notMem hb, Nat.add_mul, Nat.one_mul] at large
    obtain ⟨x,hx',ht⟩ := ih (U.filter fun a => ¬bad b a) (by omega)
      (fun b' h => small b' (Finset.mem_insert_of_mem h))
    refine ⟨x,(Finset.mem_filter.mp hx').1, ?_⟩
    intro c h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact (Finset.mem_filter.mp hx').2
    · exact ht c h

/-- One grid point works for every signed substitution at once. For each
sign vector, keep a separate witness in unassigned coordinates. -/
theorem simultaneous_grid {ι β : Type*} [DecidableEq ι]
    (U : Finset K) (d : ℕ) (B : Finset β) (sg : β → ι → Bool)
    (large : B.card*d < U.card) (F : (ι → K) → K)
    (hp : ∀ (x : ι → K) (i : ι), Poly d (fun a => F (Function.update x i a)))
    (hne : ∃ x, F x ≠ 0) (A : Finset ι) :
    ∃ z : ι → K, (∀ i ∈ A, z i ∈ U) ∧
      ∀ b ∈ B, ∃ x, F x ≠ 0 ∧ ∀ i ∈ A, x i = signed (sg b i) (z i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,by simp,fun _ _ => ⟨x,hx,by simp⟩⟩
  | @insert i A hi ih =>
    obtain ⟨z,hz,H⟩ := ih
    have witnesses (b : β) : ∃ x, F x ≠ 0 ∧
        (b ∈ B → ∀ j ∈ A, x j = signed (sg b j) (z j)) := by
      by_cases hb : b ∈ B
      · obtain ⟨x,hx,ha⟩ := H b hb
        exact ⟨x,hx,fun _ => ha⟩
      · obtain ⟨x,hx⟩ := hne
        exact ⟨x,hx,fun h => (hb h).elim⟩
    let X := fun b => Classical.choose (witnesses b)
    have hX (b : β) := Classical.choose_spec (witnesses b)
    let bad := fun b a => F (Function.update (X b) i (signed (sg b i) a)) = 0
    have few (b : β) (_ : b ∈ B) (T : Finset K) (ht : ∀ x ∈ T, bad b x) : T.card ≤ d := by
      by_contra hh
      have h := lt_of_not_ge hh
      have hinj : Function.Injective (signed (sg b i) : K → K) :=
        Function.LeftInverse.injective (fun a => signed_inv (sg b i) a)
      have hz' : ∀ a ∈ T.image (signed (sg b i)), F (Function.update (X b) i a) = 0 := by
        intro a ha
        obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp ha
        exact ht t ht'
      have H0 := univariate (T.image (signed (sg b i))) d (hp (X b) i)
        (by rwa [Finset.card_image_of_injective _ hinj]) hz' (X b i)
      exact (hX b).1 (by simpa [X] using H0)
    obtain ⟨t,ht,havoid⟩ := avoid_family B d bad U large few
    refine ⟨Function.update z i t, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · simpa using ht
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
        exact hz j h
    · intro b hb
      refine ⟨Function.update (X b) i (signed (sg b i) t), havoid b hb, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · simp
      · have hji : j ≠ i := fun e => hi (e ▸ h)
        rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact (hX b).2 hb j h
end MortGrid

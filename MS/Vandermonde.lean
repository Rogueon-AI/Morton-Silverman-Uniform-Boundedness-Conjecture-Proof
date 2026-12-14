import MS.Local

/-! # Homogeneous Vandermonde for the digit evaluation matrix -/

namespace Morton.Local.Vandermonde
open Finset MortBasis Morton.Interpolation
noncomputable section
open scoped Classical
variable {K α : Type*} [Field K] [DecidableEq α] {d t : ℕ}
  {T U V : Finset α} {X : α → K × K} {F : Presentation K d}

section Alternation
variable {ι κ : Type*}

private lemma expand_scale (r : κ → K) (g : List κ → K) (a : K) (l : List κ) :
    expand r (fun s => a * g s) l = a * expand r g l := by
  simpa only [sub_zero, expand_zero] using expand_linear r g (fun _ => 0) a l

/-- Row permutations alter the signed Laplace expansion by a single sign,
simultaneously for all column lists. -/
lemma perm_sign (A : ι → κ → K) {s r : List ι} (h : s.Perm r) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ ∀ l, minor A s l = ε * minor A r l := by
  induction h with
  | nil => exact ⟨1,Or.inl rfl,fun _ => (one_mul _).symm⟩
  | cons i h ih =>
    obtain ⟨ε,he,hε⟩ := ih
    refine ⟨ε,he,fun l => ?_⟩
    rw [minor, minor, show _ = _ from funext hε]
    exact expand_scale _ _ _ _
  | swap x y s =>
    refine ⟨-1,Or.inr rfl,fun l => ?_⟩
    rw [neg_one_mul]
    exact expand_swap (A y) (A x) (minor A s) l
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨a,ha,he⟩ := ih₁
    obtain ⟨b,hb,hf⟩ := ih₂
    refine ⟨a*b, ?_, fun l => ?_⟩
    · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
    · rw [he, hf, mul_assoc]

/-- In the first row the determinant is a form of the column degree. -/
private lemma expand_form {n : ℕ} (r : κ → K × K → K) (g : List κ → K) (l : List κ)
    (h : ∀ j ∈ l, Form n (r j)) :
    Form n (fun P => expand (fun j => r j P) g l) := by
  induction l generalizing g with
  | nil => exact Form.zero _
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.forall_mem_cons.mp h
    have hr := (hj.scale (g l)).sub (ih (fun s => g (j::s)) hl)
    simpa only [expand, mul_comm (g l)] using hr

end Alternation

lemma det_square_eq {s r : List α} (hs : s.Nodup) (hr : r.Nodup)
    (h : s.toFinset = r.toFinset) :
    det F X t s ^ 2 = det F X t r ^ 2 := by
  have hp : s.Perm r := (List.perm_ext_iff_of_nodup hs hr).mpr fun x => by
    rw [← List.mem_toFinset, ← List.mem_toFinset, h]
  obtain ⟨ε,he,hε⟩ := perm_sign (eval F X) hp
  unfold det
  rw [hε]
  rcases he with rfl|rfl <;> ring

/-- Ordered product, with both orientations of each pair. -/
def pairs (X : α → K × K) (U : Finset α) :=
  ∏ p ∈ U, ∏ q ∈ U.erase p, wedge (X p) (X q)

/-- Factors introduced by a point outside the current set. -/
def row (X : α → K × K) (U : Finset α) (x : α) :=
  ∏ p ∈ U, wedge (X x) (X p)

lemma pairs_insert {x : α} (hx : x ∉ U) :
    pairs X (insert x U) = (-1)^U.card * (row X U x)^2 * pairs X U := by
  have h : (∏ p ∈ U, ∏ q ∈ (insert x U).erase p, wedge (X p) (X q)) =
      (∏ p ∈ U, ((-1 : K) * wedge (X x) (X p)) *
        ∏ q ∈ U.erase p, wedge (X p) (X q)) := by
    apply prod_congr rfl
    intro p hp
    have hxp : x ≠ p := by intro he; exact hx (he ▸ hp)
    rw [erase_insert_of_ne hxp, prod_insert (fun ha => hx (mem_of_mem_erase ha))]
    unfold wedge
    ring
  unfold pairs row
  rw [prod_insert hx, erase_insert hx, h, prod_mul_distrib, prod_mul_distrib, prod_const]
  ring

lemma pairs_ne (hd : Distinct U X) : pairs X U ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => prod_ne_zero_iff.mpr fun q hq =>
    hd.2 p hp q (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm

private lemma sign_power (n : ℕ) : ((-1 : K)^n = 1 ∨ (-1 : K)^n = -1) := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h|h <;> simp [h]

/-- Choose the factors in list order. -/
def oriented (X : α → K × K) : List α → K
  | [] => 1
  | x :: s => row X s.toFinset x * oriented X s

/-- The sign is (-1) to the number of unordered pairs. -/
def pairSign : ℕ → K
  | 0 => 1
  | n+1 => (-1)^n * pairSign n

lemma pairSign_cases (n : ℕ) : (pairSign n : K) = 1 ∨ (pairSign n : K) = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pairSign]
    rcases sign_power (K := K) n with h|h <;> rcases ih with e|e <;> simp [h,e]

lemma square_pairs (X : α → K × K) (s : List α) (hn : s.Nodup) :
    oriented X s ^ 2 = pairSign s.length * pairs X s.toFinset := by
  induction s with
  | nil => simp [oriented,pairSign,pairs]
  | cons x s ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have h : x ∉ s.toFinset := fun a => hx (List.mem_toFinset.mp a)
    rw [oriented, mul_pow, ih hn, List.length_cons, pairSign,
      List.toFinset_cons, pairs_insert h, List.toFinset_card_of_nodup hn]
    rcases sign_power (K := K) s.length with he|he <;> rw [he] <;> ring

lemma oriented_ne {s : List α} (hn : s.Nodup) (hd : Distinct s.toFinset X) :
    oriented X s ≠ 0 := by
  have h : (oriented X s)^2 ≠ 0 := by
    rw [square_pairs X s hn]
    apply mul_ne_zero _ (pairs_ne hd)
    rcases pairSign_cases (K := K) s.length with he|he <;> simp [he]
  exact fun hz => h (by rw [hz]; simp)

/-- As the varying first point runs through the other rows the determinant
vanishes. In degree |U| this forces precisely the product of the |U|
linear wedge factors. Evaluate at x and y to avoid any division. -/
lemma replace_row (F : Presentation K d) (hd : 2 ≤ d)
    (hc : U.card + 1 = d^t) {x : α} (hx : x ∉ U)
    (hdx : Distinct (insert x U) X) (y : α) :
    det F X t (x :: U.toList) * row X U y =
      det F X t (y :: U.toList) * row X U x := by
  let w := (words (d-1) t).toList
  let g := minor (eval F X) U.toList
  let f := fun P => expand (fun j => Q (d-1) F.F j P) g w
  have hf : Form U.card f := by
    apply expand_form (Q (d-1) F.F) g w
    intro j hj
    have he : d-1+1 = d := Nat.sub_add_cancel (by omega)
    have h₁ : Form (d-1+1) (fun P => (F.F P).1) := by rw [he]; exact F.fst
    have h₂ : Form (d-1+1) (fun P => (F.F P).2) := by rw [he]; exact F.snd
    have h := digit_form h₁ h₂ t (mem_toList.mp hj)
    rwa [he, ← hc, Nat.add_sub_cancel] at h
  let v := fun P => ∏ p ∈ U, wedge P (X p)
  have hv : Form U.card v := separators U X
  have hform := (hv.scale (f (X x))).sub (hf.scale (v (X x)))
  have hz : ∀ i ∈ insert x U, f (X x) * v (X i) - v (X x) * f (X i) = 0 := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · ring
    have hv0 : v (X i) = 0 := prod_eq_zero h (wedge_self _)
    have hf0 : f (X i) = 0 :=
      congrFun (minor_repeat (eval F X) i (mem_toList.mpr h)) w
    rw [hv0, hf0, mul_zero, mul_zero, sub_self]
  have h := roots hdx hform (by rw [card_insert_of_notMem hx]; omega) hz (X y)
  change f (X x) * v (X y) = f (X y) * v (X x)
  exact (sub_eq_zero.mp h).trans (mul_comm _ _)

/-- Normalized square identity, simultaneously for every row ordering. -/
def Identity (F : Presentation K d) (X : α → K × K) (t : ℕ) (c : K) (U : Finset α) :=
  ∀ s : List α, s.Nodup → s.toFinset = U → det F X t s ^ 2 = c * pairs X U

lemma identity_of_one {c : K} {s : List α} (hn : s.Nodup) (he : s.toFinset = U)
    (h : det F X t s ^ 2 = c * pairs X U) : Identity F X t c U := by
  intro r hr hre
  exact (det_square_eq hr hn (hre.trans he.symm)).trans h

lemma exchange (hd : 2 ≤ d) (hc : U.card + 1 = d^t)
    {x y : α} (hx : x ∉ U) (hy : y ∉ U) (hdx : Distinct (insert x U) X)
    {c : K} (h : Identity F X t c (insert x U)) : Identity F X t c (insert y U) := by
  have hn (p : α) (hp : p ∉ U) : (p :: U.toList).Nodup := by simp [hp,nodup_toList]
  have he (p : α) : (p :: U.toList).toFinset = insert p U := by simp
  have hx' := h _ (hn x hx) (he x)
  have hr : row X U x ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact hdx.2 _ (mem_insert_self _ _) _ (mem_insert_of_mem hi) (fun e => hx (e ▸ hi))
  apply identity_of_one (hn y hy) (he y)
  apply mul_right_cancel₀ (pow_ne_zero 2 hr)
  rw [← mul_pow, ← replace_row F hd hc hx hdx y, mul_pow, hx', pairs_insert hx, pairs_insert hy]
  ring

private lemma skew (A B : K × K) : wedge A B = -wedge B A := by
  unfold wedge
  ring

/-- The reference and target sets may have repeated projective points
across them. When inserting x, remove its projective copy first if one
is present. This keeps every intermediate block projectively distinct. -/
lemma exchange_point (hU : Distinct U X) (hV : Distinct V X)
    {x : α} (hx : x ∈ U) (hxv : x ∉ V) (hvu : ¬V ⊆ U) :
    ∃ y ∈ V, y ∉ U ∧ Distinct (insert x (V.erase y)) X := by
  have choose : ∃ y ∈ V, y ∉ U ∧ ∀ j ∈ V.erase y, wedge (X j) (X x) ≠ 0 := by
    by_cases h : ∃ j ∈ V, wedge (X j) (X x) = 0
    · obtain ⟨y,hy,hz⟩ := h
      have hyu : y ∉ U := fun hmem => hU.2 y hmem x hx (fun e => hxv (e ▸ hy)) hz
      refine ⟨y,hy,hyu,?_⟩
      intro j hj he
      apply hV.2 j (mem_of_mem_erase hj) y hy (ne_of_mem_erase hj)
      obtain ⟨a,ha,ha'⟩ := proportional (hU.1 x hx) hz
      obtain ⟨b,hb,hb'⟩ := proportional (hU.1 x hx) he
      unfold wedge
      rw [ha,ha',hb,hb']
      ring
    obtain ⟨y,hy,hyu⟩ := not_subset.mp hvu
    exact ⟨y,hy,hyu,fun j hj hz => h ⟨j,mem_of_mem_erase hj,hz⟩⟩
  obtain ⟨y,hy,hyu,hsep⟩ := choose
  refine ⟨y,hy,hyu,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hU.1 _ hx
    exact hV.1 _ (mem_of_mem_erase hi)
  intro i hi j hj hne
  rcases mem_insert.mp hi with rfl|his
  · have h := (mem_insert.mp hj).resolve_left hne.symm
    rw [skew]
    exact neg_ne_zero.mpr (hsep _ h)
  rcases mem_insert.mp hj with rfl|hj
  · exact hsep _ his
  exact hV.2 _ (mem_of_mem_erase his) _ (mem_of_mem_erase hj) hne

/-- Transfer a reference identity to another block one point at a time.
Each step reduces the number of points outside the reference block. -/
theorem transfer (hd : 2 ≤ d) (hU : Distinct U X) (hu : U.card = d^t)
    {c : K} (h : Identity F X t c U)
    (hV : Distinct V X) (hv : V.card = d^t) : Identity F X t c V := by
  suffices aux : ∀ n : ℕ, ∀ W, Distinct W X → W.card = d^t → (W \ U).card ≤ n → Identity F X t c W from
    aux _ V hV hv le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hW hw hn
    by_cases hs : W ⊆ U
    · rwa [eq_of_subset_of_card_le hs (by omega)]
    have hs' : ¬ U ⊆ W := fun a => hs (by rw [eq_of_subset_of_card_le a (by omega)])
    obtain ⟨x,hx,hxw⟩ := not_subset.mp hs'
    obtain ⟨y,hy,hyu,hpre⟩ := exchange_point hU hW hx hxw hs
    have he : x ∉ W.erase y := fun a => hxw (mem_of_mem_erase a)
    have hc : (W.erase y).card + 1 = d^t := by
      rw [card_erase_of_mem hy]
      have hp : 0 < W.card := card_pos.mpr ⟨y,hy⟩
      omega
    have hlt : (insert x (W.erase y) \ U).card < n := by
      apply lt_of_lt_of_le _ hn
      apply card_lt_card
      apply ssubset_iff_exists_subset_erase.mpr
      refine ⟨y, mem_sdiff.mpr ⟨hy,hyu⟩, ?_⟩
      intro p hp
      obtain ⟨hp,hpu⟩ := mem_sdiff.mp hp
      rcases mem_insert.mp hp with rfl|hp
      · exact (hpu hx).elim
      exact mem_erase.mpr ⟨ne_of_mem_erase hp,mem_sdiff.mpr ⟨mem_of_mem_erase hp,hpu⟩⟩
    have old := ih _ hlt _ hpre (by rw [card_insert_of_notMem he, hc]) le_rfl
    simpa only [insert_erase hy] using
      exchange hd hc he (notMem_erase y W) hpre old

/-- A coefficient computed once using a reference block. -/
def coefficient (F : Presentation K d) (X : α → K × K) (t : ℕ) (U : Finset α) : K :=
  det F X t U.toList / oriented X U.toList

lemma det_ne (F : Presentation K d) (hd : 2 ≤ d)
    (hx : Distinct U X) (hc : U.card = d^t) :
    det F X t U.toList ≠ 0 := by
  obtain ⟨s,hn,he,hne⟩ := rows_exist F hd hx hc
  have h := det_square_eq (F := F) (X := X) (t := t) hn (nodup_toList U) (by simpa using he)
  intro hz
  have h2 := pow_ne_zero 2 hne
  exact h2 (by rw [h,hz]; simp)

theorem coefficient_ne (F : Presentation K d) (hd : 2 ≤ d)
    (hx : Distinct U X) (hc : U.card = d^t) : coefficient F X t U ≠ 0 :=
  div_ne_zero (det_ne F hd hx hc) (oriented_ne (nodup_toList U) (by simpa using hx))

/-- The exact field-level identity required by Local.Input. One nonzero
coefficient and one sign apply to every block and every row ordering. -/
theorem vandermonde (F : Presentation K d) (hd : 2 ≤ d)
    (hU : Distinct U X) (hu : U.card = d^t)
    (hV : Distinct V X) (hv : V.card = d^t)
    {s : List α} (hn : s.Nodup) (he : s.toFinset = V) :
    det F X t s ^ 2 = pairSign (d^t) * coefficient F X t U ^ 2 *
      ∏ p ∈ V, ∏ q ∈ V.erase p, wedge (X p) (X q) := by
  have hz : oriented X U.toList ≠ 0 :=
    oriented_ne (nodup_toList U) (by simpa using hU)
  have hs := square_pairs X U.toList (nodup_toList U)
  rw [length_toList,hu,toList_toFinset] at hs
  have ref : Identity F X t (pairSign (d^t) * coefficient F X t U ^ 2) U := by
    apply identity_of_one (nodup_toList U) (toList_toFinset _)
    calc
      _ = (coefficient F X t U * oriented X U.toList)^2 := by
        rw [coefficient, div_mul_cancel₀ _ hz]
      _ = _ := by rw [mul_pow, hs]; ring
  exact transfer hd hU hu ref hV hv s hn he

section Relabel
variable {β : Type*} [DecidableEq β] {Y : β → K × K}

omit [DecidableEq α] [DecidableEq β] in
private lemma mapped_distinct (f : α ↪ β) (hf : ∀ x, Y (f x) = X x)
    (hU : Distinct U X) : Distinct (U.map f) Y := by
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
    rw [hf]
    exact hU.1 _ hi
  intro p hp q hq hpq
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hq
  rw [hf,hf]
  exact hU.2 _ hi _ hj (fun e => hpq (congrArg f e))

private lemma mapped_finset (f : α ↪ β) (s : List α) :
    (s.map f).toFinset = s.toFinset.map f := by
  ext i
  simp only [List.mem_toFinset,List.mem_map,mem_map]

omit [DecidableEq α] [DecidableEq β] in
private lemma mapped_det (f : α ↪ β) (hf : ∀ x, Y (f x) = X x) (s : List α) :
    det F Y t (s.map f) = det F X t s := by
  have h : minor (eval F Y) (s.map f) = minor (eval F X) s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      funext l
      rw [List.map_cons, minor, minor, ih]
      have e : eval F Y (f i) = eval F X i := by funext w; simp only [eval,hf]
      rw [e]
  unfold det
  rw [h]

private lemma mapped_pairs (f : α ↪ β) (hf : ∀ x, Y (f x) = X x) :
    pairs Y (U.map f) = pairs X U := by
  unfold pairs
  rw [prod_map]
  apply prod_congr rfl
  intro i _
  rw [← map_erase,prod_map]
  simp only [hf]

/-- The comparison also works between unrelated index types. Embed both
families in a disjoint sum. Repeated projective points across the two
families are allowed by exchange_point. -/
theorem comparison (F : Presentation K d) (hd : 2 ≤ d)
    (hU : Distinct U X) (hu : U.card = d^t)
    {W : Finset β} (hW : Distinct W Y) (hw : W.card = d^t) :
    Identity F Y t (pairSign (d^t) * coefficient F X t U ^ 2) W := by
  let i : α ↪ α ⊕ β := Function.Embedding.inl
  let j : β ↪ α ⊕ β := Function.Embedding.inr
  let Z : α ⊕ β → K × K := Sum.elim X Y
  have hi : ∀ x, Z (i x) = X x := fun _ => rfl
  have hj : ∀ x, Z (j x) = Y x := fun _ => rfl
  have ref : Identity F Z t (pairSign (d^t) * coefficient F X t U ^ 2) (U.map i) := by
    apply identity_of_one (List.Nodup.map i.injective (nodup_toList U))
      (by rw [mapped_finset, toList_toFinset])
    rw [mapped_det i hi, mapped_pairs i hi]
    exact vandermonde F hd hU hu hU hu (nodup_toList U) (toList_toFinset U)
  have h := transfer hd (mapped_distinct i hi hU) (by rw [card_map,hu]) ref
    (mapped_distinct j hj hW) (by rw [card_map,hw])
  intro s hn he
  have e := h _ (hn.map j.injective) (by rw [mapped_finset,he])
  rwa [mapped_det j hj, mapped_pairs j hj] at e

end Relabel

section CharacteristicZero
variable [CharZero K]

def nodes (i : ℕ) : K × K := (i,1)

lemma nodes_distinct (n : ℕ) : Distinct (range n) (nodes (K := K)) := by
  constructor
  · intro i _ h
    exact one_ne_zero (α := K) (congrArg Prod.snd h)
  intro i _ j _ h
  simp only [wedge,nodes,mul_one,one_mul,ne_eq,sub_eq_zero]
  exact fun e => h (Nat.cast_injective e)

/-- A single coefficient depending only on the map and the iteration
length. The test grid consists of the affine points 0,...,d^t-1. -/
def scalar (F : Presentation K d) (t : ℕ) : K :=
  coefficient F nodes t (range (d^t))

theorem scalar_ne (F : Presentation K d) (hd : 2 ≤ d) (t : ℕ) : scalar F t ≠ 0 :=
  coefficient_ne F hd (nodes_distinct _) (card_range _)

/-- Field-level homogeneous Vandermonde factorization, with the digit
basis coefficient computed from an affine reference grid. -/
theorem factorization (F : Presentation K d) (hd : 2 ≤ d)
    (hT : Distinct T X) (hU : U ⊆ T) (hu : U.card = d^t)
    {s : List α} (hn : s.Nodup) (he : s.toFinset = U) :
    det F X t s ^ 2 = pairSign (d^t) * scalar F t ^ 2 *
      ∏ p ∈ U, ∏ q ∈ U.erase p, wedge (X p) (X q) :=
  comparison F hd (nodes_distinct _) (card_range _) (hT.mono hU) hu s hn he

end CharacteristicZero

end
end Morton.Local.Vandermonde

namespace Morton.Local
open Finset MortBasis
noncomputable section
variable {K R ν α : Type*} [Field K] [CharZero K] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq α]
variable {P : Places K R ν} {d t : ℕ} {B H η : R} {T : Finset α}
    {X : α → K × K} {F : Presentation K d}

/-- Constructor for the local interface with the determinant and its
nonzero coefficient supplied by the homogeneous Vandermonde theorem.
The remaining coefficient conditions are its arithmetic unit property
at good places and the choice of support for the product formula. -/
def Input.ofDigits (L : Laws P) (hd : 2 ≤ d) (distinct : Distinct T X)
    (ord : ν → α → α → ℕ) (a : ν → K) (a_ne : ∀ v ∈ P.V, a v ≠ 0)
    (b : ν → α → K) (b_ne : ∀ v ∈ P.V, ∀ p ∈ T, b v p ≠ 0)
    (primitive : ∀ v ∈ P.V, good P v → ∀ p ∈ T, P.log v (b v p) = -L.norm v (X p))
    (valuation : ∀ v ∈ P.V, good P v → ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
      P.log v (b v p * b v q * wedge (X p) (X q)) = -(P.mass v * (ord v p q : R)))
    (reduction : ∀ v ∈ P.V, good P v → ∀ Y, Y ≠ (0,0) →
      L.norm v (F.F Y) + P.log v (a v) = d * L.norm v Y)
    (unit : ∀ v ∈ P.V, good P v →
      P.log v (Vandermonde.scalar F t * rowScale d t (a v)^(d^t)) = 0)
    (coeff_formula : ∑ v ∈ P.V, P.log v (Vandermonde.scalar F t) = 0)
    (wedge_formula : ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
      ∑ v ∈ P.V, P.log v (wedge (X p) (X q)) = 0)
    (iterateBound : ∀ p ∈ T, ∀ s ∈ range t,
      (∑ v ∈ P.V, L.norm v (F.F^[s] (X p))) ≤ B * H + (d : R)^s * d * η * H) :
    Input P T X F t B H η where
  toLaws := L
  hd := hd
  distinct := distinct
  ord := ord
  a := a
  a_ne := a_ne
  b := b
  b_ne := b_ne
  primitive := primitive
  valuation := valuation
  reduction := reduction
  coeff := Vandermonde.scalar F t
  coeff_ne := Vandermonde.scalar_ne F hd t
  unit := unit
  vand := fun _ hU hc _ hn he =>
    ⟨Vandermonde.pairSign (d^t), Vandermonde.pairSign_cases _,
      Vandermonde.factorization F hd distinct hU hc hn he⟩
  coeff_formula := coeff_formula
  wedge_formula := wedge_formula
  iterateBound := iterateBound

end
end Morton.Local

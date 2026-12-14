import MS.Sample
import MS.Interpolation
import Mathlib.Data.Nat.Factorial.Basic

namespace Morton
open Finset MortBasis MortCross MortAnchors MortCollision
noncomputable section
open scoped Classical
variable {K R ν α : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [DecidableEq α]
variable {P : Places K R ν} {d t m e : ℕ} {B A H η logM C J : R}
  {S T : Finset α} {X : α → K × K} {F : Presentation K d} {f : α → α}

namespace Local
open Interpolation

/-- Iterating the locally scaled lift λF multiplies the s-th iterate by
this scalar. The recurrence avoids division by d - 1. -/
def scale (d : ℕ) (a : K) : ℕ → K
  | 0 => 1
  | s+1 => a * (scale d a s)^d

lemma scale_ne (d : ℕ) {a : K} (ha : a ≠ 0) (s : ℕ) : scale d a s ≠ 0 := by
  induction s with
  | zero => exact one_ne_zero
  | succ s ih => exact mul_ne_zero ha (pow_ne_zero _ ih)

/-- Common multiplier on each row when scaling the lift of the map. -/
def rowScale (d t : ℕ) (a : K) := ∏ s ∈ range t, (scale d a s)^(d-1)

lemma log_pow (P : Places K R ν) (v : ν) {a : K} (ha : a ≠ 0) (n : ℕ) :
    P.log v (a^n) = n * P.log v a := by
  induction n with
  | zero => simp [P.one]
  | succ n ih =>
    rw [pow_succ, P.mul _ _ _ (pow_ne_zero _ ha) ha, ih, Nat.cast_succ]
    ring

lemma log_prod {β : Type*} (P : Places K R ν) (v : ν) (I : Finset β) (a : β → K)
    (ha : ∀ i ∈ I, a i ≠ 0) : P.log v (∏ i ∈ I, a i) = ∑ i ∈ I, P.log v (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [P.one]
  | @insert i I hi ih =>
    have h : ∀ j ∈ I, a j ≠ 0 := fun j hj => ha j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, P.mul _ _ _ (ha i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr h), ih h]

/-- Common arithmetic laws for sums, norms and weighted logarithms.
The triangle bound needs only finitely many summands at a time. -/
structure Laws (P : Places K R ν) where
  norm : ν → K × K → R
  arch : ν → R
  logNat : ℕ → R
  arch_nn : ∀ v ∈ P.V, 0 ≤ arch v
  arch_sum : ∑ v ∈ P.V, arch v = 1
  finite : ∀ v ∈ P.V, P.mass v ≠ 0 → arch v = 0
  coord : ∀ v ∈ P.V, ∀ Y : K × K,
    (Y.1 ≠ 0 → P.log v Y.1 ≤ norm v Y) ∧ (Y.2 ≠ 0 → P.log v Y.2 ≤ norm v Y)
  log_one : logNat 1 = 0
  log_mul : ∀ i j : ℕ, 0 < i → 0 < j → logNat (i*j) = logNat i + logNat j
  log_mono : ∀ i j : ℕ, 0 < i → i ≤ j → logNat i ≤ logNat j
  log_le : ∀ n : ℕ, 0 < n → logNat n ≤ (n : R)
  triangle : Triangle P (fun v n => arch v * logNat n)

namespace Laws

variable (L : Laws P)

lemma factorial_le (n : ℕ) : L.logNat n.factorial ≤ n * L.logNat n := by
  induction n with
  | zero => simp [Nat.factorial_zero, L.log_one]
  | succ n ih =>
    rw [Nat.factorial_succ, L.log_mul _ _ (Nat.succ_pos n) (Nat.factorial_pos n), Nat.cast_succ]
    have hh : (n : R) * L.logNat n ≤ (n : R) * L.logNat (n+1) := by
      by_cases hn : n = 0
      · simp [hn]
      exact mul_le_mul_of_nonneg_left (L.log_mono _ _ (Nat.pos_of_ne_zero hn)
        (Nat.le_succ _)) (Nat.cast_nonneg _)
    exact (add_le_add le_rfl (ih.trans hh)).trans (le_of_eq (by ring))

lemma loss_eq (v : ν) (n : ℕ) :
    loss (fun v n => L.arch v * L.logNat n) v n = L.arch v * L.logNat n.factorial := by
  induction n with
  | zero => simp [loss, Nat.factorial_zero, L.log_one]
  | succ n ih =>
    rw [loss, ih, Nat.factorial_succ,
      L.log_mul _ _ (Nat.succ_pos n) (Nat.factorial_pos n), mul_add]

lemma coord_pow {v : ν} {Y : K × K} {a : K} {n : ℕ}
    (ha : a ≠ 0 → P.log v a ≤ L.norm v Y) (hn : a^n ≠ 0) :
    P.log v (a^n) ≤ n * L.norm v Y := by
  by_cases h : a = 0
  · cases n with
    | zero => simp [P.one]
    | succ n => exact (hn (by simp [h])).elim
  rw [log_pow P v h]
  exact mul_le_mul_of_nonneg_left (ha h) (Nat.cast_nonneg _)

lemma mono_le {v : ν} (hv : v ∈ P.V) {Y : K × K} {i n : ℕ}
    (hi : i ≤ n) (hne : mono n i Y ≠ 0) :
    P.log v (mono n i Y) ≤ n * L.norm v Y := by
  unfold mono at hne ⊢
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hne
  rw [P.mul _ _ _ h1 h2]
  apply le_trans (add_le_add (L.coord_pow (L.coord v hv Y).1 h1)
    (L.coord_pow (L.coord v hv Y).2 h2))
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi]

/-- Each digit contributes at most (d-1) times the corresponding
iterate's log norm. This includes iterates with a zero coordinate. -/
theorem Q_le (F : K × K → K × K) {v : ν} (hv : v ∈ P.V) {Y : K × K}
    {n : ℕ} {w : List ℕ} (hw : w ∈ words n t) (hne : Q n F w Y ≠ 0) :
    P.log v (Q n F w Y) ≤ n * ∑ s ∈ range t, L.norm v (F^[s] Y) := by
  induction t generalizing w Y with
  | zero =>
    rw [words, mem_singleton] at hw
    simp [hw, Q, P.one]
  | succ t ih =>
    rw [words] at hw
    obtain ⟨⟨i,w⟩,hw',rfl⟩ := mem_map.mp hw
    obtain ⟨hi,hw⟩ := mem_product.mp hw'
    change Q n F (i::w) Y ≠ 0 at hne
    change P.log v (Q n F (i::w) Y) ≤ _
    rw [Q] at hne ⊢
    obtain ⟨hm,hq⟩ := mul_ne_zero_iff.mp hne
    rw [P.mul _ _ _ hm hq, sum_range_succ', mul_add, add_comm (_ * _) (_ * _)]
    exact add_le_add (L.mono_le hv (Nat.le_of_lt_succ (mem_range.mp hi)) hm) (ih hw hq)

end Laws

/-- The evaluation matrix in the expanding digit basis. -/
def eval (F : Presentation K d) (X : α → K × K) (p : α) (w : List ℕ) : K :=
  Q (d-1) F.F w (X p)

def det (F : Presentation K d) (X : α → K × K) (t : ℕ) (s : List α) : K :=
  minor (eval F X) s (words (d-1) t).toList

/-- Choose a row order on the full set yielding a nonzero evaluation
determinant. Nonvanishing follows from the Sylvester presentation. -/
theorem rows_exist (F : Presentation K d) (hd : 2 ≤ d)
    (hx : Distinct T X) (hc : T.card = d^t) :
    ∃ s : List α, s.Nodup ∧ s.toFinset = T ∧ det F X t s ≠ 0 := by
  have h : T.card = (d-1+1)^t := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d), hc]
  have hr : RowsIndependent T (words (d-1) t) (eval F X) :=
    row_independent F.sylvester t hx h
  have he : T.card = (words (d-1) t).card := by rw [card_words, h]
  obtain ⟨s,hs,hl,hn⟩ := nonzero_minor hr he _ (nodup_toList _) (fun _ hj => mem_toList.mp hj)
  have hnd := minor_nodup hn
  refine ⟨s,hnd,eq_of_subset_of_card_le (fun i hi => hs i (List.mem_toFinset.mp hi)) ?_,hn⟩
  rw [List.toFinset_card_of_nodup hnd, hl, length_toList, he]

def good (P : Places K R ν) (v : ν) := P.bad v = false ∧ P.mass v ≠ 0

/-- Local inputs. The Vandermonde identity is an equality of field
elements up to sign. The unit assertion concerns the coefficient
determinant after rescaling the map, independently of the points.
Only the coefficient determinant and individual wedges need balance. -/
structure Input (P : Places K R ν) (T : Finset α) (X : α → K × K)
    (F : Presentation K d) (t : ℕ) (B H η : R) extends Laws P where
  hd : 2 ≤ d
  distinct : Distinct T X
  ord : ν → α → α → ℕ
  a : ν → K
  a_ne : ∀ v ∈ P.V, a v ≠ 0
  b : ν → α → K
  b_ne : ∀ v ∈ P.V, ∀ p ∈ T, b v p ≠ 0
  primitive : ∀ v ∈ P.V, good P v → ∀ p ∈ T, P.log v (b v p) = -norm v (X p)
  valuation : ∀ v ∈ P.V, good P v → ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
    P.log v (b v p * b v q * wedge (X p) (X q)) = -(P.mass v * (ord v p q : R))
  reduction : ∀ v ∈ P.V, good P v → ∀ Y, Y ≠ (0,0) →
    norm v (F.F Y) + P.log v (a v) = d * norm v Y
  coeff : K
  coeff_ne : coeff ≠ 0
  unit : ∀ v ∈ P.V, good P v →
    P.log v (coeff * rowScale d t (a v)^(d^t)) = 0
  vand : ∀ U ⊆ T, U.card = d^t → ∀ s : List α, s.Nodup → s.toFinset = U →
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ det F X t s ^ 2 =
      ε * coeff^2 * ∏ p ∈ U, ∏ q ∈ U.erase p, wedge (X p) (X q)
  coeff_formula : ∑ v ∈ P.V, P.log v coeff = 0
  wedge_formula : ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
    ∑ v ∈ P.V, P.log v (wedge (X p) (X q)) = 0
  iterateBound : ∀ p ∈ T, ∀ s ∈ range t,
    (∑ v ∈ P.V, norm v (F.F^[s] (X p))) ≤ B * H + (d : R)^s * d * η * H

namespace Input

variable (L : Input P T X F t B H η)

def order (v : ν) (p q : α) := if good P v then L.ord v p q else 0

def normIter (p : α) (s : ℕ) (v : ν) := L.norm v (F.F^[s] (X p))

def rows (U : Finset α) : List α :=
  if h : U ⊆ T ∧ U.card = d^t then
    Classical.choose (rows_exist F L.hd (L.distinct.mono h.1) h.2)
  else []

def logDet (U : Finset α) (v : ν) := P.log v (det F X t (L.rows U))

lemma rows_spec {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t) :
    (L.rows U).Nodup ∧ (L.rows U).toFinset = U ∧ det F X t (L.rows U) ≠ 0 := by
  rw [rows, dite_eq_left (show U ⊆ T ∧ U.card = d^t from ⟨hU,hc⟩)]
  exact Classical.choose_spec (rows_exist F L.hd (L.distinct.mono hU) hc)

lemma wedge_log {v : ν} (hv : v ∈ P.V) (hg : good P v)
    {p q : α} (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q) :
    P.log v (wedge (X p) (X q)) = L.norm v (X p) + L.norm v (X q) -
      P.mass v * (L.order v p q : R) := by
  have he := L.valuation v hv hg p hp q hq hne
  have h1 := L.b_ne v hv p hp
  have h2 := L.b_ne v hv q hq
  rw [P.mul _ _ _ (mul_ne_zero h1 h2) (L.distinct.2 p hp q hq hne), P.mul _ _ _ h1 h2,
    L.primitive v hv hg p hp, L.primitive v hv hg q hq] at he
  rw [order, ite_eq_left hg]
  exact (eq_sub_of_add_eq' he).trans (by ring)

lemma clear_wedge : Primitive P T X L.order (fun v p => L.norm v (X p)) := by
  intro v hv hb hm p hp q hq hne h
  rw [L.wedge_log hv ⟨hb,hm⟩ hp hq hne, h, Nat.cast_zero, mul_zero, sub_zero]

include L in
lemma iterate_ne {p : α} (hp : p ∈ T) (s : ℕ) : F.F^[s] (X p) ≠ (0,0) := by
  induction s with
  | zero => exact L.distinct.1 p hp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact F.sylvester.nonzero ih

lemma iterate {p : α} (hp : p ∈ T) {s : ℕ} (hs : s ∈ range t) :
    (∑ v ∈ P.V, L.normIter p s v) ≤ B * H + (d : R)^s * d * η * H := by
  exact L.iterateBound p hp s hs

/-- General determinant estimate, including the archimedean loss. -/
lemma det_bound {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t)
    {v : ν} (hv : v ∈ P.V) :
    ell d t L.logDet L.normIter U v ≤ L.arch v * L.logNat (d^t).factorial := by
  obtain ⟨hn, he, hne⟩ := L.rows_spec hU hc
  have hd : 1 ≤ d := le_trans (by decide) L.hd
  have hl : (L.rows U).length = d^t := by rw [← List.toFinset_card_of_nodup hn, he, hc]
  have ha := minor_bound L.triangle v (eval F X)
    (fun p => (↑(d-1) : R) * ∑ s ∈ range t, L.normIter p s v)
    (L.rows U) (words (d-1) t).toList
    (by rw [hl, length_toList, card_words, Nat.sub_add_cancel hd])
    (fun p _ _ hw hw0 => L.toLaws.Q_le F.F hv (mem_toList.mp hw) hw0) hne
  rw [L.toLaws.loss_eq, hl, ← List.sum_toFinset _ hn, he, ← mul_sum,
    Nat.cast_sub hd, Nat.cast_one] at ha
  exact sub_le_iff_le_add.mpr ha

lemma norm_scale {v : ν} (hv : v ∈ P.V) (hg : good P v)
    {p : α} (hp : p ∈ T) (s : ℕ) :
    L.normIter p s v + P.log v (scale d (L.a v) s) = (d : R)^s * L.norm v (X p) := by
  have ha := L.a_ne v hv
  induction s with
  | zero => simp [normIter, scale, P.one]
  | succ n ih =>
    unfold normIter at ih ⊢
    rw [Function.iterate_succ_apply', scale, P.mul _ _ _ ha
      (pow_ne_zero _ (scale_ne d ha n)), log_pow _ _ (scale_ne d ha n)]
    rw [← add_assoc, L.reduction v hv hg _ (L.iterate_ne hp n),
      ← mul_add, ih, pow_succ', mul_assoc]

lemma row_scale {v : ν} (hv : v ∈ P.V) (hg : good P v)
    {p : α} (hp : p ∈ T) :
    ((d : R) - 1) * (∑ s ∈ range t, L.normIter p s v) =
      ((↑(d^t) : R) - 1) * L.norm v (X p) - P.log v (rowScale d t (L.a v)) := by
  have hd : 1 ≤ d := le_trans (by decide) L.hd
  have ha := L.a_ne v hv
  have hlog : P.log v (rowScale d t (L.a v)) =
      ((d : R) - 1) * (∑ s ∈ range t, P.log v (scale d (L.a v) s)) := by
    unfold rowScale
    rw [log_prod P v _ _ (fun s _ => pow_ne_zero _ (scale_ne d ha s)), mul_sum]
    apply sum_congr rfl
    intro s _
    rw [log_pow P v (scale_ne d ha s), Nat.cast_sub hd, Nat.cast_one]
  rw [hlog, eq_sub_iff_add_eq]
  have ge (n : ℕ) : ((d : R) - 1) * (∑ s ∈ range n, (d : R)^s) = (d : R)^n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [← mul_add, ← sum_add_distrib, sum_congr rfl (fun s _ => L.norm_scale hv hg hp s),
    ← sum_mul, ← mul_assoc, ge, Nat.cast_pow]

lemma coeff_log {v : ν} (hv : v ∈ P.V) (hg : good P v) :
    P.log v L.coeff = -((↑(d^t) : R) * P.log v (rowScale d t (L.a v))) := by
  have hne : rowScale d t (L.a v) ≠ 0 :=
    prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (scale_ne _ (L.a_ne v hv) s)
  have he := L.unit v hv hg
  rw [P.mul _ _ _ L.coeff_ne (pow_ne_zero _ hne), log_pow P v hne] at he
  exact eq_neg_of_add_eq_zero_left he

/-- Take logarithms of the squared homogeneous Vandermonde identity.
The sign drops out and both orientations of each pair occur once. -/
lemma log_vand {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t) (v : ν) :
    2 * L.logDet U v = 2 * P.log v L.coeff +
      pairSum U (fun p q => P.log v (wedge (X p) (X q))) := by
  obtain ⟨hn, he, hne⟩ := L.rows_spec hU hc
  obtain ⟨ε, hs, heq⟩ := L.vand U hU hc _ hn he
  have heps : ε ≠ 0 ∧ P.log v ε = 0 := by
    rcases hs with rfl|rfl
    · exact ⟨one_ne_zero, P.one _⟩
    exact ⟨neg_ne_zero.mpr one_ne_zero, by rw [P.neg,P.one]⟩
  have hp (p : α) (hp : p ∈ U) : ∀ q ∈ U.erase p, wedge (X p) (X q) ≠ 0 :=
    fun q hq => L.distinct.2 p (hU hp) q (hU (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
  have hprod (p : α) (h : p ∈ U) :
      (∏ q ∈ U.erase p, wedge (X p) (X q)) ≠ 0 := prod_ne_zero_iff.mpr (hp p h)
  have he' := congrArg (P.log v) heq
  rw [log_pow P v hne, P.mul _ _ _ (mul_ne_zero heps.1 (pow_ne_zero _ L.coeff_ne))
    (prod_ne_zero_iff.mpr hprod), P.mul _ _ _ heps.1 (pow_ne_zero _ L.coeff_ne),
    heps.2, zero_add, log_pow P v L.coeff_ne, Nat.cast_ofNat,
    log_prod P v _ _ hprod] at he'
  apply he'.trans
  exact congrArg _ (sum_congr rfl fun p h => log_prod P v _ _ (hp p h))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma sum_row (U : Finset α) (r : α → R) :
    pairSum U (fun p _ => r p) = ((U.card : R)-1) * ∑ p ∈ U, r p := by
  unfold pairSum
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  have h : 1 ≤ U.card := card_pos.mpr ⟨p,hp⟩
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hp, Nat.cast_sub h, Nat.cast_one]

/-- The primitive-wedge contributions and the two copies of every
point norm before the determinant's row normalizations cancel. -/
lemma good_det {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t)
    {v : ν} (hv : v ∈ P.V) (hg : good P v) :
    pairSum U (fun p q => P.mass v * (L.order v p q : R)) =
      -2 * ell d t L.logDet L.normIter U v := by
  let r := fun p => L.norm v (X p)
  let cost := fun p q => P.mass v * (L.order v p q : R)
  have hsum : pairSum U (fun p q => P.log v (wedge (X p) (X q))) =
      2 * ((↑(d^t) : R) - 1) * (∑ p ∈ U, r p) - pairSum U cost := by
    calc
      _ = pairSum U (fun p q => r p + r q - cost p q) := by
        apply sum_congr rfl
        intro p hp
        apply sum_congr rfl
        intro q hq
        exact L.wedge_log hv hg (hU hp) (hU (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
      _ = pairSum U (fun p _ => r p) + pairSum U (fun _ q => r q) - pairSum U cost := by
        simp only [pairSum, sum_add_distrib, sum_sub_distrib]
      _ = _ := by
        rw [pairSum_swap U (fun p _ => r p), sum_row, hc]
        ring
  have he := L.log_vand hU hc v
  rw [L.coeff_log hv hg, hsum] at he
  have hr := sum_congr (s₁ := U) rfl (fun p hp => L.row_scale hv hg (hU hp))
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc] at hr
  unfold ell
  rw [hr, neg_mul, mul_sub, he]
  dsimp [r,cost]
  ring

/-- Balance of the evaluation determinant follows from the product formula
on the single coefficient determinant and on the pairwise wedges. -/
lemma det_balance {U : Finset α} (hU : U ⊆ T) (hc : U.card = d^t) :
    ∑ v ∈ P.V, L.logDet U v = 0 := by
  have hp : (∑ v ∈ P.V, pairSum U (fun p q => P.log v (wedge (X p) (X q)))) = 0 := by
    unfold pairSum
    rw [sum_comm]
    apply sum_eq_zero
    intro p hp
    rw [sum_comm]
    apply sum_eq_zero
    intro q hq
    exact L.wedge_formula p (hU hp) q (hU (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
  have he := sum_congr (s₁ := P.V) rfl fun v _ => L.log_vand hU hc v
  rw [← mul_sum, sum_add_distrib, ← mul_sum, L.coeff_formula, hp, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left two_pos.ne'

/-- Construct the exact arithmetic input used by the collision theorem.
The orders are zero at archimedean and bad places by definition. -/
def collision (hlog : L.logNat (d^t) = logM) : MortCollision.Data T P.V d t B H η logM where
  ord := L.order
  mass := P.mass
  mass_nonneg := fun v _ => P.mass_nn v
  logNorm := L.normIter
  logDet := L.logDet
  arch := L.arch
  logFact := L.logNat (d^t).factorial
  arch_sum := L.arch_sum
  logFact_le := by rw [← hlog]; exact L.toLaws.factorial_le _
  productFormula := fun _ hU hc => L.det_balance hU hc
  iterate := fun _ hp _ hs => L.iterate hp hs
  localDet := by
    intro U hU hc v hv
    by_cases hg : good P v
    · exact Or.inl ⟨L.finite v hv hg.2, L.good_det hU hc hv hg⟩
    exact Or.inr ⟨fun _ _ _ _ _ => ite_eq_right hg, L.det_bound hU hc hv⟩

include L in
/-- Balance of the four wedge factors implies balance of the ratio. -/
lemma ratio_balance {x y z p : α} (hv : Valid T x y z) (hp : p ∈ T) (ho : Off x y z p) :
    (∑ v ∈ P.V, P.log v (ratio X x y z p)) = 0 := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := hv
  obtain ⟨hpx,hpy,_⟩ := ho
  have hw := L.distinct.2
  have h1 := hw x hx p hp hpx.symm
  have h2 := hw y hy z hz hyz
  have h3 := hw y hy p hp hpy.symm
  have h4 := hw x hx z hz hxz
  simp only [ratio,coords,div_eq_mul_inv,P.mul _ _ _ (mul_ne_zero h1 h2) (inv_ne_zero (mul_ne_zero h3 h4)),
    P.inv _ _ (mul_ne_zero h3 h4), P.mul _ _ _ h1 h2,P.mul _ _ _ h3 h4,
    sum_add_distrib, sum_neg_distrib, L.wedge_formula _ hx _ hp hpx.symm,
    L.wedge_formula _ hy _ hz hyz, L.wedge_formula _ hy _ hp hpy.symm,
    L.wedge_formula _ hx _ hz hxz, neg_zero, add_zero]

lemma logM_eq (n : ℕ) : L.logNat (d^n) = (n : R) * L.logNat d := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) L.hd
  induction n with
  | zero => simp [L.log_one]
  | succ n ih =>
    rw [pow_succ, L.log_mul _ _ (Nat.pow_pos hd) hd, ih, Nat.cast_succ]
    ring

/-- The same local triangle law and archimedean normalization control
the interpolation minors for all choices of anchors. -/
def interpolationData (hJ : L.logNat (2*d+1).factorial ≤ J)
    (ha : ∀ v ∉ P.V, L.arch v = 0)
    (hs : ∀ x y z, Valid T x y z → ∀ p ∈ T, ∀ v ∉ P.V,
      P.log v (ratio X x y z p) ≤ 0)
    (hm : Interpolation.Minimal P F.F d H) :
    Interpolation.Data P T X F.F d H J where
  step := fun v n => L.arch v * L.logNat n
  triangle := L.triangle
  factorial := by
    simp only [L.toLaws.loss_eq, ← sum_mul, L.arch_sum, one_mul]
    exact hJ
  outside := by
    intro v hv
    rw [L.toLaws.loss_eq, ha v hv, zero_mul]
  support := hs
  minimal := hm

end Input

/-- Sylvester matrix and the valuations of the primitive resultant.
The entries are coefficients or zero, and the primitive resultant has
positive valuation at every declared bad place. -/
structure Resultant (L : Input P T X F t B H η) where
  matrix : ℕ → ℕ → K
  res : K
  res_ne : res ≠ 0
  det_eq : res = minor matrix (List.range (2*d)) (List.range (2*d))
  normF : ν → R
  entry : ∀ v ∈ P.V, ∀ i ∈ List.range (2*d), ∀ j ∈ List.range (2*d),
    matrix i j ≠ 0 → P.log v (matrix i j) ≤ normF v
  height : ∑ v ∈ P.V, normF v = H - 1
  formula : ∑ v ∈ P.V, P.log v res = 0
  bad : ∀ v ∈ P.V, P.bad v = true → P.log v (L.a v) = -normF v ∧
    ∃ n : ℕ, 1 ≤ n ∧ P.log v ((L.a v)^(2*d) * res) = -(P.mass v * n)

namespace Resultant

variable {L : Input P T X F t B H η} (Z : Resultant L)
include Z

lemma local_bound {v : ν} (hv : v ∈ P.V) :
    P.atBad v ≤ L.arch v * L.logNat (2*d).factorial +
      (↑(2*d) : R) * Z.normF v - P.log v Z.res := by
  unfold Places.atBad
  split
  · rename_i hbad
    obtain ⟨ha,n,hn,he⟩ := Z.bad v hv hbad
    have hn' : (1 : R) ≤ n := by rw [← Nat.cast_one, Nat.cast_le]; exact hn
    have h0 : 0 ≤ L.arch v * L.logNat (2*d).factorial := by
      apply mul_nonneg (L.arch_nn v hv)
      rw [← L.log_one]
      exact L.log_mono 1 _ (by decide) (Nat.factorial_pos _)
    rw [P.mul v _ _ (pow_ne_zero _ (L.a_ne v hv)) Z.res_ne, log_pow P v (L.a_ne v hv), ha] at he
    calc
      _ ≤ P.mass v * n := le_mul_of_one_le_right (P.mass_nn _) hn'
      _ = -((↑(2*d) : R) * -Z.normF v + P.log v Z.res) := by rw [he, neg_neg]
      _ = (↑(2*d) : R) * Z.normF v - P.log v Z.res := by ring
      _ ≤ _ := by rw [add_sub_assoc]; exact le_add_of_nonneg_left h0
  · have hn := Z.res_ne
    rw [Z.det_eq] at hn
    have hh := minor_bound L.triangle v Z.matrix (fun _ => Z.normF v)
      (List.range (2*d)) (List.range (2*d)) rfl (Z.entry v hv) hn
    rw [← Z.det_eq, L.toLaws.loss_eq, List.length_range,
      ← List.sum_toFinset _ List.nodup_range, sum_const, nsmul_eq_mul,
      List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hh
    exact sub_nonneg.mpr hh

theorem bad_bound (hH : 1 ≤ H) (hB : (↑(2*d) : R)^2 ≤ B) : P.badCost ≤ B * H := by
  have hd : 0 < 2*d := by have := L.hd; omega
  have hd' : (1 : R) ≤ (↑(2*d) : R) := by rw [← Nat.cast_one, Nat.cast_le]; exact hd
  have hB' : (↑(2*d) : R) ≤ B := by
    apply le_trans _ hB
    rw [pow_two]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  have hlog : L.logNat (2*d).factorial ≤ B := by
    apply le_trans (L.toLaws.factorial_le _)
    apply le_trans (mul_le_mul_of_nonneg_left (L.log_le _ hd) (Nat.cast_nonneg _))
    rw [← pow_two]
    exact hB
  have h := sum_le_sum (s := P.V) (fun _ hv => Z.local_bound hv)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, L.arch_sum,
    one_mul, Z.height, Z.formula, sub_zero] at h
  apply le_trans h
  apply le_trans (add_le_add hlog (mul_le_mul_of_nonneg_right hB' (sub_nonneg.mpr hH)))
  exact le_of_eq (by ring)

end Resultant

end Local

namespace Sample

/-- Use the local determinant and resultant calculations directly in a
sample. The logarithm of the degree determines logM for every t. -/
def ofLocal (L : Local.Input P T X F t B H η) (hbad : P.badCost ≤ B * H)
    (hT : T = S ∪ S.image f)
    (agrees : ∀ p ∈ S, wedge (X (f p)) (F.F (X p)) = 0)
    (zero : ∀ v, P.log v 0 = 0)
    (interpolation : Interpolation.Data P T X F.F d H J)
    (charge : R) (ramification : charge ≤ A * H)
    (Q : Equation K m e) (covered : List K → Prop)
    (supports : ∀ x y z, Valid T x y z → ∀ zs : List K, zs.length = m →
      (∀ u ∈ zs, ∃ p ∈ T, Off x y z p ∧ ratio X x y z p = u) →
      ∀ b : List Bool, b.length = m → covered (relation (oriented b zs)))
    (abc : P.Sharp Q covered charge C) :
    Sample K ν S T f d t m e B A H η (t * L.logNat d) C J where
  P := P
  X := X
  hT := hT
  distinct := L.distinct
  map := F
  agrees := agrees
  coll := L.collision (L.logM_eq t)
  sameMass := rfl
  norms := fun v p => L.norm v (X p)
  primitive := L.clear_wedge
  zero := zero
  balance := fun _ _ _ hv _ hp ho => L.ratio_balance hv hp ho
  interpolationHeight := by
    have hs : S ⊆ T := by rw [hT]; exact subset_union_left
    have hf : ∀ p ∈ S, f p ∈ T := by
      intro p hp
      rw [hT]
      exact mem_union_right _ (mem_image_of_mem f hp)
    exact Interpolation.height interpolation (le_trans (by decide) L.hd)
      L.distinct hs hf F.fst F.snd F.sylvester agrees zero
      (fun _ _ _ hv _ hp ho => L.ratio_balance hv hp ho)
  charge := charge
  ramification := ramification
  resultant := hbad
  Q := Q
  covered := covered
  supports := supports
  abc := abc

end Sample
end
end Morton

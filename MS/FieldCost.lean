import MS.Collision
import MS.Grid
import Mathlib.Data.Finset.Prod

namespace MortFieldCost
open Finset MortCollision

variable {K R ι σ π ν : Type*} [Field K] [CharZero K]
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Add one generator at a time. A pair of embeddings on which its values
differ rules out at most one integer coefficient. Pairs with equal values
remain separated whenever the previous sum already separated them. -/
theorem separating_coefficients (G : Finset ι) (E : Finset σ)
    (x : ι → σ → K) {D : ℕ} (hk : E.card ≤ D) :
    ∃ c : ι → ℕ, (∀ i ∈ G, c i ≤ D^2) ∧
      ∀ p ∈ E, ∀ q ∈ E, (∃ i ∈ G, x i p ≠ x i q) →
        (∑ i ∈ G, (c i : K) * x i p) ≠ (∑ i ∈ G, (c i : K) * x i q) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i G hi ih =>
    obtain ⟨c, hc, hsep⟩ := ih
    let y (p : σ) := ∑ j ∈ G, (c j : K) * x j p
    let bad (u : σ × σ) (n : ℕ) :=
      x i u.1 ≠ x i u.2 ∧ (n : K) * x i u.1 + y u.1 = (n : K) * x i u.2 + y u.2
    have small : ∀ u ∈ E ×ˢ E, ∀ T : Finset ℕ, (∀ n ∈ T, bad u n) → T.card ≤ 1 := by
      intro u _ T hT
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨hne, ea⟩ := hT a ha
      have eb := (hT b hb).2
      have h : ((a : K) - b) * (x i u.1 - x i u.2) = 0 := by
        calc
          _ = ((a : K) * x i u.1 + y u.1 - (a * x i u.2 + y u.2)) -
              ((b : K) * x i u.1 + y u.1 - (b * x i u.2 + y u.2)) := by ring
          _ = 0 := by rw [ea, eb, sub_self, sub_self, sub_self]
      exact Nat.cast_injective (R := K) (sub_eq_zero.mp
        ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)))
    have large : (E ×ˢ E).card * 1 < (range (D^2+1)).card := by
      rw [card_product, mul_one, card_range, pow_two]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul hk hk)
    obtain ⟨n, hn, havoid⟩ := MortGrid.avoid_family _ _ bad _ large small
    let a := Function.update c i n
    have eq (j : ι) (hj : j ∈ G) : a j = c j :=
      Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    refine ⟨a, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · simpa [a] using Nat.le_of_lt_succ (mem_range.mp hn)
      · rw [eq j h]
        exact hc j h
    have eval (p : σ) :
        (∑ j ∈ insert i G, (a j : K) * x j p) = (n : K) * x i p + y p := by
      rw [sum_insert hi, show a i = n by simp [a]]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [eq j hj])
    intro p hp q hq hw
    rw [eval, eval]
    intro h
    by_cases hi' : x i p = x i q
    · rw [hi'] at h
      obtain ⟨j, hj, hne⟩ := hw
      rcases mem_insert.mp hj with rfl|hj
      · exact hne hi'
      exact hsep p hp q hq ⟨j, hj, hne⟩ (add_left_cancel h)
    · exact havoid (p, q) (mem_product.mpr ⟨hp,hq⟩) ⟨hi',h⟩

section Discriminant

variable [DecidableEq σ]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma pair_row (E : Finset σ) (u : σ → R) :
    pairSum E (fun p _ => u p) = ((E.card : R) - 1) * ∑ p ∈ E, u p := by
  rw [pairSum, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hc : 1 ≤ E.card := card_pos.mpr ⟨p,hp⟩
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hp, Nat.cast_sub hc, Nat.cast_one]

/-- The squared Vandermonde contributes exactly one log difference per
ordered pair. u records the positive parts of the conjugate logarithms.
The input hdisc is the log form of divisibility by the field discriminant. -/
theorem conjugate_discriminant (E : Finset σ) (u : σ → R) (diff : σ → σ → R)
    {δ hθ log2 : R} (hk : 1 ≤ E.card)
    (hdisc : (E.card : R) * δ ≤ pairSum E diff)
    (hdiff : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → diff p q ≤ log2 + u p + u q)
    (hheight : (∑ p ∈ E, u p) ≤ E.card * hθ) :
    δ ≤ ((E.card : R) - 1) * (log2 + 2 * hθ) := by
  have hk' : (0 : R) < E.card := Nat.cast_pos.mpr hk
  have hkm : 0 ≤ (E.card : R) - 1 := by
    rw [sub_nonneg, ← Nat.cast_one, Nat.cast_le]
    exact hk
  apply le_of_mul_le_mul_left _ hk'
  apply le_trans hdisc
  have col : pairSum E (fun _ q => u q) = ((E.card : R) - 1) * ∑ p ∈ E, u p :=
    (pairSum_swap E (fun p _ => u p)).trans (pair_row E u)
  calc
    _ ≤ pairSum E (fun p q => log2 + u p + u q) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      exact hdiff p hp q (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
    _ = pairSum E (fun _ _ => log2) + pairSum E (fun p _ => u p) +
        pairSum E (fun _ q => u q) := by simp only [pairSum, sum_add_distrib]
    _ = ((E.card : R) - 1) * (E.card * log2) +
        ((E.card : R) - 1) * (∑ p ∈ E, u p) + ((E.card : R) - 1) * (∑ p ∈ E, u p) := by
      rw [col, pair_row E (fun _ => log2), pair_row, sum_const, nsmul_eq_mul]
    _ ≤ ((E.card : R) - 1) * (E.card * log2) +
        ((E.card : R) - 1) * (E.card * hθ) + ((E.card : R) - 1) * (E.card * hθ) := by
      have hs := mul_le_mul_of_nonneg_left hheight hkm
      exact add_le_add (add_le_add le_rfl hs) hs
    _ = _ := by ring

end Discriminant

/-- Absorb the height of the primitive combination, its leading coefficient
and the power-basis loss into the single constant A of §4. -/
theorem uniform_discriminant {k D : ℕ} {δ log2 logGrid W H hβ hθ lc : R}
    (hk : 1 ≤ k) (hkD : k ≤ D) (hH : 1 ≤ H)
    (hW : 0 ≤ W) (h2 : 0 ≤ log2) (hg : 0 ≤ logGrid)
    (hcomb : hβ ≤ D * W * H + logGrid) (hlead : lc ≤ k * hβ)
    (hscale : hθ ≤ lc + hβ)
    (hdisc : δ ≤ ((k : R) - 1) * (log2 + 2 * hθ)) :
    δ ≤ D * (log2 + 2 * ((D : R) + 1) * (D * W + logGrid)) * H := by
  let C := (D : R) * W + logGrid
  have hD : (0 : R) ≤ D := Nat.cast_nonneg D
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hD hW) hg
  have hp : 0 ≤ H := zero_le_one.trans hH
  have hβ' : hβ ≤ C * H := by
    apply le_trans hcomb
    unfold C
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hg hH)
  have hθ' : hθ ≤ ((D : R) + 1) * C * H := by
    calc
      _ ≤ k * hβ + hβ := hscale.trans (add_le_add hlead le_rfl)
      _ = ((k : R) + 1) * hβ := by ring
      _ ≤ ((k : R) + 1) * (C * H) :=
        mul_le_mul_of_nonneg_left hβ' (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      _ ≤ ((D : R) + 1) * (C * H) := mul_le_mul_of_nonneg_right
        (add_le_add (Nat.cast_le.mpr hkD) le_rfl) (mul_nonneg hC hp)
      _ = _ := by ring
  have hm : 0 ≤ (k : R) - 1 := by rw [sub_nonneg, ← Nat.cast_one, Nat.cast_le]; exact hk
  have hdk : (k : R) - 1 ≤ D := (sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hkD)
  have ht := add_le_add (le_mul_of_one_le_right h2 hH) (mul_le_mul_of_nonneg_left hθ' two_pos.le)
  have hn : 0 ≤ log2 * H + 2 * (((D : R) + 1) * C * H) :=
    add_nonneg (mul_nonneg h2 hp) (mul_nonneg two_pos.le
      (mul_nonneg (mul_nonneg (add_nonneg hD zero_le_one) hC) hp))
  apply le_trans hdisc
  apply le_trans (mul_le_mul_of_nonneg_left ht hm)
  apply le_trans (mul_le_mul_of_nonneg_right hdk hn)
  exact le_of_eq (by unfold C; ring)

/-- From local degrees, the trace-rank estimate and the divisibility of
the determinant by p^(k-rank), deduce the ramification inequality at p.
This argument allows strict inequality in the wildly ramified case. -/
lemma local_ramification (S : Finset ν) (e f : ν → ℕ) {k rank ord : ℕ}
    (he : ∀ v ∈ S, 1 ≤ e v)
    (hdeg : (∑ v ∈ S, e v * f v) = k) (hrank : rank ≤ ∑ v ∈ S, f v)
    (hdet : k - rank ≤ ord) : (∑ v ∈ S, (e v - 1) * f v) ≤ ord := by
  have h : (∑ v ∈ S, (e v - 1) * f v) + (∑ v ∈ S, f v) = k := by
    rw [← sum_add_distrib, ← hdeg]
    apply sum_congr rfl
    intro v hv
    calc
      _ = (e v - 1 + 1) * f v := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (he v hv)]
  omega

/-- Sum over rational primes, with all places above p in the same fibre.
T and δ use the same normalization by k. -/
theorem ramification_le_discriminant (P : Finset π) (above : π → Finset ν)
    (e f : ν → ℕ) (rank ord : π → ℕ) (logp : π → R) {k : ℕ} {T δ : R}
    (hk : 1 ≤ k) (hp : ∀ p ∈ P, 0 ≤ logp p)
    (he : ∀ p ∈ P, ∀ v ∈ above p, 1 ≤ e v)
    (hdeg : ∀ p ∈ P, (∑ v ∈ above p, e v * f v) = k)
    (hrank : ∀ p ∈ P, rank p ≤ ∑ v ∈ above p, f v)
    (hdet : ∀ p ∈ P, k - rank p ≤ ord p)
    (hT : k * T = ∑ p ∈ P, ∑ v ∈ above p, (↑((e v - 1) * f v) : R) * logp p)
    (hδ : k * δ = ∑ p ∈ P, (ord p : R) * logp p) : T ≤ δ := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0 : R) < k)
  rw [hT, hδ]
  apply sum_le_sum
  intro p h
  rw [← sum_mul, ← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_right _ (hp p h)
  exact Nat.cast_le.mpr (local_ramification _ e f (he p h) (hdeg p h) (hrank p h) (hdet p h))

/-- An alternative using integral elements b_i forming a rational basis.
For each embedding j the positive part of log |j(b_i)| is u i j.
M denotes the column maximum. Only its attainment is needed here.
The determinant estimate is the logarithmic Leibniz bound. -/
theorem basis_discriminant (I : Finset ι) (E : Finset σ) (u : ι → σ → R)
    (M height : ι → R) {k D : ℕ} {H W logK logFact logDet δ : R}
    (hk : 1 ≤ k)
    (hdisc : (k : R) * δ ≤ 2 * logDet)
    (hdet : logDet ≤ logFact + ∑ i ∈ I, M i)
    (hfact : logFact ≤ k * logK)
    (hu : ∀ i ∈ I, ∀ j ∈ E, 0 ≤ u i j)
    (hmax : ∀ i ∈ I, ∃ j ∈ E, M i = u i j)
    (hheight : ∀ i ∈ I, (∑ j ∈ E, u i j) ≤ k * height i)
    (htotal : (∑ i ∈ I, height i) ≤ k * ((k : R) - 1) * ((D : R) + 1) * W * H) :
    δ ≤ 2 * logK + 2 * k * ((k : R) - 1) * ((D : R) + 1) * W * H := by
  have hk' : (0 : R) < k := Nat.cast_pos.mpr hk
  have he : (∑ i ∈ I, M i) ≤
      (k : R) * (k * ((k : R) - 1) * ((D : R) + 1) * W * H) := by
    calc
      _ ≤ ∑ i ∈ I, (k : R) * height i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨j, hj, hj'⟩ := hmax i hi
        rw [hj']
        apply le_trans (single_le_sum (hu i hi) hj)
        exact hheight i hi
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left htotal hk'.le
  apply le_of_mul_le_mul_left _ hk'
  apply le_trans hdisc
  apply le_trans (mul_le_mul_of_nonneg_left (hdet.trans (add_le_add hfact he)) two_pos.le)
  exact le_of_eq (by ring)

section Products

variable {F : Type*} [Monoid F]

/-- Greedy extension by a generator times an existing basis element.
The abstract linear-algebra inputs are independence after adjoining an
element outside the span, stability of a span under a linear operator
tested on the spanning family, and spanning by words in the generators.
No length restriction on the words in hgen is assumed. -/
theorem short_products [DecidableEq F] (G : Finset F) (indep : Finset F → Prop)
    (span : Finset F → F → Prop) {k : ℕ} (hk : 1 ≤ k)
    (hstart : indep {1}) (hmem : ∀ S, ∀ x ∈ S, span S x)
    (hext : ∀ S, indep S → ∀ x, ¬span S x → indep (insert x S))
    (hlinear : ∀ S, ∀ g ∈ G, (∀ x ∈ S, span S (g * x)) →
      ∀ y, span S y → span S (g * y))
    (hgen : ∀ S, indep S → S.card < k →
      ∃ w : List F, (∀ g ∈ w, g ∈ G) ∧ ¬span S w.prod) :
    ∃ S, indep S ∧ S.card = k ∧
      ∀ x ∈ S, ∃ w : List F, (∀ g ∈ w, g ∈ G) ∧ w.prod = x ∧ w.length ≤ k - 1 := by
  classical
  have build (n : ℕ) (hn : n < k) :
      ∃ S, indep S ∧ S.card = n+1 ∧ 1 ∈ S ∧
        ∀ x ∈ S, ∃ w : List F, (∀ g ∈ w, g ∈ G) ∧ w.prod = x ∧ w.length ≤ n := by
    induction n with
    | zero =>
      refine ⟨{1}, hstart, by simp, by simp, ?_⟩
      intro x hx
      exact ⟨[], by simp, by simp [mem_singleton.mp hx], by simp⟩
    | succ n ih =>
      obtain ⟨S, hs, hc, ho, hw⟩ := ih (by omega)
      obtain ⟨u, hu, hout⟩ := hgen S hs (by omega)
      have step : ∃ g ∈ G, ∃ x ∈ S, ¬span S (g * x) := by
        by_contra hh
        have closed (g : F) (hg : g ∈ G) : ∀ x ∈ S, span S (g * x) := by
          intro x hx
          exact Classical.byContradiction fun hz => hh ⟨g, hg, x, hx, hz⟩
        apply hout
        clear hout
        induction u with
        | nil => exact hmem S 1 ho
        | cons g u ih =>
          rw [List.prod_cons]
          have hg := hu g List.mem_cons_self
          apply hlinear S g hg (closed g hg)
          exact ih fun x hx => hu x (List.mem_cons_of_mem g hx)
      obtain ⟨g, hg, x, hx, hnew⟩ := step
      have hnot : g*x ∉ S := fun h => hnew (hmem S _ h)
      refine ⟨insert (g*x) S, hext S hs _ hnew, by rw [card_insert_of_notMem hnot, hc],
        mem_insert_of_mem ho, ?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · obtain ⟨w, h, he, hl⟩ := hw x hx
        exact ⟨g :: w, List.forall_mem_cons.mpr ⟨hg,h⟩, by rw [List.prod_cons, he],
          Nat.succ_le_succ hl⟩
      obtain ⟨w, h, he, hl⟩ := hw y hy
      exact ⟨w, h, he, Nat.le_succ_of_le hl⟩
  obtain ⟨S, hs, hc, _, hw⟩ := build (k-1) (by omega)
  exact ⟨S, hs, by omega, hw⟩

/-- Convert the word-length restriction into an individual height bound. -/
theorem product_height (G : Finset F) (height : F → R) {C : R} (hC : 0 ≤ C)
    (h1 : height 1 = 0) (hmul : ∀ x y, height (x*y) ≤ height x + height y)
    (hgen : ∀ g ∈ G, height g ≤ C)
    {x : F} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∃ w : List F, (∀ g ∈ w, g ∈ G) ∧ w.prod = x ∧ w.length ≤ k - 1) :
    height x ≤ ((k : R) - 1) * C := by
  have bound (u : List F) (hu : ∀ g ∈ u, g ∈ G) : height u.prod ≤ u.length * C := by
    induction u with
    | nil => simp [h1]
    | cons g u ih =>
      rw [List.forall_mem_cons] at hu
      rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      apply le_trans (hmul _ _)
      apply le_trans (add_le_add (hgen g hu.1) (ih hu.2))
      exact le_of_eq (by ring)
  obtain ⟨w, hg, rfl, hl⟩ := hw
  apply le_trans (bound w hg)
  have h : (w.length : R) ≤ (↑(k-1) : R) := Nat.cast_le.mpr hl
  rw [Nat.cast_sub hk, Nat.cast_one] at h
  exact mul_le_mul_of_nonneg_right h hC

/-- Sum the height bounds on the k products supplied by short_products. -/
theorem basis_height_sum (G S : Finset F) (height : F → R) {k D : ℕ} {W H : R}
    (hk : 1 ≤ k) (hS : S.card = k) (hC : 0 ≤ ((D : R) + 1) * W * H)
    (h1 : height 1 = 0) (hmul : ∀ x y, height (x*y) ≤ height x + height y)
    (hgen : ∀ g ∈ G, height g ≤ ((D : R) + 1) * W * H)
    (hw : ∀ x ∈ S, ∃ w : List F, (∀ g ∈ w, g ∈ G) ∧ w.prod = x ∧ w.length ≤ k - 1) :
    (∑ x ∈ S, height x) ≤ k * ((k : R) - 1) * ((D : R) + 1) * W * H := by
  calc
    _ ≤ ∑ _x ∈ S, ((k : R) - 1) * (((D : R) + 1) * W * H) :=
      sum_le_sum fun x hx => product_height G height hC h1 hmul hgen hk (hw x hx)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hS]; ring

end Products

/-- Arithmetic data attached to a separating coefficient vector. The sum
for the height of β is the triangle estimate, gauss is the height formula
for its primitive polynomial, and disc is discriminant divisibility for
the power basis of θ. None asserts a uniform discriminant bound. -/
structure PowerBasis (G : Finset ι) (E : Finset σ) [DecidableEq σ]
    (height : ι → R) (δ log2 logGrid : R) where
  hβ : R
  lc : R
  hθ : R
  posβ : σ → R
  posθ : σ → R
  diff : σ → σ → R
  combination : hβ ≤ (∑ i ∈ G, height i) + logGrid
  positive : ∀ p ∈ E, 0 ≤ posβ p
  gauss : (E.card : R) * hβ = lc + ∑ p ∈ E, posβ p
  scaling : hθ ≤ lc + hβ
  integral : (∑ p ∈ E, posθ p) = E.card * hθ
  triangle : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → diff p q ≤ log2 + posθ p + posθ q
  disc : (E.card : R) * δ ≤ pairSum E diff

/-- Section 4, primitive-element route. Retained generators distinguish
all embeddings. It suffices to have arithmetic data for the separating
vectors on the indicated finite grid. -/
theorem field_discriminant [DecidableEq σ] (G : Finset ι) (E : Finset σ)
    (x : ι → σ → K) (height : ι → R) {D : ℕ} {δ log2 logGrid W H : R}
    (hk : 1 ≤ E.card) (hkD : E.card ≤ D) (hG : G.card ≤ D) (hH : 1 ≤ H)
    (hW : 0 ≤ W) (h2 : 0 ≤ log2) (hg : 0 ≤ logGrid)
    (hheight : ∀ i ∈ G, height i ≤ W * H)
    (hsep : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → ∃ i ∈ G, x i p ≠ x i q)
    (arithmetic : ∀ c : ι → ℕ, (∀ i ∈ G, c i ≤ D^2) →
      (∀ p ∈ E, ∀ q ∈ E, p ≠ q →
        (∑ i ∈ G, (c i : K) * x i p) ≠ (∑ i ∈ G, (c i : K) * x i q)) →
      Nonempty (PowerBasis G E height δ log2 logGrid)) :
    δ ≤ D * (log2 + 2 * ((D : R) + 1) * (D * W + logGrid)) * H := by
  obtain ⟨c, hc, hs⟩ := separating_coefficients G E x hkD
  obtain ⟨P⟩ := arithmetic c hc fun p hp q hq h => hs p hp q hq (hsep p hp q hq h)
  have hcomb : P.hβ ≤ D * W * H + logGrid := by
    apply le_trans P.combination
    apply add_le_add _ le_rfl
    apply le_trans (sum_le_sum hheight)
    rw [sum_const, nsmul_eq_mul, mul_assoc (D : R)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hG)
      (mul_nonneg hW (zero_le_one.trans hH))
  have hlc : P.lc ≤ E.card * P.hβ := by
    rw [P.gauss]
    exact le_add_of_nonneg_right (sum_nonneg P.positive)
  exact uniform_discriminant hk hkD hH hW h2 hg hcomb hlc P.scaling
    (conjugate_discriminant E P.posθ P.diff hk P.disc P.triangle P.integral.le)

end MortFieldCost

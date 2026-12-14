import OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical
import MS.Height

/-!
# Absolute heights and radicals on finite sets of places

All infinite places are included. The finite places may be enlarged at
will once the coordinates are units outside the chosen set.
-/

namespace MortAbsolute
open NumberField Finset OAI.NumberTheory.Vojta.Unbounded
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

/-- The finite set of places in an application always contains all
infinite places. The logarithms include both multiplicity and degree. -/
abbrev Place (K : Type) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K

def abv : Place K → AbsoluteValue K ℝ
  | .inl w => w.val
  | .inr v => v.val

def mult : Place K → ℕ
  | .inl w => w.mult
  | .inr _ => 1

def wlog (v : Place K) (x : K) : ℝ :=
  (mult v : ℝ) * Real.log (abv v x) / Module.finrank ℚ K

def mass : Place K → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) / Module.finrank ℚ K

lemma degree_pos : 0 < (Module.finrank ℚ K : ℝ) :=
  Nat.cast_pos.mpr Module.finrank_pos

lemma mass_nn (v : Place K) : 0 ≤ mass v := by
  cases v with
  | inl => exact le_rfl
  | inr v =>
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
      (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)) degree_pos.le

def places (S : Finset (FinitePlace K)) (bad : FinitePlace K → Bool) :
    Morton.Places K ℝ (Place K) where
  V := univ.disjSum S
  log := wlog
  mass := mass
  bad := Sum.elim (fun _ => false) bad
  mass_nn := mass_nn
  one := by intro v; simp [wlog]
  neg := by intro v x; simp [wlog]
  inv := by intro v x _; simp [wlog, map_inv₀, Real.log_inv, neg_div]
  mul := by
    intro v x y hx hy
    simp only [wlog, map_mul, Real.log_mul ((abv v).pos hx).ne' ((abv v).pos hy).ne',
      mul_add, add_div]

def Covered (S : Finset (FinitePlace K)) (xs : List K) : Prop :=
  ∀ v ∉ S, ∀ x ∈ xs, v x = 1

/-- The finite-prime support of any finite collection of nonzero elements
can be included at once. -/
theorem exists_support (xs : List K) (hn : ∀ x ∈ xs, x ≠ 0) :
    ∃ S : Finset (FinitePlace K), Covered S xs := by
  induction xs with
  | nil => exact ⟨∅, by simp [Covered]⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hn
    obtain ⟨S, hS⟩ := ih hn.2
    have hfin : (Function.mulSupport (fun v : FinitePlace K => v x)).Finite :=
      FinitePlace.hasFiniteMulSupport hn.1
    refine ⟨hfin.toFinset ∪ S, ?_⟩
    intro v hv y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · by_contra he
      exact hv (mem_union_left _ (hfin.mem_toFinset.mpr he))
    · exact hS v (fun h => hv (mem_union_right _ h)) y hy

variable (S : Finset (FinitePlace K)) (bad : FinitePlace K → Bool)

lemma log_zero (v : Place K) : (places S bad).log v 0 = 0 := by
  simp [places, wlog]

lemma finite_log (v : FinitePlace K) (x : K) :
    (places S bad).log (.inr v) x = Real.log (v x) / Module.finrank ℚ K := by
  simp [places, wlog, abv, mult, FinitePlace.coe_apply]

lemma finite_abs_one (v : FinitePlace K) (x : K) :
    v x = 1 ↔ v.maximalIdeal.valuation K x = 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _ (HeightOneSpectrum.one_lt_absNorm_nnreal _).ne'

lemma finite_log_zero (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    (places S bad).log (.inr v) x = 0 ↔ v.maximalIdeal.valuation K x = 1 := by
  rw [finite_log, div_eq_zero_iff, or_iff_left degree_pos.ne', ← finite_abs_one]
  constructor
  · intro h
    exact Real.log_injOn_pos (FinitePlace.pos_iff.mpr hx) (show (0:ℝ) < 1 from zero_lt_one)
      (h.trans Real.log_one.symm)
  · intro h
    rw [h, Real.log_one]

variable {n : ℕ}

private lemma equal_valuations (v : FinitePlace K) (a : Fin n → K)
    (hn : ∀ i, a i ≠ 0) (hm : -1 ∈ List.ofFn a) :
    (∀ i j, v.maximalIdeal.valuation K (a i) = v.maximalIdeal.valuation K (a j)) ↔
      ∀ x ∈ List.ofFn a, (places S bad).log (.inr v) x = 0 := by
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
  constructor
  · intro h x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [finite_log_zero S bad v (hn i), h i k, hk, ← finite_abs_one]
    simp
  · intro h i j
    have h1 (l : Fin n) := (finite_log_zero S bad v (hn l)).mp
      (h (a l) (List.mem_ofFn.mpr ⟨l, rfl⟩))
    exact (h1 i).trans (h1 j).symm

private def radicalAt {ι : Type} (a : ι → K) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℝ :=
  if ∀ i j, v.valuation K (a i) = v.valuation K (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ K

private lemma finite_radical (v : FinitePlace K) (a : Fin n → K)
    (hn : ∀ i, a i ≠ 0) (hm : -1 ∈ List.ofFn a) :
    radicalAt a (FinitePlace.equivHeightOneSpectrum v) =
      (places S bad).radAt (.inr v) (List.ofFn a) := by
  simp only [radicalAt, FinitePlace.equivHeightOneSpectrum_apply, Morton.Places.radAt,
    equal_valuations S bad v a hn hm]
  rfl

/-- The coordinate -1 forces a common valuation to equal one. Thus a prime
appears in the projective radical exactly when some coordinate is a nonunit. -/
theorem radical_eq (a : Fin n → K) (hn : ∀ i, a i ≠ 0) (hm : -1 ∈ List.ofFn a)
    (hc : Covered S (List.ofFn a)) :
    radical a = (places S bad).rad (List.ofFn a) := by
  let f := fun v : FinitePlace K => (places S bad).radAt (.inr v) (List.ofFn a)
  have hs : Function.support f ⊆ ↑S := by
    intro v hv
    by_contra h
    apply hv
    unfold f Morton.Places.radAt
    apply ite_eq_left
    intro x hx
    rw [finite_log, hc v h x hx, Real.log_one, zero_div]
  have hi (w : InfinitePlace K) : (places S bad).radAt (.inl w) (List.ofFn a) = 0 := by
    simp [Morton.Places.radAt, places, mass]
  have lhs : radical a = ∑ᶠ v, radicalAt a v := by
    unfold radical radicalAt
    rfl
  rw [lhs, Morton.Places.rad]
  change _ = ∑ v ∈ (univ : Finset (InfinitePlace K)).disjSum S, (places S bad).radAt v (List.ofFn a)
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum, sum_disjSum]
  simp only [finite_radical S bad _ a hn hm, hi, sum_const_zero, zero_add]
  exact finsum_eq_sum_of_support_subset f hs

private lemma max_le_of_all (v : Place K) (xs : List K) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ x ∈ xs, (places S bad).log v x ≤ r) :
    (places S bad).localMax v xs ≤ r := by
  induction xs with
  | nil => exact hr
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    exact max_le h.1 (ih h.2)

/-- The artificial zero in `localMax` is attained at the entry -1. -/
lemma max_eq (v : Place K) (a : Fin n → K) (hn : ∀ i, a i ≠ 0)
    (hm : -1 ∈ List.ofFn a) :
    (places S bad).localMax v (List.ofFn a) =
      (mult v : ℝ) * Real.log (⨆ i, abv v (a i)) / Module.finrank ℚ K := by
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
  let _ : Nonempty (Fin n) := ⟨k⟩
  obtain ⟨j, hj⟩ := (Finite.isGreatest_ciSup (fun i => abv v (a i))).1
  have h1 : (1 : ℝ) ≤ ⨆ i, abv v (a i) := by
    have h := Finite.le_ciSup (fun i => abv v (a i)) k
    simpa only [hk, AbsoluteValue.map_neg, map_one] using h
  apply le_antisymm
  · apply max_le_of_all S bad v _ _
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)) degree_pos.le)
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log ((abv v).pos (hn i)) (Finite.le_ciSup (fun l => abv v (a l)) i))
      (Nat.cast_nonneg _)) degree_pos.le
  · rw [← hj]
    exact (places S bad).local_dominates v _ (a j) (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- A supported product over the infinite and finite places, with
multiplicities, becomes the sum of the normalized logarithms. -/
lemma log_product (f : Place K → ℝ) (hpos : ∀ v, 0 < f v)
    (hf : ∀ v ∉ S, f (.inr v) = 1) :
    Real.log ((∏ w : InfinitePlace K, f (.inl w) ^ w.mult) *
      ∏ᶠ v : FinitePlace K, f (.inr v)) / Module.finrank ℚ K =
      ∑ v ∈ univ.disjSum S, (mult v : ℝ) * Real.log (f v) / Module.finrank ℚ K := by
  have hs : Function.mulSupport (fun v : FinitePlace K => f (.inr v)) ⊆ ↑S := by
    intro v hv
    exact Classical.byContradiction (fun h => hv (hf v h))
  have ha (w : InfinitePlace K) (_ : w ∈ univ) : f (.inl w) ^ w.mult ≠ 0 :=
    pow_ne_zero _ (hpos _).ne'
  have hb (v : FinitePlace K) (_ : v ∈ S) : f (.inr v) ≠ 0 := (hpos _).ne'
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, Real.log_mul (prod_ne_zero_iff.mpr ha)
    (prod_ne_zero_iff.mpr hb), Real.log_prod ha, Real.log_prod hb,
    add_div, sum_div, sum_div, sum_disjSum]
  simp only [Real.log_pow, mult, Nat.cast_one, one_mul]

/-- Identification with the absolute projective height in the pinned
higher-abc statement. Every coordinate is nonzero as required there. -/
theorem tupleHeight_eq (a : Fin n → K) (hn : ∀ i, a i ≠ 0) (hm : -1 ∈ List.ofFn a)
    (hc : Covered S (List.ofFn a)) :
    tupleHeight a = (places S bad).ht (List.ofFn a) := by
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
  let _ : Nonempty (Fin n) := ⟨k⟩
  have ha : a ≠ 0 := fun h => hn k (congrFun h k)
  let f := fun v : Place K => ⨆ i, abv v (a i)
  have hpos (v : Place K) : 0 < f v :=
    lt_of_lt_of_le ((abv v).pos (hn k)) (Finite.le_ciSup (fun i => abv v (a i)) k)
  have hf (v : FinitePlace K) (hv : v ∉ S) : f (.inr v) = 1 := by
    obtain ⟨j, hj⟩ := (Finite.isGreatest_ciSup (fun i => v (a i))).1
    exact hj.symm.trans (hc v hv _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  rw [tupleHeight, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq ha]
  apply (log_product S f hpos hf).trans
  apply sum_congr rfl
  intro v _
  exact (max_eq S bad v a hn (List.mem_ofFn.mpr ⟨k, hk⟩)).symm

/-- Weighted product formula on any finite support large enough for x. -/
theorem balance {x : K} (hx : x ≠ 0) (hs : ∀ v ∉ S, v x = 1) :
    ∑ v ∈ (places S bad).V, (places S bad).log v x = 0 := by
  have h := log_product S (fun v => abv v x) (fun v => (abv v).pos hx) hs
  rw [show (∏ w : InfinitePlace K, abv (.inl w) x ^ w.mult) *
      ∏ᶠ v : FinitePlace K, abv (.inr v) x = 1 from NumberField.prod_abs_eq_one hx,
    Real.log_one, zero_div] at h
  exact h.symm

/-- The condition used on the chart in the higher-abc specialization. -/
def Chart (xs : List K) : Prop := -1 ∈ xs ∧ Covered S xs

theorem comparisons (a : Fin n → K) (hn : ∀ i, a i ≠ 0) (hc : Chart S (List.ofFn a)) :
    (places S bad).ht (List.ofFn a) ≤ tupleHeight a ∧
    radical a ≤ (places S bad).rad (List.ofFn a) :=
  ⟨(tupleHeight_eq S bad a hn hc.1 hc.2).symm.le, (radical_eq S bad a hn hc.1 hc.2).le⟩

/-- A simultaneous support can be enlarged by any prescribed finite set
of primes, for example those dividing a resultant. -/
theorem cover_family (A : Finset (List K)) (hn : ∀ xs ∈ A, ∀ x ∈ xs, x ≠ 0) :
    ∃ T : Finset (FinitePlace K), S ⊆ T ∧ ∀ xs ∈ A, Covered T xs := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S, Subset.rfl, by simp⟩
  | @insert xs A _ ih =>
    obtain ⟨U, hu⟩ := exists_support xs (hn xs (mem_insert_self _ _))
    obtain ⟨T, ht, hT⟩ := ih (fun ys hy => hn ys (mem_insert_of_mem hy))
    refine ⟨T ∪ U, ht.trans subset_union_left, ?_⟩
    intro ys hy v hv
    rcases mem_insert.mp hy with rfl | hy
    · exact hu v fun h => hv (mem_union_right _ h)
    · exact hT ys hy v fun h => hv (mem_union_left _ h)

private lemma max_log (v : Place K) {x : K} (hx : x ≠ 0) :
    (mult v : ℝ) * Real.log (max (abv v x) 1) / Module.finrank ℚ K =
      max ((places S bad).log v x) 0 := by
  change _ = max (wlog v x) 0
  unfold wlog
  rcases le_total (abv v x) 1 with h | h
  · rw [max_eq_right h, Real.log_one, mul_zero, zero_div, max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (Real.log_nonpos ((abv v).pos hx).le h)) degree_pos.le
  · rw [max_eq_left h, max_eq_left]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h)) degree_pos.le

/-- The scalar height `h2` is exactly twice the absolute log height.
The product formula converts absolute values into positive parts. -/
theorem h2_eq {x : K} (hx : x ≠ 0) (hs : ∀ v ∉ S, v x = 1) :
    (places S bad).h2 x = 2 * (Height.logHeight₁ x / Module.finrank ℚ K) := by
  let f : Place K → ℝ := fun v => max (abv v x) 1
  have hpos (v : Place K) : 0 < f v := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf (v : FinitePlace K) (hv : v ∉ S) : f (.inr v) = 1 := by
    change max (v x) 1 = 1
    rw [hs v hv, max_self]
  have he : Height.logHeight₁ x / Module.finrank ℚ K =
      ∑ v ∈ (places S bad).V, max ((places S bad).log v x) 0 := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq]
    apply (log_product S f hpos hf).trans
    exact sum_congr rfl fun v _ => max_log S bad v hx
  have habs (a : ℝ) : |a| = 2 * max a 0 - a := by
    rcases le_total a 0 with h|h
    · rw [abs_of_nonpos h, max_eq_right h, mul_zero, zero_sub]
    · rw [abs_of_nonneg h, max_eq_left h, two_mul, add_sub_cancel_right]
  simp only [Morton.Places.h2, habs, sum_sub_distrib, ← mul_sum, balance S bad hx hs,
    sub_zero, he]

/-- One enlargement of the support handles every length and every sign
pattern drawn from a fixed finite set of regular cross-ratios. -/
theorem cover_relations (U : Finset K) (hr : ∀ z ∈ U, Morton.regular z) :
    ∃ T : Finset (FinitePlace K), S ⊆ T ∧
      (∀ v ∉ T, ∀ z ∈ U, v z = 1) ∧
      ∀ zs : List K, (∀ z ∈ zs, z ∈ U) →
        ∀ b : List Bool, Chart T (Morton.relation (Morton.oriented b zs)) := by
  have hn : ∀ xs ∈ U.image (fun z => [z, 1-z]), ∀ x ∈ xs, x ≠ 0 := by
    intro xs hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨(hr z hz).1, sub_ne_zero.mpr (hr z hz).2.symm⟩
  obtain ⟨T, hT, hcov⟩ := cover_family S _ hn
  have hu (v : FinitePlace K) (hv : v ∉ T) (z : K) (hz : z ∈ U) :
      v z = 1 ∧ v (1-z) = 1 := by
    have h := hcov [z, 1-z] (mem_image_of_mem _ hz) v hv
    exact ⟨h z (by simp), h (1-z) (by simp)⟩
  refine ⟨T, hT, fun v hv z hz => (hu v hv z hz).1, ?_⟩
  intro zs hzs b
  refine ⟨by simp [Morton.relation, Morton.parts], ?_⟩
  intro v hv x hx
  let M := places T (fun _ => false)
  have hreg : ∀ z ∈ zs, Morton.regular z := fun z hz => hr z (hzs z hz)
  have hunit : ∀ z ∈ zs, M.unitAt (.inr v) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hu v hv z (hzs z hz)
    simp [M, Morton.Places.unitAt, finite_log, h1, h2]
  have hs := M.sign_unit hreg hunit b
  have hreg' := Morton.oriented_regular (b := b) hreg
  rw [finite_abs_one, ← finite_log_zero T (fun _ => false) v (Morton.relation_ne hreg' x hx)]
  change M.log (.inr v) x = 0
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · rw [M.neg, M.one]
    · exact M.unit_diff _ _ hreg' hs 1 one_ne_zero (M.one _) x hx
  · rw [List.mem_singleton.mp hx]
    exact M.unit_prod _ _ hreg' hs

end
end MortAbsolute

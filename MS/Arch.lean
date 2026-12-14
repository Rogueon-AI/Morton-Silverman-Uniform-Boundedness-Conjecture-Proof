import MS.Local
import MS.Absolute

/-!
# Weighted local estimates over a number field

Infinite places pay their multiplicity times log of the number of terms.
At finite places the ultrametric inequality removes this contribution.
-/

namespace MortAbsolute
open NumberField Finset Morton
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable (S : Finset (FinitePlace K)) (bad : FinitePlace K → Bool)

def weight (v : Place K) : ℝ := (mult v : ℝ) / Module.finrank ℚ K

def arch : Place K → ℝ
  | .inl w => (w.mult : ℝ) / Module.finrank ℚ K
  | .inr _ => 0

def logNat (n : ℕ) : ℝ := Real.log n

def maxNorm (v : Place K) (Y : K × K) := max (abv v Y.1) (abv v Y.2)

def logNorm (v : Place K) (Y : K × K) := weight v * Real.log (maxNorm v Y)

lemma weight_pos (v : Place K) : 0 < weight v := by
  apply div_pos _ degree_pos
  apply Nat.cast_pos.mpr
  cases v with
  | inl w => exact InfinitePlace.mult_pos
  | inr v => exact Nat.zero_lt_one

lemma log_eq (v : Place K) (x : K) :
    (places S bad).log v x = weight v * Real.log (abv v x) := by
  rw [weight, div_mul_eq_mul_div]
  rfl

lemma arch_sum : ∑ v ∈ (places S bad).V, arch v = 1 := by
  change ∑ v ∈ (univ : Finset (InfinitePlace K)).disjSum S, arch v = 1
  rw [sum_disjSum]
  simp only [arch, sum_const_zero, add_zero, ← sum_div, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, div_self degree_pos.ne']

lemma arch_out (v : Place K) (hv : v ∉ (places S bad).V) : arch v = 0 := by
  cases v with
  | inl w => exact (hv (inl_mem_disjSum.mpr (mem_univ w))).elim
  | inr v => rfl

lemma coord (v : Place K) (Y : K × K) :
    (Y.1 ≠ 0 → (places S bad).log v Y.1 ≤ logNorm v Y) ∧
    (Y.2 ≠ 0 → (places S bad).log v Y.2 ≤ logNorm v Y) := by
  rw [log_eq, log_eq]
  exact ⟨fun h => mul_le_mul_of_nonneg_left
    (Real.log_le_log ((abv v).pos h) (le_max_left _ _)) (weight_pos v).le,
    fun h => mul_le_mul_of_nonneg_left
    (Real.log_le_log ((abv v).pos h) (le_max_right _ _)) (weight_pos v).le⟩

omit [NumberField K] in
private lemma sum_infinite (w : InfinitePlace K) (l : List K) {r : ℝ}
    (h : ∀ x ∈ l, w x ≤ r) : w l.sum ≤ l.length * r := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (_ * r) r]
    exact (w.val.add_le x xs.sum).trans (add_le_add h.1 (ih h.2))

private lemma sum_finite (v : FinitePlace K) (l : List K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ l, v x ≤ r) : v l.sum ≤ r := by
  induction l with
  | nil => simpa using hr
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons]
    exact (v.add_le x xs.sum).trans (max_le h.1 (ih h.2))

theorem triangle : Interpolation.Triangle (places S bad) (fun v n => arch v * logNat n) := by
  constructor
  intro v l u hs h
  let r := Real.exp (u / weight v)
  have hr : 0 < r := Real.exp_pos _
  have hu : weight v * Real.log r = u := by
    rw [show r = Real.exp _ from rfl, Real.log_exp, mul_div_cancel₀ _ (weight_pos v).ne']
  have hterm (x : K) (hx : x ∈ l) : abv v x ≤ r := by
    by_cases hz : x = 0
    · rw [hz, map_zero]
      exact hr.le
    have ht := h x hx hz
    rw [log_eq] at ht
    calc
      abv v x = Real.exp (Real.log (abv v x)) := (Real.exp_log ((abv v).pos hz)).symm
      _ ≤ r := Real.exp_le_exp.mpr ((le_div_iff₀' (weight_pos v)).mpr ht)
  rw [log_eq]
  have hls := (abv v).pos hs
  cases v with
  | inr v =>
    rw [arch, zero_mul, zero_add, ← hu]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hls (sum_finite v l hr.le hterm)) (weight_pos _).le
  | inl w =>
    have hlen : 0 < (l.length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_iff.mpr (fun he => hs (by simp [he])))
    have htotal := Real.log_le_log hls (sum_infinite w l hterm)
    rw [Real.log_mul hlen.ne' hr.ne'] at htotal
    refine (mul_le_mul_of_nonneg_left htotal (weight_pos (.inl w)).le).trans ?_
    rw [mul_add, hu]
    exact le_rfl

/-- All numerical local laws needed by the digit and interpolation determinants. -/
def laws : Local.Laws (places S bad) where
  norm := logNorm
  arch := arch
  logNat := logNat
  arch_nn := by
    intro v _
    cases v with
    | inl w => exact (weight_pos (.inl w)).le
    | inr v => exact le_rfl
  arch_sum := arch_sum S bad
  finite := by
    intro v _ hm
    cases v with
    | inl w => exact (hm rfl).elim
    | inr v => rfl
  coord := fun v _ Y => coord S bad v Y
  log_one := by simp [logNat]
  log_mul := by
    intro i j hi hj
    rw [logNat, Nat.cast_mul]
    exact Real.log_mul (Nat.cast_pos.mpr hi).ne' (Nat.cast_pos.mpr hj).ne'
  log_mono := fun _ _ hi hj => Real.log_le_log (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr hj)
  log_le := fun n _ => Real.log_le_self (Nat.cast_nonneg n)
  triangle := triangle S bad

theorem product_formula : Interpolation.ProductFormula (places S bad) := by
  intro x hx
  obtain ⟨T, hT⟩ := exists_support [x] (by simp [hx])
  have hs (v : FinitePlace K) (hv : v ∉ T) : v x = 1 := hT v hv x (by simp)
  refine ⟨(places T bad).V, ?_, balance T bad hx hs⟩
  intro v hv
  cases v with
  | inl w => exact (hv (inl_mem_disjSum.mpr (mem_univ w))).elim
  | inr v =>
    rw [finite_log, hs v (fun h => hv (inr_mem_disjSum.mpr h)), Real.log_one, zero_div]

/-- At a finite place the logarithm is an integral multiple of the
prime mass, by the definition of the ideal-normalized absolute value. -/
lemma log_integral_multiple (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, (places S bad).log (.inr v) x = (places S bad).mass (.inr v) * (m : ℝ) := by
  have hn := (v.maximalIdeal.valuation K).ne_zero_iff.mpr hx
  refine ⟨((v.maximalIdeal.valuation K) x).log, ?_⟩
  rw [finite_log, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hn, NNReal.coe_zpow, Real.log_zpow]
  change _ = mass (.inr v) * _
  rw [mass, NNReal.coe_natCast, div_mul_eq_mul_div, mul_comm]

lemma mass_pos (v : FinitePlace K) : 0 < (places S bad).mass (.inr v) :=
  div_pos (Real.log_pos (Nat.one_lt_cast.mpr
    (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))) degree_pos

/-- Nonzero integral inputs have a nonnegative order, including order zero
for units. -/
theorem log_order (v : FinitePlace K) {x : K} (hx : x ≠ 0) (h : v x ≤ 1) :
    ∃ n : ℕ, (places S bad).log (.inr v) x = -((places S bad).mass (.inr v) * (n : ℝ)) := by
  obtain ⟨m, he⟩ := log_integral_multiple S bad v hx
  have hnon : (places S bad).log (.inr v) x ≤ 0 := by
    rw [finite_log]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.val.nonneg x) h) degree_pos.le
  have hm : m ≤ 0 := by
    apply (Int.cast_nonpos (R := ℝ)).mp
    apply le_of_mul_le_mul_left _ (mass_pos S bad v)
    rw [mul_zero, ← he]
    exact hnon
  refine ⟨(-m).toNat, ?_⟩
  rw [he, ← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr hm),
    Int.cast_neg, mul_neg, neg_neg]

theorem log_order_pos (v : FinitePlace K) {x : K} (hx : x ≠ 0) (h : v x < 1) :
    ∃ n : ℕ, 1 ≤ n ∧
      (places S bad).log (.inr v) x = -((places S bad).mass (.inr v) * (n : ℝ)) := by
  obtain ⟨n, hn⟩ := log_order S bad v hx h.le
  refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
  intro he
  have hneg : (places S bad).log (.inr v) x < 0 := by
    rw [finite_log]
    exact div_neg_of_neg_of_pos (Real.log_neg (FinitePlace.pos_iff.mpr hx) h) degree_pos
  rw [hn, he, Nat.cast_zero, mul_zero, neg_zero] at hneg
  exact (lt_irrefl _ hneg)

def pivot (v : Place K) (Y : K × K) : K :=
  if abv v Y.2 ≤ abv v Y.1 then Y.1 else Y.2

lemma pivot_eq (v : Place K) (Y : K × K) : abv v (pivot v Y) = maxNorm v Y := by
  unfold pivot maxNorm
  split
  · rename_i h
    exact (max_eq_left h).symm
  · rename_i h
    exact (max_eq_right (le_of_not_ge h)).symm

lemma maxNorm_pos (v : Place K) {Y : K × K} (h : Y ≠ (0, 0)) : 0 < maxNorm v Y := by
  by_cases h1 : Y.1 = 0
  · have h2 : Y.2 ≠ 0 := fun he => h (Prod.ext h1 he)
    exact lt_of_lt_of_le ((abv v).pos h2) (le_max_right _ _)
  · exact lt_of_lt_of_le ((abv v).pos h1) (le_max_left _ _)

lemma pivot_ne (v : Place K) {Y : K × K} (h : Y ≠ (0, 0)) : pivot v Y ≠ 0 := by
  apply (abv v).pos_iff.mp
  rw [pivot_eq]
  exact maxNorm_pos v h

def primitiveScalar (v : Place K) (Y : K × K) := (pivot v Y)⁻¹

lemma scalar_ne (v : Place K) {Y : K × K} (h : Y ≠ (0, 0)) : primitiveScalar v Y ≠ 0 :=
  inv_ne_zero (pivot_ne v h)

theorem primitive (v : Place K) {Y : K × K} (h : Y ≠ (0, 0)) :
    (places S bad).log v (primitiveScalar v Y) = -(laws S bad).norm v Y := by
  rw [primitiveScalar, (places S bad).inv v _ (pivot_ne v h), log_eq, pivot_eq]
  rfl

open MortBasis

/-- Ultrametricity makes every primitive wedge integral, including
when either projective point has a zero coordinate. -/
lemma wedge_integral (v : FinitePlace K) {Y Z : K × K}
    (hy : Y ≠ (0, 0)) (hz : Z ≠ (0, 0)) :
    v (primitiveScalar (.inr v) Y * primitiveScalar (.inr v) Z * wedge Y Z) ≤ 1 := by
  have hpair : v (wedge Y Z) ≤ maxNorm (.inr v) Y * maxNorm (.inr v) Z := by
    rw [wedge, sub_eq_add_neg]
    apply (v.add_le _ _).trans
    rw [map_neg_eq_map, map_mul, map_mul]
    exact max_le
      (mul_le_mul (le_max_left _ _) (le_max_right _ _) (v.val.nonneg _) (maxNorm_pos _ hy).le)
      (mul_le_mul (le_max_right _ _) (le_max_left _ _) (v.val.nonneg _) (maxNorm_pos _ hy).le)
  have hs (W : K × K) :
      v (primitiveScalar (.inr v) W) = (maxNorm (.inr v) W)⁻¹ := by
    rw [primitiveScalar, map_inv₀, ← pivot_eq]
    rfl
  rw [map_mul, map_mul, hs, hs, ← mul_inv, inv_mul_le_iff₀
    (mul_pos (maxNorm_pos _ hy) (maxNorm_pos _ hz)), mul_one]
  exact hpair

private lemma exists_order (v : Place K) {Y Z : K × K}
    (hy : Y ≠ (0, 0)) (hz : Z ≠ (0, 0)) (hne : wedge Y Z ≠ 0)
    (hg : Local.good (places S bad) v) :
    ∃ n : ℕ, (places S bad).log v (primitiveScalar v Y * primitiveScalar v Z * wedge Y Z)
      = -((places S bad).mass v * (n : ℝ)) := by
  cases v with
  | inl w => exact (hg.2 rfl).elim
  | inr v =>
    exact log_order S bad v
      (mul_ne_zero (mul_ne_zero (scalar_ne _ hy) (scalar_ne _ hz)) hne) (wedge_integral v hy hz)

/-- A concrete order function on pairs, zero on pairs outside the
domain of the collision calculation. -/
def order (v : Place K) (Y Z : K × K) : ℕ :=
  if h : (Y ≠ (0, 0) ∧ Z ≠ (0, 0) ∧ wedge Y Z ≠ 0 ∧ Local.good (places S bad) v)
    then Classical.choose (exists_order S bad v h.1 h.2.1 h.2.2.1 h.2.2.2)
    else 0

theorem valuation (v : Place K) {Y Z : K × K}
    (hy : Y ≠ (0, 0)) (hz : Z ≠ (0, 0)) (hne : wedge Y Z ≠ 0)
    (hg : Local.good (places S bad) v) :
    (places S bad).log v (primitiveScalar v Y * primitiveScalar v Z * wedge Y Z)
      = -((places S bad).mass v * (order S bad v Y Z : ℝ)) := by
  rw [order, dite_eq_left (show Y ≠ (0, 0) ∧ Z ≠ (0, 0) ∧ wedge Y Z ≠ 0 ∧
    Local.good (places S bad) v from ⟨hy, hz, hne, hg⟩)]
  exact Classical.choose_spec (exists_order S bad v hy hz hne hg)

/-- The maximum for a projective tuple is attained by a nonzero entry
at every place. A single finite set supports all the selected entries. -/
theorem select_coordinates {ι : Type} [Fintype ι] (x : ι → K) (hx : x ≠ 0) :
    ∃ (W : Finset (Place K)) (j : Place K → ι),
      (∀ v, x (j v) ≠ 0) ∧
      (∀ v ∉ W, (places S bad).log v (x (j v)) = 0) ∧
      Height.logHeight x / (Module.finrank ℚ K : ℝ) =
        ∑ v ∈ W, (places S bad).log v (x (j v)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxi : x i ≠ 0 := hi
  let _ : Nonempty ι := ⟨i⟩
  let g := fun v : Place K => ⨆ k, abv v (x k)
  have hpos (v : Place K) : 0 < g v :=
    lt_of_lt_of_le ((abv v).pos hxi) (Finite.le_ciSup (fun k => abv v (x k)) i)
  have hj (v : Place K) : ∃ k, abv v (x k) = g v :=
    (Finite.isGreatest_ciSup (fun k => abv v (x k))).1
  choose j hj using hj
  have hn (v : Place K) : x (j v) ≠ 0 := (abv v).pos_iff.mp (by rw [hj]; exact hpos _)
  let A := (univ.image x).filter (· ≠ 0)
  obtain ⟨T, hT⟩ := exists_support A.toList (fun _ h =>
    (mem_filter.mp (mem_toList.mp h)).2)
  have hout (v : FinitePlace K) (hv : v ∉ T) : g (.inr v) = 1 := by
    rw [← hj]
    exact hT v hv _ (mem_toList.mpr (mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_univ _), hn (.inr v)⟩))
  refine ⟨(places T bad).V, j, hn, ?_, ?_⟩
  · intro v hv
    rw [log_eq, hj]
    cases v with
    | inl w => exact (hv (inl_mem_disjSum.mpr (mem_univ w))).elim
    | inr v =>
      rw [hout v (fun h => hv (inr_mem_disjSum.mpr h)), Real.log_one, mul_zero]
  · rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
    apply (log_product T g hpos hout).trans
    apply sum_congr rfl
    intro v _
    rw [log_eq, hj, weight, div_mul_eq_mul_div]

/-- The lower bound in projective coefficient height suffices for
interpolation. This includes changes that send a point to infinity. -/
theorem minimum_height {d : ℕ} (hd : 1 ≤ d) {F : K × K → K × K}
    (hF : Sylvester (d-1) F) {H : ℝ}
    (hmin : ∀ (M : Interpolation.Change K) (a b : ℕ → K),
      Interpolation.pair d a b = M.conjugate F →
      H - 1 ≤ Height.logHeight (fun i : Bool × Fin (d+1) =>
        Interpolation.coeff a b (i.1, i.2.val)) / (Module.finrank ℚ K : ℝ)) :
    Interpolation.MinimumHeight (places S bad) F d H := by
  cases d with
  | zero => omega
  | succ d =>
    intro M a b h
    have hs : Sylvester d (Interpolation.pair (d+1) a b) := by
      rw [h]
      exact M.sylvester hF
    let x := fun i : Bool × Fin (d+2) => Interpolation.coeff a b (i.1, i.2.val)
    have hx : x ≠ 0 := by
      obtain ⟨j, hj, hne⟩ := Interpolation.pivot_exists hs
      exact fun he => hne (congrFun he (j.1, ⟨j.2, mem_range.mp (mem_product.mp hj).2⟩))
    obtain ⟨W, j, hn, ho, he⟩ := select_coordinates S bad x hx
    refine ⟨W, fun v => ((j v).1, (j v).2.val), ?_, ho, (hmin M a b h).trans he.le⟩
    intro v
    refine ⟨mem_product.mpr ⟨?_, mem_range.mpr (j v).2.isLt⟩, hn v⟩
    cases (j v).1 <;> simp

/-- A pair with one zero coordinate is allowed. Outside the chosen
finite set the pair only needs to have unit maximum norm. -/
theorem pair_height {Y : K × K} (hy : Y ≠ (0, 0))
    (hs : ∀ v ∉ S, max (v Y.1) (v Y.2) = 1) :
    (∑ v ∈ (places S bad).V, (laws S bad).norm v Y) =
      Height.logHeight ![Y.1, Y.2] / (Module.finrank ℚ K : ℝ) := by
  let x : Fin 2 → K := ![Y.1, Y.2]
  have hx : x ≠ 0 := fun h => hy (Prod.ext (congrFun h 0) (congrFun h 1))
  let g := fun v : Place K => ⨆ i, abv v (x i)
  have hg (v : Place K) : g v = maxNorm v Y := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finite.le_ciSup (fun i => abv v (x i)) 0)
        (Finite.le_ciSup (fun i => abv v (x i)) 1)
  have hpos (v : Place K) : 0 < g v := by rw [hg]; exact maxNorm_pos _ hy
  have hout (v : FinitePlace K) (hv : v ∉ S) : g (.inr v) = 1 := by
    rw [hg]
    exact hs v hv
  symm
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  apply (log_product S g hpos hout).trans
  apply sum_congr rfl
  intro v _
  change _ = logNorm v Y
  rw [hg, logNorm, weight, div_mul_eq_mul_div]

end
end MortAbsolute

import MS.Estimate

/-!
# Good reduction and bad-place cost

The same signed Sylvester determinant controls the primitive norm at a
good place and the total radical cost of bad places. No integral choice
of a global lift is made.
-/
namespace Morton.Reduction
open Finset MortBasis Interpolation OneStep
noncomputable section
open scoped Classical

section Abstract
variable {K R ν : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {d : ℕ} {a b : ℕ → K} {P : Places K R ν} {C : ν → R} {B H : R}
    {v : ν}

/-- The logarithmic loss at a place, with the place weight included. -/
def defect (P : Places K R ν) (D : Resultant d a b) (C : ν → R) (v : ν) :=
  (↑(2*d):R)*C v - P.log v D.value

/-- Positive loss at finite places defines the bad set. -/
def Classifies (P : Places K R ν) (D : Resultant d a b) (C : ν → R) : Prop :=
  ∀ v ∈ P.V, P.bad v = true ↔ P.mass v ≠ 0 ∧ 0 < defect P D C v

variable (L : Local.Laws P) (D : Resultant d a b)
include L

/-- Estimate for the signed Sylvester determinant in its chosen row order. -/
lemma det_bound (_hv : v ∈ P.V) (hb : CoeffBound P d a b v (C v)) :
    P.log v D.value ≤ L.arch v * L.logNat (2*d).factorial + (↑(2*d):R) * C v := by
  have hlen : D.rows.length = 2*d := by
    rw [← List.toFinset_card_of_nodup D.nodup,D.full,card_range]
  have h := minor_bound L.triangle v (matrix d a b) (fun _ => C v) D.rows (slots d).toList
    (by rw [hlen,length_toList,slots_card])
    (fun i _ j _ => matrix_bound hb i j) D.nz
  rw [L.loss_eq,hlen,← List.sum_toFinset _ D.nodup,D.full,sum_const,nsmul_eq_mul,
    card_range] at h
  exact h

lemma good_unit (hv : v ∈ P.V) (hg : Local.good P v)
    (hb : CoeffBound P d a b v (C v)) (hbad : Classifies P D C) :
    P.log v D.value = (↑(2*d):R)*C v := by
  have h := det_bound L D hv hb
  rw [L.finite v hv hg.2,zero_mul,zero_add] at h
  apply le_antisymm h
  by_contra hn
  have hh := (hbad v hv).mpr ⟨hg.2,sub_pos.mpr (lt_of_not_ge hn)⟩
  rw [hg.1] at hh
  contradiction

/-- Norm equality in primitive coordinates at a good place. -/
theorem reduction (ht : Attains L) (hd : 1 ≤ d) (hs : Sylvester (d-1) (pair d a b))
    (hv : v ∈ P.V) (hg : Local.good P v) (hb : CoeffBound P d a b v (C v))
    (hbad : Classifies P D C) (Y : K × K) (hy : Y ≠ (0,0)) :
    L.norm v (pair d a b Y) - C v = (d:R)*L.norm v Y := by
  have ha := L.finite v hv hg.2
  have h₁ := upper_local L ht hv hb (hs.nonzero hy)
  have h₂ := lower_local L D ht hd hv hb hy
  rw [ha,zero_mul,zero_add] at h₁
  rw [ha,zero_mul,zero_add,good_unit L D hv hg hb hbad] at h₂
  apply le_antisymm
  · exact sub_le_iff_le_add.mpr (h₁.trans_eq (add_comm _ _))
  · apply le_of_add_le_add_left (a := (↑(2*d):R)*C v)
    apply h₂.trans_eq
    rw [Nat.cast_sub (by omega : 1 ≤ 2*d),Nat.cast_one]
    ring

/-- All finite terms are paid by the loss. Archimedean places pay the
logarithmic factorial from the determinant expansion. -/
lemma at_bad (hv : v ∈ P.V) (hb : CoeffBound P d a b v (C v))
    (fee : P.bad v = true → P.mass v ≤ defect P D C v) :
    P.atBad v ≤ L.arch v * L.logNat (2*d).factorial + (↑(2*d):R)*C v - P.log v D.value := by
  unfold Places.atBad
  split
  · rename_i hv'
    have h0 : 0 ≤ L.arch v * L.logNat (2*d).factorial := by
      apply mul_nonneg (L.arch_nn v hv)
      rw [← L.log_one]
      exact L.log_mono 1 _ (by decide) (Nat.factorial_pos _)
    rw [add_sub_assoc]
    exact le_add_of_nonneg_of_le h0 (fee hv')
  · exact sub_nonneg.mpr (det_bound L D hv hb)

theorem bad_cost_exact (bound : ∀ v ∈ P.V, CoeffBound P d a b v (C v))
    (height : ∑ v ∈ P.V, C v = H-1)
    (balance : ∑ v ∈ P.V, P.log v D.value = 0)
    (fee : ∀ v ∈ P.V, P.bad v = true → P.mass v ≤ defect P D C v) :
    P.badCost ≤ L.logNat (2*d).factorial + (↑(2*d):R)*(H-1) := by
  have h := sum_le_sum (s := P.V) (fun v hv => at_bad L D hv (bound v hv) (fee v hv))
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,L.arch_sum,one_mul,height,
    balance,sub_zero] at h
  exact h

theorem bad_cost (hd : 1 ≤ d) (hH : 1 ≤ H) (hB : (↑(2*d):R)^2 ≤ B)
    (bound : ∀ v ∈ P.V, CoeffBound P d a b v (C v))
    (height : ∑ v ∈ P.V, C v = H-1)
    (balance : ∑ v ∈ P.V, P.log v D.value = 0)
    (fee : ∀ v ∈ P.V, P.bad v = true → P.mass v ≤ defect P D C v) :
    P.badCost ≤ B*H := by
  have hd' : (1:R) ≤ (↑(2*d):R) := by rw [← Nat.cast_one,Nat.cast_le]; omega
  have hb : (↑(2*d):R) ≤ B := by
    rw [pow_two] at hB
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hd').trans hB
  have hlog : L.logNat (2*d).factorial ≤ B := by
    apply le_trans (L.factorial_le _)
    apply le_trans (mul_le_mul_of_nonneg_left (L.log_le _ (by omega : 0 < 2*d)) (Nat.cast_nonneg _))
    rw [← pow_two]
    exact hB
  apply (bad_cost_exact L D bound height balance fee).trans
  apply le_trans (add_le_add hlog (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hH)))
  exact le_of_eq (by ring)
end Abstract

section NumberField
open NumberField MortAbsolute
variable {E : Type} [Field E] [NumberField E] {d : ℕ} {a b : ℕ → E}
  {B H : ℝ}

/-- Choose a coefficient of maximum absolute value and invert it. -/
def normalizer (d : ℕ) (a b : ℕ → E) (v : Place E) : E :=
  (coeffVector d a b (Classical.choose
    (Finite.isGreatest_ciSup (fun i => abv v (coeffVector d a b i))).1))⁻¹

lemma normalizer_spec (d : ℕ) (a b : ℕ → E) (v : Place E) :
    ∃ i, abv v (coeffVector d a b i) = coeffNorm d a b v ∧
      normalizer d a b v = (coeffVector d a b i)⁻¹ :=
  ⟨_,Classical.choose_spec
    (Finite.isGreatest_ciSup (fun i => abv v (coeffVector d a b i))).1,rfl⟩

lemma normalizer_ne (hn : coeffVector d a b ≠ 0) (v : Place E) :
    normalizer d a b v ≠ 0 := by
  obtain ⟨i,he,hs⟩ := normalizer_spec d a b v
  rw [hs]
  exact inv_ne_zero ((abv v).pos_iff.mp (he.symm ▸ coeff_norm_pos hn v))

lemma normalizer_log (S : Finset (FinitePlace E)) (bads : FinitePlace E → Bool)
    (hn : coeffVector d a b ≠ 0) (v : Place E) :
    (places S bads).log v (normalizer d a b v) = - coeffLog d a b v := by
  obtain ⟨i,he,hs⟩ := normalizer_spec d a b v
  have hne := (abv v).pos_iff.mp (show 0 < abv v (coeffVector d a b i) by
    rw [he]; exact coeff_norm_pos hn v)
  rw [hs,(places S bads).inv _ _ hne,log_eq,he]
  rfl

/-- A single classification of finite primes, independent of all
later choices of finite support, sample and anchors. -/
def bad (D : Resultant d a b) (v : FinitePlace E) : Bool :=
  decide (0 < (↑(2*d):ℝ) * coeffLog d a b (.inr v) - wlog (.inr v) D.value)

variable (S : Finset (FinitePlace E)) (D : Resultant d a b)

theorem number_classifies :
    Classifies (places S (bad D)) D (coeffLog d a b) := by
  intro v _
  cases v with
  | inl w =>
    have e : (places S (bad D)).mass (.inl w) = 0 := rfl
    rw [e]
    simp [places]
  | inr v =>
    rw [and_iff_right (mass_pos S (bad D) v).ne']
    exact decide_eq_true_iff

lemma scaled_log (hn : coeffVector d a b ≠ 0) (v : Place E) :
    (places S (bad D)).log v (normalizer d a b v ^ (2*d) * D.value) =
      -defect (places S (bad D)) D (coeffLog d a b) v := by
  have hD : D.value ≠ 0 := D.nz
  have h := normalizer_ne hn v
  rw [(places S (bad D)).mul _ _ _ (pow_ne_zero _ h) hD,
    Local.log_pow _ _ h,normalizer_log S (bad D) hn,defect]
  ring

/-- The primitive resultant is a unit at every good finite place. -/
theorem unit_log (hn : coeffVector d a b ≠ 0) (v : Place E)
    (hv : v ∈ (places S (bad D)).V) (hg : Local.good (places S (bad D)) v) :
    (places S (bad D)).log v (normalizer d a b v ^ (2*d) * D.value) = 0 := by
  rw [scaled_log S D hn,defect,good_unit (laws S (bad D)) D hv hg
    (coeff_bound S (bad D) d a b v) (number_classifies S D),sub_self,neg_zero]

/-- A positive order of the primitive resultant pays at least one prime
mass. The integer order is furnished by the normalized finite valuation. -/
theorem number_fee (hn : coeffVector d a b ≠ 0) (v : Place E)
    (hv : v ∈ (places S (bad D)).V) (hb : (places S (bad D)).bad v = true) :
    (places S (bad D)).mass v ≤ defect (places S (bad D)) D (coeffLog d a b) v := by
  obtain ⟨hm,hdef⟩ := (number_classifies S D v hv).mp hb
  cases v with
  | inl w => exact (hm rfl).elim
  | inr v =>
    let x := normalizer d a b (.inr v) ^ (2*d) * D.value
    have hx : x ≠ 0 := mul_ne_zero (pow_ne_zero _ (normalizer_ne hn _)) D.nz
    have he : (places S (bad D)).log (.inr v) x =
        -defect (places S (bad D)) D (coeffLog d a b) (.inr v) := scaled_log S D hn _
    have hx' : v x < 1 := by
      by_contra h
      have hneg := he.trans_lt (neg_neg_of_pos hdef)
      rw [finite_log] at hneg
      exact (not_lt_of_ge (div_nonneg (Real.log_nonneg (le_of_not_gt h)) degree_pos.le)) hneg
    obtain ⟨n,hpos,heq⟩ := log_order_pos S (bad D) v hx hx'
    have hval := neg_injective (he.symm.trans heq)
    rw [hval]
    exact le_mul_of_one_le_right (mass_pos S (bad D) v).le (Nat.one_le_cast.mpr hpos)

/-- The good-place equation in the form needed by Local.Input.ofDigits. -/
theorem number_reduction (hd : 1 ≤ d) (hs : Sylvester (d-1) (pair d a b)) :
    ∀ v ∈ (places S (bad D)).V, Local.good (places S (bad D)) v →
      ∀ Y : E × E, Y ≠ (0,0) →
        (laws S (bad D)).norm v (pair d a b Y) +
          (places S (bad D)).log v (normalizer d a b v) =
        (d:ℝ)*(laws S (bad D)).norm v Y := by
  intro v hv hg Y hy
  rw [normalizer_log S (bad D) (coeff_ne hd hs),← sub_eq_add_neg]
  exact reduction (laws S (bad D)) D (number_attains S (bad D)) hd hs hv hg
    (coeff_bound S (bad D) d a b v) (number_classifies S D) Y hy

/-- A single enlargement controls the map coefficients and its resultant. -/
lemma enlarge : ∃ V : Finset (FinitePlace E), S ⊆ V ∧
    (∀ v ∉ V, v D.value = 1) ∧
    ∀ v ∉ V, ∀ i, coeffVector d a b i ≠ 0 → v (coeffVector d a b i) = 1 := by
  let T := insert D.value (univ.image (coeffVector d a b))
  obtain ⟨U,hU⟩ := exists_support (T.filter (· ≠ 0)).toList (fun _ h =>
    (mem_filter.mp (mem_toList.mp h)).2)
  have h (v : FinitePlace E) (hv : v ∉ S ∪ U) (x : E) (hx : x ∈ T) (hn : x ≠ 0) :
      v x = 1 := hU v (fun e => hv (mem_union_right _ e)) x
        (mem_toList.mpr (mem_filter.mpr ⟨hx,hn⟩))
  exact ⟨S ∪ U,subset_union_left,fun v hv => h v hv D.value (mem_insert_self ..) D.nz,
    fun v hv i => h v hv _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))⟩

theorem number_bad_cost (hd : 1 ≤ d) (hs : Sylvester (d-1) (pair d a b))
    (hB : (↑(2*d):ℝ)^2 ≤ B) :
    (places S (bad D)).badCost ≤ B * (1 + coefficientHeight d a b) := by
  obtain ⟨V,hV,hr,hc⟩ := enlarge S D
  have hsub : (places S (bad D)).V ⊆ (places V (bad D)).V := by
    intro v hv
    cases v with
    | inl w => exact inl_mem_disjSum.mpr (mem_univ w)
    | inr v => exact inr_mem_disjSum.mpr (hV (inr_mem_disjSum.mp hv))
  have hle : (places S (bad D)).badCost ≤ (places V (bad D)).badCost := by
    apply sum_le_sum_of_subset_of_nonneg (f := (places V (bad D)).atBad) hsub
    intro v _ _
    unfold Places.atBad
    split
    · exact (places V (bad D)).mass_nn _
    · exact le_rfl
  have hH : 1 ≤ 1 + coefficientHeight d a b :=
    le_add_of_nonneg_right (div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _))
  have hn := coeff_ne hd hs
  apply hle.trans
  exact bad_cost (laws V (bad D)) D hd hH hB
    (fun v _ => coeff_bound V (bad D) d a b v)
    (by rw [coeff_log_sum (bad D) hn hc]; ring)
    (balance V (bad D) (show D.value ≠ 0 from D.nz) hr) (number_fee V D hn)

/-- Prime classification and normalizing scalar for every prescribed
support. The final conjunct supplies the primitive resultant equation. -/
theorem fiber_data (F : Presentation E d) (hd : 1 ≤ d) (hf : pair d a b = F.F)
    (hB : (↑(2*d):ℝ)^2 ≤ B) :
    (∀ v ∈ (places S (bad D)).V, normalizer d a b v ≠ 0) ∧
    (places S (bad D)).badCost ≤ B * (1 + coefficientHeight d a b) ∧
    (∀ v ∈ (places S (bad D)).V, Local.good (places S (bad D)) v →
      ∀ Y, Y ≠ (0,0) →
        logNorm v (F.F Y) + wlog v (normalizer d a b v) = (d:ℝ)*logNorm v Y) ∧
    (∀ v ∈ (places S (bad D)).V, Local.good (places S (bad D)) v →
      wlog v (normalizer d a b v ^ (2*d) * D.value) = 0) := by
  have hs : Sylvester (d-1) (pair d a b) := by rw [hf]; exact F.sylvester
  have hn := coeff_ne hd hs
  refine ⟨fun v _ => normalizer_ne hn v, number_bad_cost S D hd hs hB, ?_, unit_log S D hn⟩
  intro v hv hg Y hy
  rw [← hf]
  exact number_reduction S D hd hs v hv hg Y hy

/-- Choose the signed resultant once before varying the finite support. -/
theorem all_supports (F : Presentation E d) (hd : 1 ≤ d) (hf : pair d a b = F.F)
    (hB : (↑(2*d):ℝ)^2 ≤ B) :
    ∃ D : Resultant d a b, ∀ V : Finset (FinitePlace E),
      (∀ v ∈ (places V (bad D)).V, normalizer d a b v ≠ 0) ∧
      (places V (bad D)).badCost ≤ B * (1 + coefficientHeight d a b) ∧
      (∀ v ∈ (places V (bad D)).V, Local.good (places V (bad D)) v →
        ∀ Y, Y ≠ (0,0) →
          logNorm v (F.F Y) + wlog v (normalizer d a b v) = (d:ℝ)*logNorm v Y) ∧
      (∀ v ∈ (places V (bad D)).V, Local.good (places V (bad D)) v →
        wlog v (normalizer d a b v ^ (2*d) * D.value) = 0) := by
  have hs : Sylvester (d-1) (pair d a b) := by rw [hf]; exact F.sylvester
  obtain ⟨D⟩ := has_resultant hd hs
  exact ⟨D,fun V => fiber_data V D F hd hf hB⟩
end NumberField
end
end Morton.Reduction

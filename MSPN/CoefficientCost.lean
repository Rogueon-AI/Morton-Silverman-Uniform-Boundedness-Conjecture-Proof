import MSPN.NullForms
import MSPN.Integral
import MSPN.UltraForm

/-! Transfer a point-height estimate to the coefficient budget in Polarized. -/
namespace MSPN
open MvPolynomial Height AdmissibleAbsValues Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {σ ι α : Type} [Finite ι] [Nonempty ι] [Finite α]

open Real Multiset in
/-- The projective tuple x includes 1 and all coefficients. At every
archimedean place one pays at most the support size, at all other places
only the local maximum of this same tuple. -/
theorem mulHeightBound_le_coeff (p : ι → MvPolynomial σ K) (x : α → K)
    (h₁ : ∃ a, x a = 1) (hx : ∀ j, ∀ s ∈ (p j).support, ∃ a, x a = (p j).coeff s)
    (m : ℕ) (hm : 1 ≤ m) (hsize : ∀ j, (p j).support.card ≤ m) :
    max (mulHeightBound p) 1 ≤ (m : ℝ) ^ totalWeight K * mulHeight x := by
  obtain ⟨a,ha⟩ := h₁
  have hne : x ≠ 0 := Function.ne_iff.mpr ⟨a, by simp [ha]⟩
  have hx1 (v : AbsoluteValue K ℝ) : 1 ≤ ⨆ i, v (x i) := by
    exact Finite.le_ciSup_of_le a (by simp [ha])
  have hxc (v : AbsoluteValue K ℝ) (j : ι) (s) (hs : s ∈ (p j).support) :
      v ((p j).coeff s) ≤ ⨆ i, v (x i) := by
    obtain ⟨t,ht⟩ := hx j s hs
    exact Finite.le_ciSup_of_le t (by rw [ht])
  have hpos (v : AbsoluteValue K ℝ) : 0 ≤ ⨆ i, v (x i) := zero_le_one.trans (hx1 v)
  apply max_le
  · rw [mulHeight_eq hne, mulHeightBound_eq, ← mul_assoc]
    refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => iSup_nonneg fun _ => by positivity)
      (mul_nonneg (by positivity) (prod_map_nonneg fun v _ => hpos v))
    · rw [← prod_replicate, totalWeight, ← map_const', ← prod_map_mul]
      refine prod_map_le_prod_map₀ _ _
        (fun _ _ => iSup_nonneg fun _ => Finsupp.sum_nonneg' fun _ => by positivity)
        fun v _ => Real.iSup_le (fun j => ?_) (mul_nonneg (by positivity) (hpos v))
      change (∑ s ∈ (p j).support, v ((p j).coeff s)) ≤ _
      refine (Finset.sum_le_sum fun s hs => hxc v j s hs).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize j) (hpos v)
    · refine finprod_le_finprod₀ (by fun_prop) (fun v => iSup_nonneg fun _ => by positivity)
        (by fun_prop) fun v =>
          Real.iSup_le (fun j => max_le ?_ (hx1 v.val)) (hpos v.val)
      exact Real.iSup_le (fun s => hxc v.val j s.val s.property) (hpos v.val)
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hm)) (one_le_mulHeight _)

variable {N : ℕ}

/-- Absolute logarithmic version. The field degree cancels. -/
theorem coefficient_cost
    (A : Fin (N+1) × Fin (N+1) → MvPolynomial (Fin (N+1)) K)
    (x : α → K) (h₁ : ∃ a, x a = 1)
    (hx : ∀ j, ∀ s ∈ (A j).support, ∃ a, x a = (A j).coeff s)
    (m : ℕ) (hm : 1 ≤ m) (hsize : ∀ j, (A j).support.card ≤ m) :
    Real.log (Nat.card (Fin (N+1)) ^ totalWeight K * max (mulHeightBound A) 1) /
      totalWeight K ≤ Real.log (N + 1 : ℕ) + Real.log m + ht x := by
  have h := mulHeightBound_le_coeff A x h₁ hx m hm hsize
  have hp : 0 < (N + 1 : ℕ) := Nat.succ_pos _
  have hw := weight_pos K
  have hmh := one_le_mulHeight x
  rw [Nat.card_fin]
  have hm' : 0 < m := hm
  have hv : 0 < mulHeight x := zero_lt_one.trans_le hmh
  refine (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h (by positivity))) hw.le).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hv.ne',
    Real.log_pow, Real.log_pow, add_div, add_div, mul_div_cancel_left₀ _ hw.ne',
    mul_div_cancel_left₀ _ hw.ne']
  exact le_of_eq (add_assoc _ _ _).symm

variable {I : Type} {u : Ultrafilter I} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {H : I → ℝ} {S : Set (Ultrafield u F)}

/-- Absolute scalar height is O(H) along the ultrafilter. -/
def UltraHeight (H : I → ℝ) (z : Ultrafield u F) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in u, logHeight₁ (Ultrafield.rep z i) / (totalWeight (F i) : ℝ) ≤ C * H i

theorem ultraHeight_mk (x : ∀ i, F i) :
    UltraHeight H (Ultrafield.mk (u := u) x) ↔
    ∃ C : ℝ, ∀ᶠ i in u, logHeight₁ (x i) / (totalWeight (F i) : ℝ) ≤ C * H i := by
  unfold UltraHeight
  apply exists_congr
  intro C
  refine eventually_congr ?_
  filter_upwards [Ultrafield.eventually_rep_mk u x] with i hi
  rw [hi]

/-- Rational expressions in elements with height O(H) have the same
growth. There is no specialization homomorphism to any individual F i. -/
theorem ultraHeight_closure
    (hH : ∀ᶠ i in u, 1 ≤ H i) (hs : ∀ z ∈ S, UltraHeight H z)
    {z : Ultrafield u F} (hz : z ∈ Subfield.closure S) : UltraHeight H z := by
  let ρ (i : I) (w : Ultrafield u F) := Ultrafield.rep w i
  have rep (z : Ultrafield u F) : Ultrafield.mk (u := u) (fun i => ρ i z) = z :=
    Ultrafield.mk_rep _
  have same (x y : ∀ i, F i) := Ultrafield.mk_eq_mk (u := u) (x := x) (y := y)
  induction hz using Subfield.closure_induction with
  | mem z h => exact hs z h
  | one =>
    have h : ∀ᶠ i in u, ρ i 1 = 1 :=
      (same (fun i => ρ i 1) 1).mp (by rw [rep, map_one])
    dsimp only [ρ] at h
    exact ⟨0, h.mono fun i hi => by simp [hi]⟩
  | add x y _ _ hx hy =>
    have h : ∀ᶠ i in u, ρ i (x+y) = ρ i x + ρ i y :=
      (same (fun i => ρ i (x+y)) ((fun i => ρ i x) + fun i => ρ i y)).mp
        (by rw [rep, map_add, rep, rep])
    dsimp only [ρ] at h
    obtain ⟨A,hA⟩ := hx
    obtain ⟨B,hB⟩ := hy
    refine ⟨Real.log 2 + A + B, ?_⟩
    filter_upwards [h,hA,hB,hH] with i hi ha hb hiH
    rw [hi,add_mul,add_mul]
    refine (div_le_div_of_nonneg_right (logHeight₁_add_le _ _) (weight_pos _).le).trans ?_
    rw [add_div, add_div, mul_div_cancel_left₀ _ (weight_pos _).ne']
    exact add_le_add (add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hiH) ha) hb
  | neg x _ hx =>
    have h : ∀ᶠ i in u, ρ i (-x) = -(ρ i x) :=
      (same (fun i => ρ i (-x)) (-(fun i => ρ i x))).mp
        (by rw [rep, map_neg, rep])
    dsimp only [ρ] at h
    obtain ⟨A,hA⟩ := hx
    exact ⟨A, (h.and hA).mono fun i hi => by simpa [hi.1] using hi.2⟩
  | inv x _ hx =>
    by_cases hx₀ : x = 0
    · simpa [hx₀] using hx
    have h : ∀ᶠ i in u, ρ i x⁻¹ * ρ i x = 1 :=
      (same ((fun i => ρ i x⁻¹) * fun i => ρ i x) 1).mp
        (by rw [map_mul, rep, rep, inv_mul_cancel₀ hx₀, map_one])
    dsimp only [ρ] at h
    obtain ⟨A,hA⟩ := hx
    refine ⟨A, ?_⟩
    filter_upwards [h,hA] with i hi ha
    rw [eq_inv_of_mul_eq_one_left hi, logHeight₁_inv]
    exact ha
  | mul x y _ _ hx hy =>
    have h : ∀ᶠ i in u, ρ i (x*y) = ρ i x * ρ i y :=
      (same (fun i => ρ i (x*y)) ((fun i => ρ i x) * fun i => ρ i y)).mp
        (by rw [rep, map_mul, rep, rep])
    dsimp only [ρ] at h
    obtain ⟨A,hA⟩ := hx
    obtain ⟨B,hB⟩ := hy
    refine ⟨A + B, ?_⟩
    filter_upwards [h,hA,hB] with i hi ha hb
    rw [hi,add_mul]
    refine (div_le_div_of_nonneg_right (logHeight₁_mul_le _ _) (weight_pos _).le).trans ?_
    rw [add_div]
    exact add_le_add ha hb

/-- One height bound for all the coefficients, over varying fields. -/
theorem ultra_tuple_bound [Fintype α] (x : ∀ i, α → F i)
    (hH : ∀ᶠ i in u, 1 ≤ H i) (hs : ∀ z ∈ S, UltraHeight H z)
    (hx : ∀ a, Ultrafield.mk (u := u) (fun i => x i a) ∈ Subfield.closure S) :
    ∃ C : ℝ, ∀ᶠ i in u, ht (x i) ≤ C * H i := by
  choose c hc using fun a => (ultraHeight_mk _).mp (ultraHeight_closure hH hs (hx a))
  refine ⟨∑ a, c a, ?_⟩
  filter_upwards [eventually_all.mpr hc] with i hi
  rw [Finset.sum_mul]
  exact (ht_le_sum_scalar _).trans (Finset.sum_le_sum fun a _ => hi a)

omit [∀ i, NumberField (F i)] in
theorem coeff_ultraForm [Fintype σ] {r : ℕ} (p : ∀ i, MvPolynomial σ (F i))
    (h : ∀ i, (p i).IsHomogeneous r) (b : σ →₀ ℕ) :
    (ultraForm u r p).coeff b = Ultrafield.mk (fun i => (p i).coeff b) := by
  rw [ultraForm, coeff_map]
  apply congrArg
  funext i
  have e := congrArg (fun q : MvPolynomial σ (F i) => q.coeff b) (jointForm_proj p h i)
  simpa only [coeff_map, Pi.evalRingHom_apply] using e

/-- The required bound on the error term follows from descent of a fixed
system of coefficients to the subfield generated by small-height values. -/
theorem ultra_coefficient_cost {r : ℕ}
    (A : ∀ i, Fin (N+1) × Fin (N+1) → MvPolynomial (Fin (N+1)) (F i))
    (hA : ∀ i j, (A i j).IsHomogeneous r)
    (hH : ∀ᶠ i in u, 1 ≤ H i) (hs : ∀ z ∈ S, UltraHeight H z)
    (hc : ∀ j b, (ultraForm u r (fun i => A i j)).coeff b ∈ Subfield.closure S) :
    ∃ C : ℝ, ∀ᶠ i in u,
      Real.log (Nat.card (Fin (N+1)) ^ totalWeight (F i) * max (mulHeightBound (A i)) 1) /
        totalWeight (F i) ≤ C * H i := by
  let B := (Finsupp.finite_of_degree_eq (σ := Fin (N+1)) r).toFinset
  let J := Option ((Fin (N+1) × Fin (N+1)) × ↥B)
  let x : ∀ i, J → F i := fun i a =>
    Option.elim a 1 (fun p => (A i p.1).coeff p.2.val)
  have hx : ∀ a, Ultrafield.mk (u := u) (fun i => x i a) ∈ Subfield.closure S := by
    rintro (_ | ⟨j,b⟩)
    · change Ultrafield.mk (u := u) (1 : ∀ i, F i) ∈ _
      rw [map_one]
      exact one_mem _
    · have := hc j b.val
      rw [coeff_ultraForm _ (fun i => hA i j)] at this
      exact this
  obtain ⟨D,hD⟩ := ultra_tuple_bound x hH hs hx
  have hsub (i : I) (j) : (A i j).support ⊆ B := by
    intro b hb
    simp only [B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hn
    exact mem_support_iff.mp hb ((hA i j).coeff_eq_zero hn)
  let m := B.card + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  let E := Real.log (N + 1 : ℕ) + Real.log m
  have hE : 0 ≤ E := add_nonneg (Real.log_nonneg (by simp))
    (Real.log_nonneg (by exact_mod_cast hm))
  refine ⟨E + D, ?_⟩
  filter_upwards [hD,hH] with i hi h
  rw [add_mul]
  refine (coefficient_cost (A i) (x i) ⟨none,rfl⟩ ?_ m hm ?_).trans
    (add_le_add (le_mul_of_one_le_right hE h) hi)
  · exact fun j b hb => ⟨some (j,⟨b,hsub i j hb⟩),rfl⟩
  · exact fun j => (Finset.card_le_card (hsub i j)).trans (Nat.le_succ _)

end
end MSPN

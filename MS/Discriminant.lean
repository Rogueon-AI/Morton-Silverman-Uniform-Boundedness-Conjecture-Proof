import MS.FieldCost
import MS.DiscMatrix
import MS.Charge
import MS.Generators
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Short generators and the discriminant of a number field

Every generating set contains enough short products to make a rational
basis. Clear the denominators of these basis elements separately. The
height bound depends on the field degree but not on the cardinality of
the generating set.
-/
namespace MortDiscriminant
open NumberField Height Finset Module
noncomputable section
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {G : Finset E} {D : ℕ} {X : ℝ}

omit [NumberField E] in
/-- A word in the given generators represents every element of the
multiplicative submonoid they generate. -/
lemma as_word {x : E} (hx : x ∈ Submonoid.closure (G : Set E)) :
    ∃ w : List E, (∀ y ∈ w, y ∈ G) ∧ w.prod = x := by
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact ⟨[y],by simpa using hy, by simp⟩
  | one => exact ⟨[],by simp,rfl⟩
  | mul x y _ _ ix iy =>
    obtain ⟨u,hu,rfl⟩ := ix
    obtain ⟨v,hv,rfl⟩ := iy
    exact ⟨u++v,List.forall_mem_append.mpr ⟨hu,hv⟩,List.prod_append⟩

lemma word_outside (hG : IntermediateField.adjoin ℚ (G : Set E) = ⊤)
    (S : Finset E) (hc : S.card < finrank ℚ E) :
    ∃ w : List E, (∀ y ∈ w, y ∈ G) ∧ w.prod ∉ Submodule.span ℚ (S : Set E) := by
  by_contra hn
  have h : Submodule.span ℚ (Submonoid.closure (G : Set E) : Set E) ≤
      Submodule.span ℚ (S : Set E) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨w,hw,rfl⟩ := as_word hx
    exact Classical.byContradiction (fun he => hn ⟨w,hw,he⟩)
  have he : Algebra.adjoin ℚ (G : Set E) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => IsAlgebraic.of_finite ℚ x),hG,IntermediateField.top_toSubalgebra]
  rw [← Algebra.adjoin_eq_span,he] at h
  have htop : Submodule.span ℚ (S : Set E) = ⊤ := top_unique h
  have hr : finrank ℚ (Submodule.span ℚ (S : Set E)) ≤ S.card :=
    finrank_span_finset_le_card S
  rw [htop,finrank_top] at hr
  exact (not_le_of_gt hc) hr

lemma span_mul (S : Finset E) (g : E)
    (hg : ∀ x ∈ S, g*x ∈ Submodule.span ℚ (S : Set E)) (y : E)
    (hy : y ∈ Submodule.span ℚ (S : Set E)) :
    g*y ∈ Submodule.span ℚ (S : Set E) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hg x hx
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- This is a basis over ℚ. Each of its elements is a product, with
repetitions allowed, of fewer than [E : ℚ] generators. -/
theorem short_basis (hG : IntermediateField.adjoin ℚ (G : Set E) = ⊤) :
    ∃ b : Basis (Fin (finrank ℚ E)) ℚ E, ∀ i,
      ∃ w : List E, (∀ y ∈ w, y ∈ G) ∧ w.prod = b i ∧ w.length ≤ finrank ℚ E - 1 := by
  let independent := fun S : Finset E => LinearIndepOn ℚ id (S : Set E)
  let sp := fun (S : Finset E) x => x ∈ Submodule.span ℚ (S : Set E)
  have hstart : independent {1} := by
    simp [independent]
  have hext (S : Finset E) (hs : independent S) (x : E) (h : ¬sp S x) :
      independent (insert x S) := by
    unfold independent at hs ⊢
    rw [coe_insert]
    exact hs.insert (by rw [Set.image_id]; exact h)
  obtain ⟨S,hs,hc,hw⟩ := MortFieldCost.short_products G independent sp
    (k := finrank ℚ E) finrank_pos hstart (fun _ _ hx => Submodule.subset_span hx)
    hext (fun s g _ => span_mul s g) (fun s _ => word_outside hG s)
  have hi : LinearIndependent ℚ (fun i : S => i.val) := hs
  have hcard : Fintype.card S = finrank ℚ E := (Fintype.card_coe S).trans hc
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hcard).ge
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply]
  simp only [b,Basis.mk_apply]
  exact hw _ (e.symm i).property

/-- A natural-number denominator can be bounded using a sum of ones,
without lifting a formula for absolute heights across a field extension. -/
lemma height_nat (n : ℕ) :
    logHeight₁ (n : E) ≤ (finrank ℚ E : ℝ) * Real.log n := by
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one,logHeight₁_one,mul_zero,add_zero,
    totalWeight_eq_finrank] using logHeight₁_sum_le (range n) (fun _ => (1:E))

lemma height_denominator {x : E} {n : ℕ} (hn : n ≠ 0) (hb : (n:ℝ) ≤ mulHeight₁ x) :
    logHeight₁ ((n:E) * x) ≤ ((finrank ℚ E:ℝ) + 1) * logHeight₁ x := by
  have hlog : Real.log n ≤ logHeight₁ x := Real.log_le_log
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hb
  apply (logHeight₁_mul_le _ _).trans
  rw [add_mul,one_mul]
  exact add_le_add ((height_nat n).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))) le_rfl

/-- Scale each vector separately by its own nonzero rational denominator.
The result consists of algebraic integers and remains a rational basis. -/
theorem clear_basis {ι : Type} (b : Basis ι ℚ E) :
    ∃ B : Basis ι ℚ E, (∀ i, IsIntegral ℤ (B i)) ∧
      ∀ i, logHeight₁ (B i) ≤ ((finrank ℚ E:ℝ)+1)*logHeight₁ (b i) := by
  choose n hn hsize hint using fun i => exists_nat_le_mulHeight₁ (b i)
  let u := fun i => Units.mk0 (n i : ℚ) (Nat.cast_ne_zero.mpr (hn i))
  have he (i : ι) : (b.unitsSMul u) i = (n i:E) * b i := by
    rw [Basis.unitsSMul_apply]
    change (n i : ℚ) • b i = _
    rw [Algebra.smul_def,map_natCast]
  exact ⟨b.unitsSMul u,fun i => by rw [he]; exact hint i,fun i => by
    rw [he]
    exact height_denominator (hn i) (hsize i)⟩

theorem integral_basis (hD : finrank ℚ E ≤ D) (hX : 1 ≤ X)
    (hG : ∀ x ∈ G, logHeight₁ x / (finrank ℚ E:ℝ) ≤ X)
    (hgen : IntermediateField.adjoin ℚ (G : Set E) = ⊤) :
    ∃ B : Basis (Fin (finrank ℚ E)) ℚ E, (∀ i, IsIntegral ℤ (B i)) ∧
      ∀ i, logHeight₁ (B i) ≤ (D:ℝ)^3 * X * 4 := by
  obtain ⟨b,hb⟩ := short_basis hgen
  obtain ⟨B,hint,hheight⟩ := clear_basis b
  refine ⟨B,hint,fun i => ?_⟩
  have hn : (0:ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have h1 : (1:ℝ) ≤ finrank ℚ E := Nat.one_le_cast.mpr finrank_pos
  have hgen' (x) (hx : x ∈ G) : logHeight₁ x ≤ X * (finrank ℚ E:ℝ) :=
    (div_le_iff₀ hn).mp (hG x hx)
  have hc := mul_nonneg (zero_le_one.trans hX) hn.le
  have hshort := MortFieldCost.product_height G logHeight₁ hc logHeight₁_one
    logHeight₁_mul_le hgen' finrank_pos (hb i)
  have hD' : (finrank ℚ E:ℝ) ≤ D := Nat.cast_le.mpr hD
  calc
    _ ≤ ((finrank ℚ E:ℝ)+1)*logHeight₁ (b i) := hheight i
    _ ≤ ((finrank ℚ E:ℝ)+1)*(((finrank ℚ E:ℝ)-1)*(X*finrank ℚ E)) :=
      mul_le_mul_of_nonneg_left hshort (by positivity)
    _ ≤ (2*(D:ℝ)) * ((D:ℝ) * (X*D)) := by
      apply mul_le_mul _ _ (mul_nonneg (sub_nonneg.mpr h1) hc) (by positivity)
      · linarith
      · exact mul_le_mul ((sub_le_self _ zero_le_one).trans hD')
          (mul_le_mul_of_nonneg_left hD' (zero_le_one.trans hX)) hc (by positivity)
    _ = (D:ℝ)^3 * X * 2 := by ring
    _ ≤ (D:ℝ)^3 * X * 4 :=
      mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (by positivity) (zero_le_one.trans hX))

/-- Uniform discriminant bound in terms of the largest normalized generator height. -/
theorem log_discriminant (hD : finrank ℚ E ≤ D) (hX : 1 ≤ X)
    (hG : ∀ x ∈ G, logHeight₁ x / (finrank ℚ E : ℝ) ≤ X)
    (hgen : IntermediateField.adjoin ℚ (G : Set E) = ⊤) :
    Real.log (NumberField.discr E).natAbs ≤ 10 * (D : ℝ)^5 * X := by
  obtain ⟨B,hint,hB⟩ := integral_basis hD hX hG hgen
  exact MortDiscMatrix.discriminant hD B hint hX hB

theorem discriminant_bound (D : ℕ) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E ≤ D →
      ∀ (G : Finset E) (X : ℝ), 1 ≤ X →
        (∀ x ∈ G, logHeight₁ x / (finrank ℚ E : ℝ) ≤ X) →
        IntermediateField.adjoin ℚ (G : Set E) = ⊤ →
        Real.log (NumberField.discr E).natAbs ≤ C * X :=
  ⟨10 * (D : ℝ)^5, fun _ _ _ hD _ _ hX hG hgen => log_discriminant hD hX hG hgen⟩

open OAI.NumberTheory.Vojta.Unbounded

theorem charge_bound (hD : finrank ℚ E ≤ D) (hX : 1 ≤ X)
    (hG : ∀ x ∈ G, logHeight₁ x / (finrank ℚ E : ℝ) ≤ X)
    (hgen : IntermediateField.adjoin ℚ (G : Set E) = ⊤) :
    charge ℚ E ≤ 10 * (D : ℝ)^5 * X := by
  apply (MortCharge.charge_le_log_abs_discr E).trans
  simpa only [Nat.cast_natAbs, Int.cast_abs] using log_discriminant hD hX hG hgen

/-- The field generated by a finite sample has bounded degree and charge. -/
theorem generated_field {K : Type} [Field K] [NumberField K]
    (hD : finrank ℚ K ≤ D) (G : Finset K) (hX : 1 ≤ X)
    (hG : ∀ x ∈ G, logHeight₁ x / (finrank ℚ K : ℝ) ≤ X) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E),
      (∀ x ∈ G, x ∈ E) ∧ finrank ℚ E ≤ D ∧ charge ℚ E ≤ 10 * (D : ℝ)^5 * X := by
  obtain ⟨E,hE,hmem,he,H,hgen,_,hH⟩ := MortGenerators.exists_generated_field G hG
  exact ⟨E,hE,hmem,he.trans hD,charge_bound (he.trans hD) hX hH hgen⟩

end
end MortDiscriminant

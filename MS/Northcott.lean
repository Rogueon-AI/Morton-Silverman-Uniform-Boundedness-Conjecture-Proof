import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.Complex.Basic

/-! A quantitative form of Northcott sufficient for uniformity. Choose just
one embedding per field. Points of bounded height lie in the same compact disk
and any two different points of the same field are uniformly separated there. -/
namespace Morton
open NumberField Height Finset Real Metric
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def ordinary : Option K → ℝ
  | none => 0
  | some x => logHeight₁ x / Module.finrank ℚ K

lemma ordinary_nonneg (p : Option K) : 0 ≤ ordinary p := by
  cases p with
  | none => exact le_rfl
  | some x => exact div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma embedded_le (v : InfinitePlace K) (x : K) {X : ℝ} (hx : logHeight₁ x ≤ X) :
    ‖v.embedding x‖ ≤ exp X := by
  rw [Height.logHeight₁_eq_log_mulHeight₁] at hx
  apply le_trans _ (Real.le_exp_of_log_le hx)
  rw [v.norm_embedding_eq, NumberField.mulHeight₁_eq]
  classical
  let f (w : InfinitePlace K) : ℝ := max (w x) 1 ^ w.mult
  have hf (w) : 1 ≤ f w := one_le_pow₀ (le_max_right _ _)
  have he : 1 ≤ ∏ w ∈ univ.erase v, f w := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (s := univ.erase v) (f := fun _ => (1 : ℝ)) (g := f)
        (fun _ _ => zero_le_one) (fun i _ => hf i))
  have hv : v x ≤ f v :=
    (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')
  have ha : v x ≤ ∏ w, f w := by
    rw [← mul_prod_erase _ _ (mem_univ v)]
    exact hv.trans (le_mul_of_one_le_right (zero_le_one.trans (hf v)) he)
  exact ha.trans (le_mul_of_one_le_right ((apply_nonneg v x).trans ha)
    (one_le_finprod (fun _ => le_max_right _ _)))

lemma separation (v : InfinitePlace K) {D : ℕ} (hd : Module.finrank ℚ K ≤ D)
    {X : ℝ} {x y : K} (hx : logHeight₁ x ≤ X) (hy : logHeight₁ y ≤ X) (hne : x ≠ y) :
    (exp (D * log 2 + X + X))⁻¹ ≤ dist (v.embedding x) (v.embedding y) := by
  have hl := Height.logHeight₁_sub_le x y
  rw [NumberField.totalWeight_eq_finrank] at hl
  have hu : logHeight₁ ((x-y)⁻¹) ≤ D * log 2 + X + X := by
    rw [Height.logHeight₁_inv]
    exact hl.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
      (Real.log_nonneg (by norm_num))) hx) hy)
  have h := embedded_le v _ hu
  rw [map_inv₀, norm_inv, map_sub, ← dist_eq_norm] at h
  exact (inv_le_comm₀ (dist_pos.mpr (v.embedding.injective.ne hne)) (exp_pos _)).mp h

theorem uniform_northcott (D : ℕ) (X : ℝ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ S : Finset (Option K), (∀ p ∈ S, ordinary p ≤ X) → S.card ≤ N := by
  classical
  let B := (D : ℝ) * max X 0
  let r := (exp (D * log 2 + B + B))⁻¹
  have hr : 0 < r := inv_pos.mpr (exp_pos _)
  obtain ⟨U,_,hU,hcover⟩ := (isCompact_closedBall (0 : ℂ) (exp B)).finite_cover_balls
    (half_pos hr)
  let _ := hU.fintype
  refine ⟨Fintype.card (Option U), ?_⟩
  intro E _ _ hd S hs
  let v : InfinitePlace E := Classical.arbitrary _
  have hh (x : E) (hx : some x ∈ S) : logHeight₁ x ≤ B := by
    have hp : 0 < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    exact ((div_le_iff₀' hp).mp ((hs _ hx).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (le_max_right _ _))
  have net (x : E) (hx : some x ∈ S) : ∃ u : U, dist (v.embedding x) u.val < r / 2 := by
    have hm : v.embedding x ∈ closedBall (0 : ℂ) (exp B) := by
      rw [mem_closedBall, dist_zero_right]
      exact embedded_le v _ (hh x hx)
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (hcover hm)
    obtain ⟨hu',hz⟩ := Set.mem_iUnion.mp hu
    exact ⟨⟨u,hu'⟩, mem_ball.mp hz⟩
  choose center hc using net
  let key : ↥S → Option U := fun p => match p with
    | ⟨none,_⟩ => none
    | ⟨some x,hx⟩ => some (center x hx)
  have hin : Function.Injective key := by
    rintro ⟨_|x,hx⟩ ⟨_|y,hy⟩ h
    · rfl
    · cases h
    · cases h
    have he := Option.some.inj (show some (center x hx) = some (center y hy) from h)
    suffices x = y by subst y; rfl
    by_contra hn
    have hx' := hc x hx
    rw [he] at hx'
    have hy' := hc y hy
    rw [dist_comm] at hy'
    exact (not_lt_of_ge (separation v hd (hh x hx) (hh y hy) hn))
      ((dist_triangle _ _ _).trans_lt ((add_lt_add hx' hy').trans_eq (add_halves r)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective key hin

end
end Morton

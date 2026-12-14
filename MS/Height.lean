import MS.Places

namespace Morton
open MortGrid MortSign Finset
noncomputable section
open scoped Classical

variable {K R ν : Type*} [Field K] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
namespace Places
variable (P : Places K R ν)

lemma local_nonneg (v : ν) (xs : List K) : 0 ≤ P.localMax v xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact le_max_of_le_right ih

lemma local_dominates (v : ν) (xs : List K) (x : K) (hx : x ∈ xs) :
    P.log v x ≤ P.localMax v xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

lemma log_prod (v : ν) (zs : List K) (h : ∀ z ∈ zs, regular z)
    (b : List Bool) (hl : b.length = zs.length) :
    P.log v (oriented b zs).prod = Z (zs.map (P.log v)) b := by
  induction zs generalizing b with
  | nil => simpa [oriented, Z] using P.one v
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons f bs =>
      rw [List.forall_mem_cons] at h
      simp only [List.length_cons, Nat.succ.injEq] at hl
      change P.log v (signed f x :: oriented bs xs).prod = _
      rw [List.prod_cons, P.mul v _ _ (signed_ne f h.1.1)
        (regular_prod (oriented_regular h.2)), ih h.2 bs hl, List.map_cons, Z, add_comm]
      cases f <;> simp [signed, P.inv v x h.1.1]

lemma balanced (zs : List K) (h : ∀ z ∈ zs, ∑ v ∈ P.V, P.log v z = 0)
    (b : List Bool) (hl : b.length = zs.length) :
    ∑ v ∈ P.V, Z (zs.map (P.log v)) b = 0 := by
  induction zs generalizing b with
  | nil => simp [Z]
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons f bs =>
      rw [List.forall_mem_cons] at h
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.map_cons, Z, Finset.sum_add_distrib, ih h.2 bs hl, zero_add]
      cases f <;> simp [Finset.sum_neg_distrib, h.1]

lemma log_projection (v : ν) (zs : List K) (h : ∀ z ∈ zs, regular z)
    (b : List Bool) (hl : b.length = zs.length) :
    max 0 (Z (zs.map (P.log v)) b) ≤ P.localMax v (relation (oriented b zs)) := by
  rw [← P.log_prod v zs h b hl]
  exact max_le (P.local_nonneg _ _) (P.local_dominates _ _ _ (by simp [relation]))

lemma large (zs : List K) (a : R) (ha : ∀ z ∈ zs, 2*a < P.h2 z) (hne : zs ≠ []) :
    (zs.length : R) * (2*a) < ∑ v ∈ P.V, L (zs.map (P.log v)) := by
  have aux (xs : List K) (hx : ∀ z ∈ xs, 2*a < P.h2 z) :
      (xs.length : R) * (2*a) ≤ ∑ v ∈ P.V, L (xs.map (P.log v)) := by
    induction xs with
    | nil => simp [L]
    | cons x xs ih =>
      rw [List.forall_mem_cons] at hx
      simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, List.map_cons, L,
        Finset.sum_add_distrib]
      rw [add_comm ((xs.length:R) * (2*a))]
      exact add_le_add hx.1.le (ih hx.2)
  cases zs with
  | nil => contradiction
  | cons x xs =>
    rw [List.forall_mem_cons] at ha
    simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, List.map_cons, L,
      Finset.sum_add_distrib]
    rw [add_comm ((xs.length:R) * (2*a))]
    exact add_lt_add_of_lt_of_le ha.1 (aux xs ha.2)

/-- Higher abc on the chart with first coordinate -1. The predicate covered
tracks the tuples whose supports lie in the chosen finite set of places. -/
def Sharp {m e : ℕ} (Q : Equation K m e) (covered : List K → Prop) (charge C : R) : Prop :=
  ∀ ys : List K, ∀ x : K, ys.length = m+1 → ys.head? = some (-1) →
    (ys ++ [x]).sum = 0 → (∀ y ∈ ys ++ [x], y ≠ 0) → Q.eval ys ≠ 0 →
    covered (ys ++ [x]) → P.ht (ys ++ [x]) ≤ 2 * (P.rad (ys ++ [x]) + charge) + C

theorem upper {m e : ℕ} {Q : Equation K m e} {covered : List K → Prop}
    {charge C ρ : R} (hyp : P.Sharp Q covered charge C)
    (zs : List K) (hl : zs.length = m) (h : ∀ z ∈ zs, regular z)
    (hc : ∀ z ∈ zs, P.contact z ≤ ρ) (b : List Bool) (hb : b.length = m)
    (hq : Q.eval (parts (oriented b zs)) ≠ 0)
    (cov : covered (relation (oriented b zs))) :
    P.ht (relation (oriented b zs)) ≤ 2 * (P.badCost + m * ρ + charge) + C := by
  have ht := hyp (parts (oriented b zs)) (oriented b zs).prod
    (by rw [parts_length]; simp [oriented, hl, hb]) rfl
    (relation_sum _) (relation_ne (oriented_regular h)) hq cov
  have hr := P.rad_le zs h ρ hc b
  rw [hl] at hr
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) two_pos.le) le_rfl)

/-- The complete finite-place contradiction given the arithmetic input. -/
theorem grid_bound {m e : ℕ} {Q : Equation K m e} {covered : List K → Prop}
    {charge C ρ a c : R} (hyp : P.Sharp Q covered charge C)
    (root : ∀ x : R, 0 ≤ x → ∃ s : R, 0 ≤ s ∧ s^2 = x)
    (hm : 1 ≤ m) (hc : 0 < c) (hc2 : c^2 = 3*m)
    (gap : c * (2 * (P.badCost + m * ρ + charge) + C) ≤ (m:R) * a)
    (U : Finset K) (reg : ∀ z ∈ U, regular z)
    (bal : ∀ z ∈ U, ∑ v ∈ P.V, P.log v z = 0)
    (big : ∀ z ∈ U, 2*a < P.h2 z)
    (cheap : ∀ z ∈ U, P.contact z ≤ ρ)
    (cov : ∀ zs : List K, zs.length = m → (∀ z ∈ zs, z ∈ U) →
      ∀ b : List Bool, b.length = m → covered (relation (oriented b zs))) :
    U.card ≤ max (e+1) (2^m*e) := by
  by_contra h
  have h' := lt_of_not_ge h
  obtain ⟨zs,hl,hz,hq⟩ := select_tuple Q U
    ((le_max_left _ _).trans_lt h') ((le_max_right _ _).trans_lt h')
  let u := fun v => zs.map (P.log v)
  have hs (v : ν) := root (3*MortSign.V (u v)) (mul_nonneg (by norm_num) (V_nonneg (u v)))
  let s := fun v => Classical.choose (hs v)
  have good (z : K) (h : z ∈ zs) := reg z (hz z h)
  have hsmall := projection_bound P.V m u (fun v _ => by simp [u, hl]) s
    (fun v _ => Classical.choose_spec (hs v)) c _ hc hc2
    (fun b v => P.localMax v (relation (oriented b zs)))
    (fun b hb => P.balanced zs (fun z h => bal z (hz z h)) b (hb.trans hl.symm))
    (fun b hb v _ => P.log_projection v zs good b (hb.trans hl.symm))
    (fun b hb => P.upper hyp zs hl good (fun z h => cheap z (hz z h)) b hb
      (hq b hb) (cov zs hl hz b hb))
  have hlarge := P.large zs a (fun z h => big z (hz z h))
    (by intro he; rw [he, List.length_nil] at hl; omega)
  rw [hl] at hlarge
  apply (not_le_of_gt hlarge)
  apply le_trans hsmall
  calc
    _ = 2 * (c * (2 * (P.badCost + m * ρ + charge) + C)) := by ring
    _ ≤ 2 * ((m:R) * a) := mul_le_mul_of_nonneg_left gap two_pos.le
    _ = _ := by ring

end Places
end
end Morton

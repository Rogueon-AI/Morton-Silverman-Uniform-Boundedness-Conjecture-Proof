import MS.Relation

namespace Morton
open MortGrid MortSign Finset
noncomputable section
open scoped Classical

variable {K R ν : Type*} [Field K] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The logs include the local degree weights. The radical mass is zero at infinity. -/
structure Places (K R ν : Type*) [Field K] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] where
  V : Finset ν
  log : ν → K → R
  mass : ν → R
  bad : ν → Bool
  mass_nn : ∀ v, 0 ≤ mass v
  one : ∀ v, log v 1 = 0
  neg : ∀ v x, log v (-x) = log v x
  inv : ∀ v x, x ≠ 0 → log v x⁻¹ = -log v x
  mul : ∀ v x y, x ≠ 0 → y ≠ 0 → log v (x*y) = log v x + log v y

namespace Places
variable (P : Places K R ν)

def unitAt (v : ν) (x : K) := P.log v x = 0 ∧ P.log v (1-x) = 0
def atBad (v : ν) : R := if P.bad v then P.mass v else 0
def localContact (v : ν) (x : K) : R :=
  if P.bad v then 0 else if P.unitAt v x then 0 else P.mass v
def radAt (v : ν) (ys : List K) : R :=
  if ∀ x ∈ ys, P.log v x = 0 then 0 else P.mass v
def rad (ys : List K) : R := ∑ v ∈ P.V, P.radAt v ys
def badCost : R := ∑ v ∈ P.V, P.atBad v
def contact (x : K) : R := ∑ v ∈ P.V, P.localContact v x
def h2 (x : K) : R := ∑ v ∈ P.V, |P.log v x|
def totalAt (v : ν) (zs : List K) : R := (zs.map (P.localContact v)).sum
def localMax (v : ν) : List K → R
  | [] => 0
  | y::ys => max (P.log v y) (localMax v ys)
def ht (ys : List K) : R := ∑ v ∈ P.V, P.localMax v ys

lemma inv_unit (v : ν) {x : K} (hx : regular x) (hu : P.unitAt v x) :
    P.unitAt v x⁻¹ := by
  have hdiff : 1-x⁻¹ = -(1-x)*x⁻¹ := by
    rw [neg_mul, sub_mul, one_mul, mul_inv_cancel₀ hx.1]
    ring
  constructor
  · rw [P.inv v _ hx.1, hu.1, neg_zero]
  · rw [hdiff, P.mul v _ _ (neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hx.2))) (inv_ne_zero hx.1),
        P.neg, P.inv v _ hx.1, hu.1, hu.2, neg_zero, zero_add]

lemma sign_unit {v : ν} {zs : List K} (h : ∀ z ∈ zs, regular z)
    (hu : ∀ z ∈ zs, P.unitAt v z) (b : List Bool) :
    ∀ z ∈ oriented b zs, P.unitAt v z := by
  induction b generalizing zs with
  | nil => simp [oriented]
  | cons f b ih =>
    cases zs with
    | nil => simp [oriented]
    | cons z zs =>
      rw [List.forall_mem_cons] at h hu
      change ∀ x ∈ signed f z :: oriented b zs, P.unitAt v x
      rw [List.forall_mem_cons]
      refine ⟨?_, ih h.2 hu.2⟩
      cases f
      · exact P.inv_unit v h.1 hu.1
      · exact hu.1

lemma unit_prod (v : ν) (xs : List K) (h : ∀ z ∈ xs, regular z)
    (hu : ∀ z ∈ xs, P.unitAt v z) : P.log v xs.prod = 0 := by
  induction xs with
  | nil => exact P.one v
  | cons z zs ih =>
    rw [List.forall_mem_cons] at h hu
    rw [List.prod_cons, P.mul v _ _ h.1.1 (regular_prod h.2), hu.1.1, ih h.2 hu.2, zero_add]

lemma unit_diff (v : ν) (xs : List K) (h : ∀ z ∈ xs, regular z)
    (hu : ∀ z ∈ xs, P.unitAt v z) (p : K) (hp : p ≠ 0) (hl : P.log v p = 0) :
    ∀ x ∈ differences p xs, P.log v x = 0 := by
  induction xs generalizing p with
  | nil => simp [differences]
  | cons z zs ih =>
    rw [List.forall_mem_cons] at h hu
    rw [differences, List.forall_mem_cons]
    constructor
    · rw [show p - p*z = p*(1-z) by ring, P.mul v _ _ hp (sub_ne_zero.mpr (Ne.symm h.1.2)),
          hl, hu.1.2, zero_add]
    · exact ih h.2 hu.2 _ (mul_ne_zero hp h.1.1) (by rw [P.mul v p z hp h.1.1, hl, hu.1.1, zero_add])

lemma unit_rad (v : ν) (xs : List K) (h : ∀ z ∈ xs, regular z)
    (hu : ∀ z ∈ xs, P.unitAt v z) : P.radAt v (relation xs) = 0 := by
  apply ite_eq_left
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_cons.mp hx with rfl|hx
    · rw [P.neg, P.one]
    · exact P.unit_diff v xs h hu 1 one_ne_zero (P.one v) x hx
  · rw [List.mem_singleton.mp hx, P.unit_prod v xs h hu]

lemma contact_nn (v : ν) (z : K) : 0 ≤ P.localContact v z := by
  unfold localContact
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · exact P.mass_nn v

lemma total_nn (v : ν) (xs : List K) : 0 ≤ P.totalAt v xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (P.contact_nn v x) ih

lemma mass_le (v : ν) (hv : P.bad v = false) (xs : List K) (x : K) (hx : x ∈ xs)
    (hu : ¬ P.unitAt v x) : P.mass v ≤ P.totalAt v xs := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    change P.mass v ≤ P.localContact v z + P.totalAt v zs
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_add_of_le_of_nonneg (by simp [localContact, hv, hu]) (P.total_nn _ _)
    · exact le_add_of_nonneg_of_le (P.contact_nn _ _) (ih hx)

lemma rad_local (v : ν) (zs : List K) (h : ∀ z ∈ zs, regular z) (b : List Bool) :
    P.radAt v (relation (oriented b zs)) ≤ P.atBad v + P.totalAt v zs := by
  have ht : P.radAt v (relation (oriented b zs)) ≤ P.mass v := by
    unfold radAt
    split
    · exact P.mass_nn _
    · exact le_rfl
  cases hv : P.bad v with
  | true =>
    rw [atBad, ite_eq_left hv]
    exact le_add_of_le_of_nonneg ht (P.total_nn _ _)
  | false =>
    simp only [atBad, hv, Bool.false_eq_true, ite_false, zero_add]
    by_cases hall : ∀ z ∈ zs, P.unitAt v z
    · rw [P.unit_rad v _ (oriented_regular h) (P.sign_unit h hall b)]
      exact P.total_nn _ _
    · obtain ⟨x,hx⟩ := not_forall.mp hall
      obtain ⟨hm,hu⟩ := Classical.not_imp.mp hx
      exact ht.trans (P.mass_le v hv zs x hm hu)

lemma total_le (zs : List K) (ρ : R) (hc : ∀ z ∈ zs, P.contact z ≤ ρ) :
    ∑ v ∈ P.V, P.totalAt v zs ≤ zs.length * ρ := by
  induction zs with
  | nil => simp [totalAt]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hc
    simp only [totalAt, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm ((xs.length:R)*ρ)]
    exact add_le_add hc.1 (ih hc.2)

theorem rad_le (zs : List K) (h : ∀ z ∈ zs, regular z) (ρ : R)
    (hc : ∀ z ∈ zs, P.contact z ≤ ρ) (b : List Bool) :
    P.rad (relation (oriented b zs)) ≤ P.badCost + zs.length * ρ := by
  apply le_trans (Finset.sum_le_sum fun v _ => P.rad_local v zs h b)
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl (P.total_le zs ρ hc)

end Places
end
end Morton

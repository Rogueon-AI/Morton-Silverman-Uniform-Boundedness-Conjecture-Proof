import MS.Uniform

namespace Morton
open Finset
noncomputable section
variable {R α I : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The completeness property needed in this construction. -/
def HasInfima (R : Type*) [LinearOrder R] [Zero R] : Prop :=
  ∀ u : ℕ → R, (∀ n, 0 ≤ u n) → ∃ x : R, (∀ n, x ≤ u n) ∧
    (∀ y : R, (∀ n, y ≤ u n) → y ≤ x)

/-- Input supplied by the local estimates in a fixed set of coordinates. -/
structure Estimate (f : α → α) (g : α → R) (d : ℕ) (E : R) : Prop where
  nn : ∀ p, 0 ≤ g p
  pos : 0 ≤ E
  upper : ∀ p, g (f p) + E ≤ (d : R) * (g p + E)
  lower : ∀ p, (d : R) * (g p - E) ≤ g (f p) - E

structure Canonical (f : α → α) (g h : α → R) (d : ℕ) (E : R) : Prop where
  nn : ∀ p, 0 ≤ h p
  scale : ∀ p, h (f p) = (d : R) * h p
  upper : ∀ p, h p ≤ g p + E
  lower : ∀ p, g p - E ≤ h p

variable {f : α → α} {g h : α → R} {d : ℕ} {E : R}

/-- The infimum of the descending upper envelopes gives the canonical height.
The first term can be dropped, which gives the exact scaling equation. -/
theorem Estimate.construct (est : Estimate f g d E) (hd : 2 ≤ d) (complete : HasInfima R) :
    ∃ h : α → R, Canonical f g h d E := by
  have hd' : 0 < (d : R) := Nat.cast_pos.mpr (by omega)
  let u (p : α) (n : ℕ) := (g (f^[n] p) + E) / (d : R)^n
  have nu (p : α) (n : ℕ) : 0 ≤ u p n :=
    div_nonneg (add_nonneg (est.nn _) est.pos) (pow_nonneg hd'.le n)
  choose h lo hi using fun p => complete (u p) (nu p)
  have first (p : α) : u p 0 = g p + E := by simp [u]
  have shift (p : α) (n : ℕ) : u (f p) n = d * u p (n+1) := by
    unfold u
    rw [Function.iterate_succ_apply, pow_succ, ← div_div, mul_div_cancel₀ _ hd'.ne']
  refine ⟨h, fun p => hi p 0 (nu p), ?_, fun p => (lo p 0).trans_eq (first p), ?_⟩
  · intro p
    apply le_antisymm
    · apply (div_le_iff₀' hd').mp
      apply hi
      intro n
      cases n with
      | zero =>
        rw [first, div_le_iff₀' hd']
        exact (lo (f p) 0).trans ((first (f p)).le.trans (est.upper p))
      | succ n =>
        rw [div_le_iff₀' hd', ← shift]
        exact lo _ _
    · apply hi
      intro n
      rw [shift]
      exact mul_le_mul_of_nonneg_left (lo p (n+1)) hd'.le
  · intro p
    apply hi
    intro n
    apply (le_div_iff₀' (pow_pos hd' n)).mpr
    have lower : (d : R)^n * (g p - E) ≤ g (f^[n] p) - E := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, Function.iterate_succ_apply']
        exact (mul_le_mul_of_nonneg_left ih hd'.le).trans (est.lower _)
    exact lower.trans ((sub_le_self _ est.pos).trans (le_add_of_nonneg_right est.pos))

omit [IsStrictOrderedRing R] in
/-- The comparison along the full orbit, in particular the error tends to zero
after division by d^n. -/
theorem Canonical.compare (c : Canonical f g h d E) (p : α) (n : ℕ) :
    g (f^[n] p) - E ≤ (d : R)^n * h p ∧ (d : R)^n * h p ≤ g (f^[n] p) + E := by
  rw [← MortOrbit.iterate_height c.scale]
  exact ⟨c.lower _, c.upper _⟩

/-- On a common dynamical system, even distinct ordinary heights at uniformly
bounded distance give the same canonical height. -/
theorem Canonical.le_of_bounded {g' h' : α → R} {E' L : R}
    (c : Canonical f g h d E) (c' : Canonical f g' h' d E')
    (arch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R)) (hd : 2 ≤ d)
    (bd : ∀ p, g p ≤ g' p + L) (p : α) : h p ≤ h' p := by
  by_contra hn
  have hp := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨n,hn5,hb⟩ := MortParameters.large_multiple arch hp (L + E + E' + 1) 5
  have hpow : (n : R) ≤ (d : R)^n := by
    rw [← Nat.cast_pow, Nat.cast_le]
    have hn2 : n ≤ n^2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by omega : n ≤ n^2+1) (MortParameters.quadratic_le_pow hd hn5)
  have hu := (c.compare p n).2
  have hl := (c'.compare p n).1
  have hc : (d : R)^n * (h p - h' p) ≤ L + E + E' := by
    rw [mul_sub, sub_le_iff_le_add]
    calc
      _ ≤ g' (f^[n] p) + L + E := hu.trans (add_le_add_left (bd _) _)
      _ = L + E + E' + (g' (f^[n] p) - E') := by ring
      _ ≤ _ := add_le_add_right hl _
  exact (not_le_of_gt (lt_add_one _)) (hb.trans ((mul_le_mul_of_nonneg_right hpow hp.le).trans hc))

theorem Canonical.unique {h' : α → R} {E' : R} (c : Canonical f g h d E)
    (c' : Canonical f g h' d E') (arch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R)) (hd : 2 ≤ d) :
    h = h' := by
  funext p
  exact le_antisymm (c.le_of_bounded (L := 0) c' arch hd (by simp) p)
    (c'.le_of_bounded (L := 0) c arch hd (by simp) p)

theorem Canonical.iterate_le {B H η : R} (c : Canonical f g h d (B * H))
    (hd : 2 ≤ d) (hη : 0 ≤ η) (hH : 0 ≤ H) (S : Finset α) [DecidableEq α]
    (hs : ∀ p ∈ S, h p ≤ η * H) (p : α) (hp : p ∈ S ∪ S.image f) (n : ℕ) :
    g (f^[n] p) ≤ B * H + (d : R)^n * d * η * H := by
  have h1 : 1 ≤ (d : R) := by rw [← Nat.cast_one, Nat.cast_le]; omega
  have hh : h p ≤ (d : R) * (η * H) := by
    rcases mem_union.mp hp with hp | hp
    · exact (hs p hp).trans (le_mul_of_one_le_left (mul_nonneg hη hH) h1)
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      rw [c.scale]
      exact mul_le_mul_of_nonneg_left (hs q hq) (Nat.cast_nonneg _)
  have hb := (c.compare p n).1.trans (mul_le_mul_of_nonneg_left hh
    (pow_nonneg (Nat.cast_nonneg _) n))
  rw [sub_le_iff_le_add] at hb
  exact hb.trans_eq (by ring)

variable {P : I → Type*}

/-- Uniform ordinary-height Northcott implies the bounded part of the
canonical-height argument, in the minimizing coordinates for each map. -/
theorem bounded_part (f : (i : I) → P i → P i) (g h : (i : I) → P i → R)
    (H : I → R) (d : ℕ) (B : R) (hB : 0 ≤ B)
    (can : ∀ i, Canonical (f i) (g i) (h i) d (B * H i))
    (north : ∀ X : R, ∃ N : ℕ, ∀ i, ∀ S : Finset (P i), (∀ p ∈ S, g i p ≤ X) → S.card ≤ N) :
    BoundedPart h H := by
  intro X
  obtain ⟨N,hN⟩ := north (X + B * X)
  refine ⟨N, ?_⟩
  intro i hi S hs
  apply hN
  intro p hp
  exact (sub_le_iff_le_add.mp ((can i).lower p)).trans
    (add_le_add ((hs p hp).trans hi) (mul_le_mul_of_nonneg_left hi hB))

end
end Morton

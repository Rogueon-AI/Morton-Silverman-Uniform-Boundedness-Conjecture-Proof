import MSPN.Model

/-!
# From normalized polarized lifts to the target
Theorems in this module do not assert that such lifts have been produced.
The two outstanding geometric constructions are visible as explicit premises.
-/
namespace MSPN
open Filter Function Module Height
open scoped Classical
noncomputable section

variable {N d D : ℕ} {seq : ∀ i, Large N d D i}

theorem finite_of_repeat {X : Type} (f : X → X) {x : X} (hx : MortOrbit.Preperiodic f x) :
    (forwardOrbit f x).Finite := by
  obtain ⟨a,b,hab,he⟩ := hx
  have aux (k : ℕ) : ∃ l < b, f^[l] x = f^[k] x := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h : k < b
      · exact ⟨k,h,rfl⟩
      have lt : k - b + a < k := by omega
      obtain ⟨l,hl,eq⟩ := ih _ lt
      refine ⟨l,hl,eq.trans ?_⟩
      calc
        f^[k-b+a] x = f^[k-b] (f^[b] x) := by rw [iterate_add_apply,he]
        _ = f^[k] x := by rw [← iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt h)]
  apply (Set.finite_range (fun i : Fin b => f^[i.val] x)).subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨l,hl,heq⟩ := aux k
  exact ⟨⟨l,hl⟩,heq⟩

/-- A homogeneous certificate restricted to a subvariety. The coefficient
height bound is separate from the polynomial identities. -/
structure Polarized {K : Type} [Field K] [NumberField K] {q : ℕ}
    (Y : Set (Pt K q)) (g : Y → Y) (e : ℕ) (budget : ℝ) where
  r : ℕ
  A : Fin (q+1) × Fin (q+1) → MvPolynomial (Fin (q+1)) K
  G : Fin (q+1) → MvPolynomial (Fin (q+1)) K
  homog : ∀ t, (A t).IsHomogeneous r
  growth_id : ∀ (z : Y) k, ∑ j, (A (k,j)).eval z.val.rep * (G j).eval z.val.rep =
    (z.val.rep k)^(r+e)
  action : ∀ z : Y, ∃ h : (fun j => (G j).eval z.val.rep) ≠ 0,
    (g z).val = Projectivization.mk K _ h
  coeff : Real.log (Nat.card (Fin (q+1)) ^ totalWeight K * max (mulHeightBound A) 1) /
    totalWeight K ≤ budget

theorem Polarized.growth {K : Type} [Field K] [NumberField K] {q e : ℕ}
    {Y : Set (Pt K q)} {g : Y → Y} {budget : ℝ} (P : Polarized Y g e budget) (z : Y) :
    (e:ℝ) * normalizedProjectiveHeight z.val - budget ≤
      normalizedProjectiveHeight (g z).val := by
  obtain ⟨h,he⟩ := P.action z
  have hh := orbit_height_lower P.A P.G P.homog z.val.rep (P.growth_id z)
  have hr : ht z.val.rep = normalizedProjectiveHeight z.val := by
    unfold ht normalizedProjectiveHeight
    rw [NumberField.totalWeight_eq_finrank]
    have hr := Projectivization.logHeight_mk z.val.rep_nonzero
    rw [Projectivization.mk_rep] at hr
    rw [hr]
  rw [hr] at hh
  apply (sub_le_sub_left P.coeff _).trans
  apply hh.trans
  rw [he]
  unfold ht normalizedProjectiveHeight
  rw [Projectivization.logHeight_mk,NumberField.totalWeight_eq_finrank]

/-- The new projective spaces can differ from the original one. The maps
back to the ambient space have finite fibers and commute with a fixed iterate.
The lifted marks are required to come from the original finite samples. -/
structure Lift (M : Model seq) where
  q : ℕ
  e : ℕ
  he : 1 < e
  period : ℕ
  C : ℝ
  Y : ∀ i, Set (Pt (seq (M.sub i)).K q)
  g : ∀ i, Y i → Y i
  ν : ∀ i, Y i → Pt (seq (M.sub i)).K N
  T : Type
  [infinite : Infinite T]
  rep : ∀ i, T → Y i
  scale : ∀ᶠ i in atTop, 0 ≤ M.H i
  comm : ∀ᶠ i in atTop, Semiconj (ν i) (g i) (seq (M.sub i)).f^[period]
  fibers : ∀ᶠ i in atTop, ∀ y, (ν i ⁻¹' {y}).Finite
  cert : ∀ᶠ i in atTop, Nonempty (Polarized (Y i) (g i) e (C * M.H i))
  marked : ∀ t, ∀ᶠ i in atTop, ∃ x ∈ (seq (M.sub i)).S,
    ν i (rep i t) ∈ forwardOrbit (seq (M.sub i)).f x
  sep : ∀ x y, x ≠ y → ∀ᶠ i in atTop, rep i x ≠ rep i y

attribute [instance] Lift.infinite

/-- A specialized lift has uniformly controlled iterates. -/
def Lift.Controlled {M : Model seq} (B : Lift M) : Prop :=
  ∀ x, ∀ᶠ i in atTop, ∀ n : ℕ,
    normalizedProjectiveHeight (((B.g i)^[n] (B.rep i x)).val) ≤
      max 1 (B.C / ((B.e:ℝ)-1)) * M.H i

theorem Lift.control {M : Model seq} (B : Lift M) :
    B.Controlled ∧ Tendsto M.H atTop atTop := by
  let values (i : ℕ) (z : B.Y i) := normalizedProjectiveHeight z.val
  have hn : UniformNorthcott values := by
    have h := uniformNorthcott_projective (Fin (B.q+1)) (fun i : ℕ => (seq (M.sub i)).K)
      (D := D) (fun i => (seq (M.sub i)).degree)
    intro b
    obtain ⟨k,hk⟩ := h b
    exact ⟨k,fun i m u hu hb => hk i m (fun z => (u z).val)
      (Subtype.val_injective.comp hu) hb⟩
  have growth : ∀ᶠ i in atTop, ∀ z, (B.e:ℝ) * values i z - B.C * M.H i ≤
      values i (B.g i z) := by
    filter_upwards [B.cert] with i hi
    exact hi.some.growth
  have mark : ∀ t, ∀ᶠ i in atTop,
      (forwardOrbit (seq (M.sub i)).f (B.ν i (B.rep i t))).Finite := by
    intro t
    filter_upwards [B.marked t] with i hi
    obtain ⟨x,hx,k,hk⟩ := hi
    apply (finite_of_repeat _ ((seq (M.sub i)).marked x hx)).subset
    rintro _ ⟨l,rfl⟩
    refine ⟨l+k, ?_⟩
    dsimp only at hk ⊢
    rw [iterate_add_apply,hk]
  have he : (1:ℝ) < B.e := by exact_mod_cast B.he
  exact orbit_bound_and_divergence B.g (fun i => (seq (M.sub i)).f)
    B.ν B.rep he hn B.scale B.comm B.fibers growth mark B.sep

/-- Conditional theorem. Good records the intended additional geometric
structure on the lift. The two premises are not established by this file.
In particular, extendSections is stronger than quoting Vojta's statement:
it still requires the construction and estimates on the smooth product. -/
theorem uniform_of_geometric_inputs
    (Good : ∀ (s : ∀ i, Large N d D i) (M : Model s), Lift M → Prop)
    (extract : ∀ s, ∃ (M : Model s) (B : Lift M), Good s M B ∧ M.Reconstructs)
    (extendSections : ∀ s M B, Good s M B → B.Controlled → M.Extends) :
    Uniform N d D := by
  apply uniform_of_no_sequence
  intro s
  obtain ⟨M,B,hgood,hlo⟩ := extract s
  obtain ⟨hc,ht⟩ := B.control
  exact M.incompatible ht hlo (extendSections s M B hgood hc)

end
end MSPN

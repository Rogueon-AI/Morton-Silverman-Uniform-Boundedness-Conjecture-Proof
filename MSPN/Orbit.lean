import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Northcott

/-!
# Forward orbits, heights and Northcott's property

Sections 4–6 of the audit. At each ordinary index the source type can be the
subtype of points satisfying the specialized equations. The commutation and
growth hypotheses then hold on the entire source, including later iterates.
The source, target and maps can vary with the index.
-/

namespace MSPN

open Filter Function Set

variable {X Y : Type*}

/-- All forward iterates, including the starting point. -/
def forwardOrbit (f : X → X) (x : X) : Set X :=
  range fun n : ℕ => f^[n] x

theorem mapsTo_forwardOrbit (f : X → X) (x : X) :
    MapsTo f (forwardOrbit f x) (forwardOrbit f x) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, iterate_succ_apply' f n x⟩

/-- The union of the marked orbits is infinite and forward invariant. -/
theorem marked_orbits {T : Type*} [Infinite T] (f : X → X) {P : T → X}
    (hP : Injective P) :
    (⋃ t, forwardOrbit f (P t)).Infinite ∧
      MapsTo f (⋃ t, forwardOrbit f (P t)) (⋃ t, forwardOrbit f (P t)) := by
  constructor
  · apply (infinite_range_of_injective hP).mono
    rintro _ ⟨t, rfl⟩
    exact mem_iUnion.mpr ⟨t, 0, rfl⟩
  · intro x hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨t, mapsTo_forwardOrbit f (P t) ht⟩

/-- A fixed element of the marked union has preperiodic representatives on
a tail. This argument uses compatibility at finitely many successive points.
It does not require the orbit over the field of sequences to be finite. -/
theorem eventually_finite_forwardOrbit_of_marked {ι T : Type*} {A : ι → Type*}
    {l : Filter ι} {P : T → X} {f : X → X} (F : ∀ i, A i → A i)
    (rep : ∀ i, X → A i)
    (step : ∀ z ∈ ⋃ t, forwardOrbit f (P t), ∀ᶠ i in l, rep i (f z) = F i (rep i z))
    (marks : ∀ t, ∀ᶠ i in l, (forwardOrbit (F i) (rep i (P t))).Finite)
    {x : X} (hx : x ∈ ⋃ t, forwardOrbit f (P t)) :
    ∀ᶠ i in l, (forwardOrbit (F i) (rep i x)).Finite := by
  obtain ⟨t, n, rfl⟩ := mem_iUnion.mp hx
  clear hx
  change ∀ᶠ i in l, (forwardOrbit (F i) (rep i (f^[n] (P t)))).Finite
  induction n with
  | zero => exact marks t
  | succ n ih =>
    rw [iterate_succ_apply']
    filter_upwards [ih, step (f^[n] (P t)) (mem_iUnion.mpr ⟨t, n, rfl⟩)] with i hi hs
    rw [hs]
    apply hi.subset
    rintro _ ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩

/-- Invariance of the inverse image under the lifted map. -/
theorem mapsTo_lifted_marks {g : X → X} {f : Y → Y} {ν : X → Y} {p : ℕ}
    {S : Set Y} (comm : Semiconj ν g f^[p]) (hS : MapsTo f S S) :
    MapsTo g (ν ⁻¹' S) (ν ⁻¹' S) := by
  intro x hx
  change ν (g x) ∈ S
  rw [comm x]
  exact hS.iterate p hx

/-- The induced map on the nonempty finite family of maximal components
has a cycle. The hypothesis is equality of the image with a component. -/
theorem exists_periodic_component {f : X → X} {M : Set (Set X)}
    (hM : M.Finite) (hne : M.Nonempty) (hmap : MapsTo (image f) M M) :
    ∃ W ∈ M, ∃ p : ℕ, 0 < p ∧ f^[p] '' W = W := by
  obtain ⟨U, hU⟩ := hne
  let _ : Finite M := hM
  let seq : ℕ → M := fun n => ⟨(image f)^[n] U, hmap.iterate n hU⟩
  have repeat_at : ∃ a b, a < b ∧ seq a = seq b := by
    obtain ⟨a, b, hne', heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  obtain ⟨a, b, hab, heq⟩ := repeat_at
  refine ⟨(seq a).val, (seq a).property, b - a, Nat.sub_pos_of_lt hab, ?_⟩
  change image f^[b - a] ((image f)^[a] U) = (image f)^[a] U
  rw [image_iterate_eq, ← iterate_add_apply, Nat.sub_add_cancel hab.le]
  exact congrArg Subtype.val heq.symm

/-- Scalar Northcott implies projective Northcott over a fixed field.
Divide by one nonzero coordinate and bound each resulting scalar by the
height of the two corresponding coordinates. -/
theorem projective_northcott_of_scalar {K : Type*} [Field K]
    [Height.AdmissibleAbsValues K] [Northcott (Height.logHeight₁ (K := K))]
    (J : Type*) [Finite J] :
    Northcott (Projectivization.logHeight (K := K) (ι := J)) := by
  let P := Projectivization K (J → K)
  have pivot : ∀ x : P, ∃ j : J, x.rep j ≠ 0 :=
    fun x => Function.ne_iff.mp x.rep_nonzero
  choose c hc using pivot
  let u : P → J → K := fun x => (x.rep (c x))⁻¹ • x.rep
  have hu : Injective u := by
    intro x y hxy
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep (c x) * (y.rep (c y))⁻¹, ?_⟩
    rw [mul_smul]
    change x.rep (c x) • u y = x.rep
    rw [← hxy]
    exact smul_inv_smul₀ (hc x) x.rep
  constructor
  intro B
  have hs : {v : J → K | ∀ j, Height.logHeight₁ (v j) ≤ B}.Finite :=
    Set.Finite.pi' (t := fun _ : J => {a : K | Height.logHeight₁ a ≤ B})
      fun _ => Northcott.finite_le B
  apply (hs.preimage hu.injOn).subset
  intro x hx j
  change Height.logHeight₁ ((x.rep (c x))⁻¹ * x.rep j) ≤ B
  rw [mul_comm, ← div_eq_mul_inv, Height.logHeight₁_div_eq_logHeight]
  have hpair : x.rep ∘ ![j, c x] = ![x.rep j, x.rep (c x)] := by
    funext k
    fin_cases k <;> rfl
  rw [← hpair]
  refine (Height.logHeight_comp_le _ _).trans ?_
  rw [← Projectivization.logHeight_mk x.rep_nonzero, Projectivization.mk_rep]
  exact hx

/-- Section 5. Northcott gives coordinates of minimum height on an orbit.
The displayed comparison is (1) for the new representative. -/
theorem exists_minimizing_coordinates (Γ : Type*) [Monoid Γ] [MulAction Γ X]
    (h : X → ℝ) [Northcott h] (c : X) :
    ∃ γ : Γ, ∀ δ : Γ, (1 + h (γ • c)) - 1 ≤ h (δ • (γ • c)) := by
  obtain ⟨_, ⟨γ, rfl⟩, hmin⟩ := Northcott.exists_min_image h
    (range fun γ : Γ => γ • c) ⟨1 • c, 1, rfl⟩
  refine ⟨γ, fun δ => ?_⟩
  rw [add_sub_cancel_left, ← mul_smul]
  exact hmin _ ⟨δ * γ, rfl⟩

/-- The orbit above a preperiodic point lies in a finite union of finite
fibers. Neither the number of fibers nor their sizes need a uniform bound. -/
theorem finite_forwardOrbit_of_semiconj {g : X → X} {f : Y → Y} {ν : X → Y}
    {p : ℕ} {x : X} (comm : Semiconj ν g f^[p])
    (fib : ∀ y, (ν ⁻¹' {y}).Finite) (hx : (forwardOrbit f (ν x)).Finite) :
    (forwardOrbit g x).Finite := by
  apply (hx.preimage' fun y _ => fib y).subset
  rintro _ ⟨n, rfl⟩
  refine ⟨p * n, ?_⟩
  change f^[p * n] (ν x) = ν (g^[n] x)
  rw [iterate_mul]
  exact (comm.iterate_right n x).symm

/-- Inequality (2) at a single index. The maximum exists on the whole finite
orbit, so one index works simultaneously for every iteration count. -/
theorem height_bound_of_finite_forwardOrbit {g : X → X} {h : X → ℝ} {x : X}
    {e C H : ℝ} (he : 1 < e) (hH : 0 ≤ H)
    (growth : ∀ z, e * h z - C * H ≤ h (g z)) (hx : (forwardOrbit g x).Finite) :
    ∀ n : ℕ, h (g^[n] x) ≤ max 1 (C / (e - 1)) * H := by
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image (forwardOrbit g x) h hx ⟨x, 0, rfl⟩
  have hstep := (growth z).trans (hmax _ (mapsTo_forwardOrbit g x hz))
  intro n
  calc
    h (g^[n] x) ≤ h z := hmax _ ⟨n, rfl⟩
    _ ≤ C / (e - 1) * H := by
      rw [div_mul_eq_mul_div₀, le_div_iff₀ (sub_pos.mpr he), mul_comm, sub_mul, one_mul]
      exact sub_le_comm.mp hstep
    _ ≤ max 1 (C / (e - 1)) * H := mul_le_mul_of_nonneg_right (le_max_right _ _) hH

section Northcott

variable {ι : Type*} {A : ι → Type*} {l : Filter ι} {h : ∀ i, A i → ℝ}

/-- For a fixed height cutoff, the number of distinct points below it is
bounded independently of the field index. -/
def UniformNorthcott (h : ∀ i, A i → ℝ) : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, ∀ (i : ι) (m : ℕ) (u : Fin m → A i),
    Injective u → (∀ j, h i (u j) ≤ B) → m ≤ N

/-- A common ambient space with Northcott's property supplies the uniform
counts. In the application it is the space of points of degree at most D. -/
theorem uniformNorthcott_of_embeddings (h₀ : X → ℝ) [Northcott h₀]
    (v : ∀ i, A i ↪ X) (hv : ∀ i z, h₀ (v i z) ≤ h i z) :
    UniformNorthcott h := by
  intro B
  let S := {x : X | h₀ x ≤ B}
  let _ : Fintype S := (Northcott.finite_le (h := h₀) B).fintype
  refine ⟨Fintype.card S, fun i m u hu hB => ?_⟩
  let w : Fin m → S := fun j => ⟨v i (u j), (hv i _).trans (hB j)⟩
  have hw : Injective w := fun _ _ heq => hu ((v i).injective (congrArg Subtype.val heq))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective w hw

/-- If arbitrarily long distinct lists eventually have height bounded by
C times the scale, then the scale tends to infinity. -/
theorem tendsto_height_scale_of_lists {C : ℝ} {H : ι → ℝ}
    (hN : UniformNorthcott h) (hC : 0 ≤ C)
    (lists : ∀ m : ℕ, ∀ᶠ i in l, ∃ u : Fin m → A i,
      Injective u ∧ ∀ j, h i (u j) ≤ C * H i) :
    Tendsto H l atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨N, hcount⟩ := hN (C * B)
  refine (lists (N + 1)).mono fun i hlist => ?_
  obtain ⟨u, hinj, hu⟩ := hlist
  exact le_of_not_gt fun hlt => Nat.not_succ_le_self N
    (hcount i _ u hinj fun j => (hu j).trans (mul_le_mul_of_nonneg_left hlt.le hC))

/-- The specialization tails may depend on the individual marks and pairs.
Only finitely many of those tails are intersected for each fixed cutoff. -/
theorem tendsto_height_scale_of_marks {T : Type*} [Infinite T] {C : ℝ} {H : ι → ℝ}
    (hN : UniformNorthcott h) (hC : 0 ≤ C) (rep : ∀ i, T → A i)
    (sep : ∀ x y, x ≠ y → ∀ᶠ i in l, rep i x ≠ rep i y)
    (bound : ∀ x, ∀ᶠ i in l, h i (rep i x) ≤ C * H i) :
    Tendsto H l atTop := by
  apply tendsto_height_scale_of_lists hN hC
  intro m
  let u : Fin m → T := fun j => Infinite.natEmbedding T j.val
  have hu : Injective u := (Infinite.natEmbedding T).injective.comp Fin.val_injective
  have hsep : ∀ᶠ i in l, ∀ j k : Fin m, j ≠ k → rep i (u j) ≠ rep i (u k) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ hne => (hne hjk).elim
    · exact (sep _ _ (hu.ne hjk)).mono fun _ hne _ => hne
  have hb : ∀ᶠ i in l, ∀ j : Fin m, h i (rep i (u j)) ≤ C * H i :=
    eventually_all.mpr fun j => bound (u j)
  refine (hsep.and hb).mono fun i hi => ⟨rep i ∘ u, ?_, hi.2⟩
  exact fun j k heq => by_contra fun hne => hi.1 j k hne heq

/-- Section 6, combining the finite-fiber argument and divergence. All
iterations at a given index use the same specialized maps. Preperiodicity is
assumed only for the images of the marks, on a tail for each mark. -/
theorem orbit_bound_and_divergence {T : Type*} [Infinite T] {B : ι → Type*}
    {C e : ℝ} {H : ι → ℝ} {p : ℕ}
    (g : ∀ i, A i → A i) (f : ∀ i, B i → B i) (ν : ∀ i, A i → B i)
    (rep : ∀ i, T → A i) (he : 1 < e) (hN : UniformNorthcott h)
    (hH : ∀ᶠ i in l, 0 ≤ H i)
    (comm : ∀ᶠ i in l, Semiconj (ν i) (g i) (f i)^[p])
    (fib : ∀ᶠ i in l, ∀ y, (ν i ⁻¹' {y}).Finite)
    (growth : ∀ᶠ i in l, ∀ z, e * h i z - C * H i ≤ h i (g i z))
    (preper : ∀ x, ∀ᶠ i in l, (forwardOrbit (f i) (ν i (rep i x))).Finite)
    (sep : ∀ x y, x ≠ y → ∀ᶠ i in l, rep i x ≠ rep i y) :
    (∀ x, ∀ᶠ i in l, ∀ n : ℕ, h i ((g i)^[n] (rep i x)) ≤ max 1 (C / (e - 1)) * H i) ∧
      Tendsto H l atTop := by
  have hb : ∀ x, ∀ᶠ i in l, ∀ n : ℕ,
      h i ((g i)^[n] (rep i x)) ≤ max 1 (C / (e - 1)) * H i := by
    intro x
    filter_upwards [hH, comm, fib, growth, preper x] with i hi hc hf hg hp
    exact height_bound_of_finite_forwardOrbit he hi hg
      (finite_forwardOrbit_of_semiconj hc hf hp)
  exact ⟨hb, tendsto_height_scale_of_marks hN (zero_le_one.trans (le_max_left 1 _))
    rep sep fun x => (hb x).mono fun _ hi => hi 0⟩

end Northcott

end MSPN

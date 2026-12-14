import MSPN.Comparison
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic

/-!
# Specializing tensor grids over an ultraproduct of number fields

We specialize the common matrix, the factor columns, and the independent
scalars of whole tuple lifts. Determinants, coordinate ratios, and every
entry of the lifted tuple agree on one common large set of indices.
-/

namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

namespace GridData
variable {n : ℕ}

theorem initial_ne_zero {K : Type} [Field K] (g : GridData n K)
    (hc : g.C.det ≠ 0) (hd : ∀ s, g.denominator s ≠ 0) (hw : ∀ t, g.scale t ≠ 0) :
    gridValue g.labels g.lift (fun _ => false) ≠ 0 := by
  refine ne_of_eq_of_ne (gridValue_pair g.x g.z g.star g.i g.l g.columns g.C g.scale
    (fun _ => false)) ?_
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (hw t))
    (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ ?_))
  change g.D s (g.i s) (g.star s) * g.D s (g.l s) (g.z s) ≠ 0
  rw [mul_comm]
  exact hd s

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
  (g : GridData n (Ultrafield u F))

/-- The dimensions and all labels are unchanged. -/
abbrev specialize (i : ι) : GridData n (F i) where
  a := g.a
  b := g.b
  x := g.x
  z := g.z
  star := g.star
  i := g.i
  l := g.l
  columns := fun s j k => Ultrafield.rep (g.columns s j k) i
  C := Matrix.of fun r k => Ultrafield.rep (g.C r k) i
  scale := fun t => Ultrafield.rep (g.scale t) i

private theorem mk_det {σ : Type} [Fintype σ] [DecidableEq σ]
    (A : ∀ i, Matrix σ σ (F i)) :
    Ultrafield.mk (u := u) (fun i => (A i).det) =
      (Matrix.of fun j k => Ultrafield.mk (u := u) (fun i => A i j k)).det := by
  let M := Matrix.of fun j k i => A i j k
  have h : M.det = fun i => (A i).det := funext fun i => (Pi.evalRingHom F i).map_det M
  rw [← h, RingHom.map_det]
  rfl

theorem mk_C_det :
    Ultrafield.mk (u := u) (fun i => (g.specialize i).C.det) = g.C.det := by
  refine (mk_det (σ := Fin n → Fin g.a) (u := u) (fun i => (g.specialize i).C)).trans ?_
  congr 1
  ext j k
  exact Ultrafield.mk_rep _

theorem mk_D (s : Fin n) (j : Fin g.a) (y : Fin g.b) :
    Ultrafield.mk (u := u) (fun i => (g.specialize i).D s j y) = g.D s j y := by
  let A (i : ι) : Matrix (Fin g.a) (Fin g.a) (F i) := (Matrix.of fun r l => (g.specialize i).columns s (g.x s l) r).updateCol j
    ((g.specialize i).columns s y)
  change Ultrafield.mk (u := u) (fun i => (A i).det) = _
  refine (mk_det (u := u) A).trans ?_
  unfold D replacementDet
  congr 1
  ext r k
  by_cases h : k = j <;> simp [A, specialize, h]

theorem mk_numerator (s : Fin n) :
    Ultrafield.mk (u := u) (fun i => (g.specialize i).numerator s) = g.numerator s := by
  rw [numerator, ← g.mk_D, ← g.mk_D, ← map_mul]
  rfl

theorem mk_denominator (s : Fin n) :
    Ultrafield.mk (u := u) (fun i => (g.specialize i).denominator s) = g.denominator s := by
  rw [denominator, ← g.mk_D, ← g.mk_D, ← map_mul]
  rfl

theorem mk_ratio (s : Fin n) :
    Ultrafield.mk (u := u)
      (fun i => (g.specialize i).numerator s / (g.specialize i).denominator s) =
      g.numerator s / g.denominator s := by
  rw [← g.mk_numerator, ← g.mk_denominator, ← Ultrafield.mk_div]
  rfl

theorem mk_lift (t : Fin n → Fin g.b) (r : Fin n → Fin g.a) :
    Ultrafield.mk (u := u) (fun i => (g.specialize i).lift t r) = g.lift t r := by
  let C := fun k => Ultrafield.rep (g.C r k)
  let V := fun (k : Fin n → Fin g.a) s => Ultrafield.rep (g.columns s (t s) (k s))
  have h : (fun i => (g.specialize i).lift t r) =
      Ultrafield.rep (g.scale t) * ∑ k, C k * ∏ s, V k s := by
    funext i
    simp only [lift, specialize, C, V, Matrix.of_apply, Pi.mul_apply,
      Finset.sum_apply, Finset.prod_apply]
  rw [h]
  simp only [map_mul, map_sum, map_prod, Ultrafield.mk_rep, C, V, lift]

theorem specialize_eventually (hc : g.C.det ≠ 0)
    (hd : ∀ s, g.denominator s ≠ 0) (hw : ∀ t, g.scale t ≠ 0) :
    ∀ᶠ i in u, gridValue (g.specialize i).labels (g.specialize i).lift (fun _ => false) ≠ 0 ∧
      (∀ s, Ultrafield.rep (g.numerator s / g.denominator s) i =
        (g.specialize i).numerator s / (g.specialize i).denominator s) ∧
      ∀ t : Fin n → Fin g.b, (g.specialize i).lift t =
        (fun r => Ultrafield.rep (g.lift t r) i) := by
  have hC : ∀ᶠ i in u, (g.specialize i).C.det ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rw [g.mk_C_det]; exact hc)
  have hD : ∀ᶠ i in u, ∀ s, (g.specialize i).denominator s ≠ 0 :=
    eventually_all.mpr fun s => Ultrafield.mk_ne_zero.mp (by rw [g.mk_denominator]; exact hd s)
  have hS : ∀ᶠ i in u, ∀ t : Fin n → Fin g.b, (g.specialize i).scale t ≠ 0 :=
    eventually_all.mpr fun t => Ultrafield.mk_ne_zero.mp (by
      change Ultrafield.mk (Ultrafield.rep (g.scale t)) ≠ 0
      rw [Ultrafield.mk_rep]; exact hw t)
  have hR : ∀ᶠ i in u, ∀ s, Ultrafield.rep (g.numerator s / g.denominator s) i =
      (g.specialize i).numerator s / (g.specialize i).denominator s :=
    eventually_all.mpr fun s => (Ultrafield.mk_eq_iff.mp (g.mk_ratio s)).mono fun _ h => h.symm
  have hL : ∀ᶠ i in u, ∀ t : Fin n → Fin g.b, ∀ r : Fin n → Fin g.a,
      (g.specialize i).lift t r = Ultrafield.rep (g.lift t r) i :=
    eventually_all.mpr fun t => eventually_all.mpr fun r => Ultrafield.mk_eq_iff.mp (g.mk_lift t r)
  filter_upwards [hC,hD,hS,hR,hL] with i hi hj hk hl hr
  exact ⟨(g.specialize i).initial_ne_zero hi hj hk,hl,fun t => funext (hr t)⟩

variable [∀ i, NumberField (F i)]

theorem rawGrid_of_ultra {p : Rates} {m : ℕ} {ε : ℚ} {H : ι → ℝ} {E : ℝ}
    (ha : 0 < g.a) (hL : 2 * (g.a : ℝ) ≤ p.L) (he : g.error ≤ E)
    (hc : g.C.det ≠ 0) (hd : ∀ s, g.denominator s ≠ 0) (hw : ∀ t, g.scale t ≠ 0)
    (h : ∀ t : Fin n → Fin g.b, ∀ᶠ i in u, SectionBound p n m ε (H i) E
      (fun r => Ultrafield.rep (g.lift t r) i)) :
    ∀ᶠ i in u, RawGrid p m ε (H i) E
      (fun s => ![Ultrafield.rep (g.numerator s / g.denominator s) i, 1]) := by
  filter_upwards [g.specialize_eventually hc hd hw, eventually_all.mpr h] with i hi hs
  obtain ⟨hnz,hr,ht⟩ := hi
  refine ⟨g.specialize i,ha,hL,he,hnz,?_,?_⟩
  · intro y
    have h₁ := hs (gridLabel g.labels y)
    rw [← ht (gridLabel g.labels y)] at h₁
    exact h₁
  · intro s
    exact Or.inr (congrArg (fun x => ![x,1]) (hr s))

/-- Each selected tuple may have its own error threshold. Finiteness
permits a common threshold after fixing all the auxiliary choices. The
input ratios may use any representatives. -/
theorem upper_of_ultra {p : Rates} {m : ℕ} {ε : ℚ} {H : ι → ℝ}
    (ha : 0 < g.a) (hL : 2 * (g.a : ℝ) ≤ p.L)
    (hc : g.C.det ≠ 0) (hd : ∀ s, g.denominator s ≠ 0) (hw : ∀ t, g.scale t ≠ 0)
    (h : ∀ t : Fin n → Fin g.b, ∀ᶠ E : ℝ in atTop,
      ∀ᶠ i in u, SectionBound p n m ε (H i) E (fun r => Ultrafield.rep (g.lift t r) i))
    {v : ∀ i, Fin n → F i} (hv : ∀ s, Ultrafield.mk (fun i => v i s) =
      g.numerator s / g.denominator s) :
    ∀ᶠ E : ℝ in atTop, ∀ᶠ i in u, Upper p m ε (H i) E (fun s => ![v i s,1]) := by
  have hr : ∀ᶠ i in u, v i = fun s => Ultrafield.rep (g.numerator s / g.denominator s) i := by
    have he : ∀ᶠ i in u, ∀ s, v i s = Ultrafield.rep (g.numerator s / g.denominator s) i :=
      eventually_all.mpr fun s => Ultrafield.mk_eq_iff.mp (hv s)
    exact he.mono fun _ hi => funext hi
  filter_upwards [eventually_ge_atTop g.error, eventually_all.mpr h] with E hE he
  filter_upwards [hr, g.rawGrid_of_ultra ha hL hE hc hd hw he] with i hi hgrid
  rw [hi]
  exact Or.inl hgrid

/-- A uniform tuple height bound yields the explicit numerical grid input
on the original number fields, with the same determinant error. -/
theorem gridInput_of_ultra {L E : ℝ} {U : ι → ℝ}
    (ha : 0 < g.a) (hL : 2 * (g.a : ℝ) ≤ L) (he : g.error ≤ E)
    (hc : g.C.det ≠ 0) (hd : ∀ s, g.denominator s ≠ 0) (hw : ∀ t, g.scale t ≠ 0)
    (h : ∀ t : Fin n → Fin g.b, ∀ᶠ i in u,
      ht (fun r => Ultrafield.rep (g.lift t r) i) ≤ U i) :
    ∀ᶠ i in u, GridInput L (U i) E
      (fun s => ![Ultrafield.rep (g.numerator s / g.denominator s) i, 1]) := by
  filter_upwards [g.specialize_eventually hc hd hw, eventually_all.mpr h] with i hi hs
  obtain ⟨hnz,hr,ht⟩ := hi
  refine ⟨g.specialize i,ha,hL,he,hnz,?_,?_⟩
  · intro y
    have h₁ := hs (gridLabel g.labels y)
    rw [← ht (gridLabel g.labels y)] at h₁
    exact h₁
  · intro s
    exact Or.inr (congrArg (fun x => ![x,1]) (hr s))

end GridData
end
end MSPN

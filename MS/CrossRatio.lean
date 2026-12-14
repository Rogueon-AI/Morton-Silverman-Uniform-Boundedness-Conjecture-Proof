import MS.Basis
import MS.Anchors
import MS.Places

/-!
# Projective coordinates and the six collision costs

The homogeneous transformation is defined on every input. Only off the
anchors do we work with its affine value. All wedges below are evaluated
on the original representatives.
-/

namespace MortCross
open MortBasis MortAnchors Finset

variable {P K R ν : Type*} [Field K]
variable {T : Finset P} {X : P → K × K} {x y z p q : P}

/-- Homogeneous coordinates sending the three anchors to 0, infinity and 1.
The order of the wedge factors matches the six costs in `MortAnchors.six`. -/
def coords (X : P → K × K) (x y z p : P) : K × K :=
  (wedge (X x) (X p) * wedge (X y) (X z),
   wedge (X y) (X p) * wedge (X x) (X z))

/-- The affine cross-ratio, used only when the denominator is nonzero. -/
def ratio (X : P → K × K) (x y z p : P) : K :=
  (coords X x y z p).1 / (coords X x y z p).2

lemma plucker (A B C D : K × K) :
    wedge B D * wedge A C - wedge A D * wedge B C = wedge A B * wedge C D := by
  unfold wedge
  ring

lemma coords_wedge (X : P → K × K) (x y z p q : P) :
    wedge (coords X x y z p) (coords X x y z q) =
      wedge (X x) (X y) * wedge (X p) (X q) * wedge (X y) (X z) * wedge (X x) (X z) := by
  rw [← plucker]
  change (wedge (X x) (X p) * wedge (X y) (X z)) *
    (wedge (X y) (X q) * wedge (X x) (X z)) -
    (wedge (X y) (X p) * wedge (X x) (X z)) *
    (wedge (X x) (X q) * wedge (X y) (X z)) = _
  ring

/-- Projective distinctness is preserved, including the pole. -/
theorem coords_distinct (hd : Distinct T X) (hv : Valid T x y z) :
    Distinct T (coords X x y z) := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := hv
  have hxz' := hd.2 x hx z hz hxz
  have hyz' := hd.2 y hy z hz hyz
  constructor
  · intro p hp h
    by_cases hxp : x = p
    · subst p
      exact mul_ne_zero (hd.2 y hy x hx hxy.symm) hxz' (congrArg Prod.snd h)
    · exact mul_ne_zero (hd.2 x hx p hp hxp) hyz' (congrArg Prod.fst h)
  · intro p hp q hq hpq
    rw [coords_wedge]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hd.2 x hx y hy hxy)
      (hd.2 p hp q hq hpq)) hyz') hxz'

lemma denom_ne (hd : Distinct T X) (hv : Valid T x y z) (hp : p ∈ T)
    (hpy : p ≠ y) : (coords X x y z p).2 ≠ 0 := by
  obtain ⟨hx, hy, hz, _, hxz, _⟩ := hv
  exact mul_ne_zero (hd.2 y hy p hp hpy.symm) (hd.2 x hx z hz hxz)

lemma ratio_zero (X : P → K × K) (x y z : P) : ratio X x y z x = 0 := by
  simp [ratio, coords]

lemma pole (X : P → K × K) (x y z : P) : (coords X x y z y).2 = 0 := by
  simp [coords]

lemma ratio_one (hd : Distinct T X) (hv : Valid T x y z) : ratio X x y z z = 1 := by
  obtain ⟨hx, hy, hz, _, hxz, hyz⟩ := hv
  unfold ratio coords
  exact (div_eq_iff (mul_ne_zero (hd.2 y hy z hz hyz) (hd.2 x hx z hz hxz))).mpr
    (by rw [one_mul, mul_comm])

/-- The affine formula is totalized in Lean. At the pole it evaluates
to zero, hence the pole is excluded by regularity too. -/
lemma off_of_regular (hd : Distinct T X) (hv : Valid T x y z)
    (hr : ratio X x y z p ≠ 0 ∧ ratio X x y z p ≠ 1) : Off x y z p := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact hr.1 (ratio_zero _ _ _ _)
  · rintro rfl
    exact hr.1 (by rw [ratio, pole, div_zero])
  · rintro rfl
    exact hr.2 (ratio_one hd hv)

lemma one_sub_ratio (hd : Distinct T X) (hv : Valid T x y z) (hp : p ∈ T)
    (hpy : p ≠ y) :
    1 - ratio X x y z p = wedge (X x) (X y) * wedge (X z) (X p) /
      (wedge (X y) (X p) * wedge (X x) (X z)) := by
  rw [ratio, one_sub_div (denom_ne hd hv hp hpy)]
  exact congrArg (fun u => u / (coords X x y z p).2) (plucker (X x) (X y) (X z) (X p))

theorem regular (hd : Distinct T X) (hv : Valid T x y z) (hp : p ∈ T)
    (ho : Off x y z p) : ratio X x y z p ≠ 0 ∧ ratio X x y z p ≠ 1 := by
  obtain ⟨hpx, hpy, hpz⟩ := ho
  have hden := denom_ne hd hv hp hpy
  have hdif := one_sub_ratio hd hv hp hpy
  obtain ⟨hx, hy, hz, hxy, _, hyz⟩ := hv
  constructor
  · exact div_ne_zero (mul_ne_zero (hd.2 x hx p hp hpx.symm) (hd.2 y hy z hz hyz)) hden
  · apply Ne.symm
    apply sub_ne_zero.mp
    rw [hdif]
    exact div_ne_zero (mul_ne_zero (hd.2 x hx y hy hxy) (hd.2 z hz p hp hpz.symm)) hden

theorem injective (hd : Distinct T X) (hv : Valid T x y z) (hp : p ∈ T) (hq : q ∈ T)
    (hpy : p ≠ y) (hqy : q ≠ y) (he : ratio X x y z p = ratio X x y z q) : p = q := by
  by_contra hne
  apply (coords_distinct hd hv).2 p hp q hq hne
  unfold wedge
  apply sub_eq_zero.mpr
  rw [mul_comm (coords X x y z p).2]
  exact (div_eq_div_iff (denom_ne hd hv hp hpy) (denom_ne hd hv hq hqy)).mp he

theorem injOn [DecidableEq P] (hd : Distinct T X) (hv : Valid T x y z) :
    Set.InjOn (ratio X x y z) ↑(rest T x y z) := by
  intro p hp q hq
  obtain ⟨hpT, _, hpy, _⟩ := mem_rest.mp hp
  obtain ⟨hqT, _, hqy, _⟩ := mem_rest.mp hq
  exact injective hd hv hpT hqT hpy hqy

lemma ratio_card [DecidableEq K] (hd : Distinct T X) (hv : Valid T x y z)
    {U : Finset P} (hu : U ⊆ T) (ho : ∀ p ∈ U, Off x y z p) :
    (U.image (ratio X x y z)).card = U.card := by
  apply card_image_of_injOn
  intro p hp q hq
  exact injective hd hv (hu hp) (hu hq) (ho p hp).2.1 (ho q hq).2.1

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable (M : Morton.Places K R ν)

/-- At a good place with nonzero radical weight, a pair of distinct
reductions has unit primitive wedge. `N v p` is the log norm of the original
lift at `v`. No choice of normalized anchor coordinates is involved. -/
def Primitive (T : Finset P) (X : P → K × K) (ord : ν → P → P → ℕ)
    (N : ν → P → R) : Prop :=
  ∀ v ∈ M.V, M.bad v = false → M.mass v ≠ 0 →
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ord v i j = 0 →
      M.log v (wedge (X i) (X j)) = N v i + N v j

private lemma unit_quotient (v : ν) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : M.log v a = M.log v b) : M.log v (a / b) = 0 := by
  rw [div_eq_mul_inv, M.mul v _ _ ha (inv_ne_zero hb), M.inv v b hb, he, add_neg_cancel]

/-- All four scaling terms occur exactly once in each product. Thus
the two affine quantities are units whenever all six orders vanish. -/
theorem unit_of_clear (ord : ν → P → P → ℕ) (N : ν → P → R)
    (hd : Distinct T X) (prim : Primitive M T X ord N) (hv : Valid T x y z)
    (hp : p ∈ T) (ho : Off x y z p) (v : ν) (hV : v ∈ M.V)
    (hb : M.bad v = false) (hm : M.mass v ≠ 0)
    (oxy : ord v x y = 0) (oxz : ord v x z = 0) (oyz : ord v y z = 0)
    (oxp : ord v x p = 0) (oyp : ord v y p = 0) (ozp : ord v z p = 0) :
    M.unitAt v (ratio X x y z p) := by
  obtain ⟨hpx, hpy, hpz⟩ := ho
  have hdif := one_sub_ratio hd hv hp hpy
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := hv
  have hxy' := hd.2 x hx y hy hxy
  have hxz' := hd.2 x hx z hz hxz
  have hyz' := hd.2 y hy z hz hyz
  have hxp' := hd.2 x hx p hp hpx.symm
  have hyp' := hd.2 y hy p hp hpy.symm
  have hzp' := hd.2 z hz p hp hpz.symm
  have hw := prim v hV hb hm
  constructor
  · apply unit_quotient M v (mul_ne_zero hxp' hyz') (mul_ne_zero hyp' hxz')
    rw [M.mul v _ _ hxp' hyz', M.mul v _ _ hyp' hxz',
      hw x hx p hp hpx.symm oxp, hw y hy z hz hyz oyz,
      hw y hy p hp hpy.symm oyp, hw x hx z hz hxz oxz]
    ring
  · rw [hdif]
    apply unit_quotient M v (mul_ne_zero hxy' hzp') (mul_ne_zero hyp' hxz')
    rw [M.mul v _ _ hxy' hzp', M.mul v _ _ hyp' hxz',
      hw x hx y hy hxy oxy, hw z hz p hp hpz.symm ozp,
      hw y hy p hp hpy.symm oyp, hw x hx z hz hxz oxz]
    ring

private def Covers (m a : R) (clear : Prop) : Prop :=
  0 ≤ a ∧ (clear ∨ m ≤ a)

private lemma Covers.add {m a b : R} {s t : Prop} (ha : Covers m a s)
    (hb : Covers m b t) : Covers m (a + b) (s ∧ t) := by
  refine ⟨add_nonneg ha.1 hb.1, ?_⟩
  rcases ha.2 with hs|hm
  · rcases hb.2 with ht|hm
    · exact Or.inl ⟨hs, ht⟩
    · exact Or.inr (le_add_of_nonneg_of_le ha.1 hm)
  · exact Or.inr (le_add_of_le_of_nonneg hm hb.1)

omit [IsStrictOrderedRing R] in
private lemma covers_charge (m : R) (hm : 0 ≤ m) (n : ℕ) :
    Covers m (if n = 0 then 0 else m) (n = 0) := by
  by_cases h : n = 0
  · exact ⟨by rw [ite_eq_left h], Or.inl h⟩
  · rw [ite_eq_right h]
    exact ⟨hm, Or.inr le_rfl⟩

theorem localContact_le (ord : ν → P → P → ℕ) (N : ν → P → R)
    (hd : Distinct T X) (prim : Primitive M T X ord N) (hv : Valid T x y z)
    (hp : p ∈ T) (ho : Off x y z p) (v : ν) (hV : v ∈ M.V) :
    M.localContact v (ratio X x y z p) ≤
      six (fun i j => if ord v i j = 0 then 0 else M.mass v) x y z p := by
  have charge := covers_charge (M.mass v) (M.mass_nn v)
  have h := (((((charge (ord v x y)).add (charge (ord v x z))).add
    (charge (ord v y z))).add (charge (ord v x p))).add
    (charge (ord v y p))).add (charge (ord v z p))
  unfold Morton.Places.localContact
  split
  · exact h.1
  · rename_i hgood
    split
    · exact h.1
    · rename_i hnot
      by_cases hm : M.mass v = 0
      · exact hm.le.trans h.1
      rcases h.2 with ⟨⟨⟨⟨⟨oxy, oxz⟩, oyz⟩, oxp⟩, oyp⟩, ozp⟩ | hpaid
      · exact (hnot (unit_of_clear M ord N hd prim hv hp ho v hV
          (Bool.eq_false_iff.mpr hgood) hm oxy oxz oyz oxp oyp ozp)).elim
      · exact hpaid

/-- The radical at good places is bounded by the six ordered pair costs.
The pair cost here is definitionally the one in `MortCollision.Data.cost`
when the place support, masses and orders agree. -/
theorem contact_le (ord : ν → P → P → ℕ) (N : ν → P → R)
    (hd : Distinct T X) (prim : Primitive M T X ord N) (hv : Valid T x y z)
    (hp : p ∈ T) (ho : Off x y z p) :
    M.contact (ratio X x y z p) ≤
      six (fun i j => ∑ v ∈ M.V, if ord v i j = 0 then 0 else M.mass v) x y z p := by
  have h := sum_le_sum (s := M.V) (localContact_le M ord N hd prim hv hp ho)
  simpa only [Morton.Places.contact, six, sum_add_distrib] using h

end MortCross

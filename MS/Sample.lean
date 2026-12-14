import MS.CrossRatio
import MS.Height
import MS.Collision
import MS.Parameters

/-!
A finite sample in a minimizing frame. All arithmetic hypotheses for a sample are
listed in Sample below. The finite subset of places may be enlarged depending on S.
-/
namespace Morton
open Finset MortAnchors MortCross MortBasis
noncomputable section
open scoped Classical

variable {K R ν α : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [DecidableEq α]

structure Presentation (K : Type*) [Field K] (d : ℕ) where
  F : K × K → K × K
  fst : Form d (fun v => (F v).1)
  snd : Form d (fun v => (F v).2)
  sylvester : Sylvester (d-1) F
  nonconstant : ∀ w : K × K, w ≠ (0,0) → ∃ v, wedge w (F v) ≠ 0

variable {d t m e : ℕ} {B A H η logM C J : R} {S T : Finset α} {f : α → α}

theorem fiber_bound (F : Presentation K d) (X : α → K × K) (hd : Distinct T X)
    (hs : S ⊆ T) (f : α → α) (hf : ∀ p ∈ S, wedge (X (f p)) (F.F (X p)) = 0)
    (y : α) (hy : y ∈ T) : (S.filter fun p => f p = y).card ≤ d := by
  by_contra h
  have hform : Form d (fun v => wedge (X y) (F.F v)) :=
    (F.snd.scale (X y).1).sub (F.fst.scale (X y).2)
  obtain ⟨v,hv⟩ := F.nonconstant (X y) (hd.1 y hy)
  have hz := roots (hd.mono ((filter_subset _ S).trans hs)) hform (lt_of_not_ge h) (by
    intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    exact he ▸ hf i hm)
  exact hv (hz v)

/-- Finite-height realization for the input to higher abc. The affine
formula at the pole gives zero, correctly giving height zero there. -/
def frameHeight (P : Places K R ν) (X : α → K × K) (x y z p : α) :=
  P.h2 (ratio X x y z p) / 2

/-- Arithmetic interface. Every bound is stated for the fixed finite family of
inputs and the single set of places required in the weighted sums. -/
structure Sample (K ν : Type*) [Field K] (S T : Finset α) (f : α → α)
    (d t m e : ℕ) (B A H η logM C J : R) where
  P : Places K R ν
  X : α → K × K
  hT : T = S ∪ S.image f
  distinct : Distinct T X
  map : Presentation K d
  agrees : ∀ p ∈ S, wedge (X (f p)) (map.F (X p)) = 0
  coll : MortCollision.Data T P.V d t B H η logM
  sameMass : coll.mass = P.mass
  norms : ν → α → R
  primitive : Primitive P T X coll.ord norms
  zero : ∀ v, P.log v 0 = 0
  balance : ∀ x y z, Valid T x y z → ∀ p ∈ T, Off x y z p →
    ∑ v ∈ P.V, P.log v (ratio X x y z p) = 0
  interpolationHeight : ∀ x y z, Valid T x y z → ∀ I : Finset α, I ⊆ S → I.card = 2*d+1 →
    H - 1 ≤ J + ∑ p ∈ I, ((d : R) * frameHeight P X x y z p + frameHeight P X x y z (f p))
  charge : R
  ramification : charge ≤ A * H
  resultant : P.badCost ≤ B * H
  Q : Equation K m e
  covered : List K → Prop
  supports : ∀ x y z, Valid T x y z → ∀ zs : List K, zs.length = m →
    (∀ u ∈ zs, ∃ p ∈ T, Off x y z p ∧ ratio X x y z p = u) →
    ∀ b : List Bool, b.length = m → covered (relation (oriented b zs))
  abc : P.Sharp Q covered charge C

namespace Sample

variable (W : Sample K ν S T f d t m e B A H η logM C J)
include W

theorem high_off {x y z p : α} (hv : Valid T x y z) {a : R}
    (ha : 0 ≤ a) (hh : a < frameHeight W.P W.X x y z p) : Off x y z p := by
  apply off_of_regular W.distinct hv
  have aux : ∀ u, (∀ v, W.P.log v u = 0) → ¬ a < W.P.h2 u / 2 := by
    intro u h
    simpa [Places.h2, h] using (not_lt_of_ge ha)
  unfold frameHeight at hh
  constructor
  · intro he
    rw [he] at hh
    exact aux 0 W.zero hh
  · intro he
    rw [he] at hh
    exact aux 1 W.P.one hh

theorem grid_of_anchors {x y z : α} (hv : Valid T x y z)
    (root : ∀ r : R, 0 ≤ r → ∃ s : R, 0 ≤ s ∧ s^2 = r)
    {a c ρ : R} (hm : 1 ≤ m) (hc : 0 < c) (hc2 : c^2 = 3*m)
    (gap : c * (2 * (W.P.badCost + m * ρ + W.charge) + C) ≤ (m:R) * a)
    (U : Finset α) (hU : U ⊆ T)
    (hgood : ∀ p ∈ U, Off x y z p ∧ a < frameHeight W.P W.X x y z p ∧
      W.P.contact (ratio W.X x y z p) ≤ ρ) :
    U.card ≤ max (e+1) (2^m*e) := by
  let L := U.image (ratio W.X x y z)
  have hw (u : K) (hu : u ∈ L) : ∃ p ∈ U, ratio W.X x y z p = u := mem_image.mp hu
  rw [← ratio_card W.distinct hv hU (fun p hp => (hgood p hp).1)]
  apply W.P.grid_bound W.abc root hm hc hc2 gap
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := hw u hu
    exact MortCross.regular W.distinct hv (hU hp) (hgood p hp).1
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := hw u hu
    exact W.balance x y z hv p (hU hp) (hgood p hp).1
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := hw u hu
    have hi := (hgood p hp).2.1
    unfold frameHeight at hi
    rw [mul_comm]
    exact (lt_div_iff₀ two_pos).mp hi
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := hw u hu
    exact (hgood p hp).2.2
  · intro zs hl hu b hb
    refine W.supports x y z hv zs hl ?_ b hb
    intro u h
    obtain ⟨p,hp,he⟩ := hw u (hu u h)
    exact ⟨p,hU hp,(hgood p hp).1,he⟩

/-- Cardinality bound from the finite-place data, including all anchor choices
and the log-height contradiction. No hypothesis about a good tuple is needed. -/
theorem bound (root : ∀ r : R, 0 ≤ r → ∃ s : R, 0 ≤ s ∧ s^2 = r)
    {a b ρ c : R} (hd : 2 ≤ d) (ht : 1 ≤ t) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hlog : 0 ≤ logM) (hj : 4 * (1+J) ≤ H) (hC : C ≤ H)
    (ha : 0 < a) (ha' : 4 * ((2 * d + 1 : ℕ) : R) * ((d : R) + 1) * a ≤ 1)
    (hb : 0 ≤ b) (hr : 0 < ρ) (hc : 0 < c) (hc2 : c^2 = 3*m)
    (budget : 64 * ((d:R)+1) * b ≤ ρ)
    (err : 2 * (logM + ((d:R)-1)*t*B) + 2 * ((↑(d^t):R)-1)*d*η ≤ ((↑(d^t):R)-1)*b)
    (gap : c * (2 * (A+B+m*ρ)+1) ≤ m*a) :
    S.card ≤ max (max (4*d) (d^t)) (8*(d+1)*max (e+1) (2^m*e)) := by
  have h0 := zero_lt_one.trans_le hH
  have hs : S ⊆ T := by rw [W.hT]; exact subset_union_left
  have hn := card_le_card hs
  by_cases small : S.card ≤ max (4*d) (d^t)
  · exact small.trans (le_max_left _ _)
  have hq : 4*d ≤ S.card := by omega
  have hN : 8 ≤ T.card := by omega
  have hmT : d^t ≤ T.card := by omega
  have avg := MortCollision.collision_bound W.coll hd ht hmT hH hlog err
  have hpr : 64 * ((d:R)+1) * (b*H) ≤ ρ*H := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right budget h0.le
  have haH : 4 * ((2*d+1 : ℕ) : R) * ((d:R)+1) * (a*H) ≤ H := by
    rw [← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha' h0.le
  have hct : ∀ x y z, Valid T x y z → ∀ p ∈ T, Off x y z p →
      W.P.contact (ratio W.X x y z p) ≤ six W.coll.cost x y z p := by
    intro x y z hv p hp ho
    unfold MortCollision.Data.cost
    rw [W.sameMass]
    exact contact_le W.P W.coll.ord W.norms W.distinct W.primitive hv hp ho
  obtain ⟨x,y,z,hv,U,hu,hmany,hgood⟩ := MortAnchors.select S T f d W.coll.cost
    (fun x y z p => a*H < frameHeight W.P W.X x y z p)
    (fun x y z p => W.P.contact (ratio W.X x y z p)) (b*H) (ρ*H)
    W.hT hq hN (mul_nonneg hb h0.le) (mul_pos hr h0) hpr
    (fun p _ q _ _ => W.coll.cost_nonneg p q) avg
    (fiber_bound W.map W.X W.distinct hs f W.agrees)
    (fun x y z hv => low_count S f d (frameHeight W.P W.X x y z) H (a*H) J
      h0 hj haH (W.interpolationHeight x y z hv))
    (fun _ _ _ hv _ _ h => W.high_off hv (mul_pos ha h0).le h) hct
  have hg : c * (2*(W.P.badCost + m*(ρ*H) + W.charge)+C) ≤ (m:R)*(a*H) := by
    calc
      _ ≤ c * (2*(B*H + m*(ρ*H) + A*H)+H) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add W.resultant le_rfl) W.ramification) two_pos.le) hC) hc.le
      _ = (c * (2*(A+B+m*ρ)+1))*H := by ring
      _ ≤ ((m:R)*a)*H := mul_le_mul_of_nonneg_right gap h0.le
      _ = _ := mul_assoc _ _ _
  have hl := W.grid_of_anchors hv root hm hc hc2 hg U hu hgood
  exact (hn.trans (hmany.trans (Nat.mul_le_mul_left _ hl))).trans (le_max_right _ _)

end Sample
end
end Morton

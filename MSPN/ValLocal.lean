import MSPN.ValRing
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-! # Comparing a family of functions to a volume form in every valuation ring -/
namespace MSPN.Valuative
open Filter Function Module OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith ArithmeticJacobian
open scoped Classical
noncomputable section

variable {W U T K : Type} [Field K] {Q : ℕ}

theorem place_calc [NumberField K] [Finite W] [Finite U]
    (w : W → K) (a : U → K) (f : T → K) (J : K) (v : Place K)
    (hw : w ≠ 0) (hj : J ≠ 0) (i : U) (ha : a i ≠ 0)
    (A B : ℝ) (h : ∀ j, v.abv (w j ^ Q / (J ^ Q * a i)) ≤ Real.exp A)
    (hp : penalty v f ≤ B) :
    (Q : ℝ) * Real.log (v.abvMax w) ≤ Real.log (v.abvMax a) +
      Q * (Real.log (v.abv J) - penalty v f) + (A + Q * B) := by
  have : Nonempty W := ⟨(Function.ne_iff.mp hw).choose⟩
  obtain ⟨j,hj'⟩ := v.exists_eq_abvMax (Set.finite_range w)
  have h' := h j
  have hJ := v.abv.pos hj
  have ha' := v.abv.pos ha
  have hw' := v.abvMax_pos (Set.finite_range w) hw
  rw [map_div₀,map_mul,map_pow,map_pow,hj'] at h'
  have l := Real.log_le_log (by positivity) h'
  rw [Real.log_exp,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at l
  have ll := Real.log_le_log ha' (v.le_abvMax (Set.finite_range a) i)
  linarith only [ll,l,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) Q)]

variable [CharZero K] [Fintype T] [DecidableEq T] (b : Basis T K Ω[K⁄ℚ])

structure Frame where
  f : T → K
  nz : ∀ j, f j ≠ 0
  jac : b.det (fun j => dlog ℚ (f j)) ≠ 0

def Frame.J (r : Frame b) := b.det (fun j => dlog ℚ (r.f j))

def Covers (w : W → K) (a : U → K) (Q : ℕ) : Prop :=
  ∀ R : ValuationSubring K, (∀ q : ℚ, algebraMap ℚ K q ∈ R) →
    ∃ (r : Frame b) (i : U), a i ≠ 0 ∧ (∀ j, r.f j ∈ R ∧ (r.f j)⁻¹ ∈ R) ∧
      ∀ j, w j ^ Q / (r.J b ^ Q * a i) ∈ R

variable {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter I} {e : K → ∀ i, F i}

def AtPlace (w : W → K) (a : U → K) (Q : ℕ) (e : K → ∀ i, F i)
    (r : Frame b) (P : PlaceBound) (i : I) (v : Place (F i)) : Prop :=
  (Q : ℝ) * Real.log (v.abvMax (fun j => e (w j) i)) ≤
    Real.log (v.abvMax (fun j => e (a j) i)) +
      Q * (Real.log (v.abv (e (r.J b) i)) - penalty v (fun j => e (r.f j) i)) + P v.base

theorem local_chart [Finite W] [Finite U] {w : W → K} {a : U → K} (hw : w ≠ 0)
    (h : Covers b w a Q) (he : IsEval u e) (v : ∀ i, Place (F i)) :
    ∃ r P, ∀ᶠ i in u, AtPlace b w a Q e r P i (v i) := by
  obtain ⟨r,k,hk,hf,hr⟩ := h _ (rat v he)
  obtain ⟨B,hB⟩ := unit_penalty v he r.nz hf
  have hj : r.J b ≠ 0 := r.jac
  have hC (j : W) :
      ∃ C : PlaceBound, ∀ᶠ i in u,
        (v i).abv (e (w j) i ^ Q / (e (r.J b) i ^ Q * e (a k) i)) ≤ Real.exp (C (v i).base) := by
    apply (mk_mem_centerRing u v _).mp
    have hh : evalHom he (w j ^ Q / (r.J b ^ Q * a k)) ∈ centerRing u v := hr j
    rw [map_div₀,map_mul,map_pow,map_pow] at hh
    change Ultrafield.mk (u := u) (e (w j) ^ Q / (e (r.J b) ^ Q * e (a k))) ∈ _
    rw [div_eq_mul_inv,map_mul,Ultrafield.mk_inv,map_mul,map_pow,map_pow,← div_eq_mul_inv]
    exact hh
  choose C hc using hC
  obtain ⟨A,hA⟩ := (Set.finite_range C).bddAbove
  obtain ⟨j,hj'⟩ := Function.ne_iff.mp hw
  refine ⟨r,A + (Q:ℝ) • B,?_⟩
  filter_upwards [eventually_all.mpr hc,hB,eventual_ne he hj,
    eventual_ne he hk,eventual_ne he (show w j ≠ 0 from hj')] with i ha hb h1 h2 h3
  have hn : (fun j => e (w j) i) ≠ 0 := Function.ne_iff.mpr ⟨j,h3⟩
  exact place_calc _ (fun j => e (a j) i) _ _ (v i) hn h1 k h2 (A (v i).base) _
    (fun j => (ha j).trans (Real.exp_le_exp.mpr (hA (Set.mem_range_self j) _))) hb

theorem finite_charts [Finite W] [Finite U] {w : W → K} {a : U → K} (hw : w ≠ 0)
    (h : Covers b w a Q) (he : IsEval u e) :
    ∃ (S : Finset (Frame b)) (P : PlaceBound),
      ∀ᶠ i in u, ∀ v, ∃ r ∈ S, AtPlace b w a Q e r P i v := by
  apply uniformize u
  · intro r A B hAB i v h
    exact le_trans h (add_le_add le_rfl (hAB v.base))
  intro Z l g hg v
  have he' : IsEval l (fun x z => e x (g z)) :=
    ⟨hg.eventually he.zero,hg.eventually he.one,fun x y => hg.eventually (he.add x y),
      fun x y => hg.eventually (he.mul x y)⟩
  exact local_chart b hw h he' v

end
end MSPN.Valuative

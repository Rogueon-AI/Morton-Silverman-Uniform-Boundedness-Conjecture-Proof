import MSPN.MarkedRecovery
import MSPN.CoordinatePool

/-! # Tensor coordinates on the marked chart after graph minimization -/
namespace MSPN
open MvPolynomial Projectivization Module Filter
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski

namespace LinearSystem
variable {X K : Type} [Field K] {d n : ℕ}

private theorem change_two {a b : ℕ} {U V : Submodule K (X → K)}
    (u : Basis (Fin a) K U) (v : Basis (Fin b) K V)
    (h : a = b) (hV : U = V)
    (T : (Fin b → K) ≃ₗ[K] (Fin b → K)) :
    ∃ (e : Fin a ≃ Fin b) (F : (Fin a → K) ≃ₗ[K] (Fin a → K)),
      ∀ x : X, ∀ i, F (fun j => (u j).val x) i =
        T (fun j => (v j).val x) (e i) := by
  subst b V
  obtain ⟨R,hR⟩ := basis_evaluation_change_general u v
  exact ⟨Equiv.refl _,R.trans T,fun x i => by rw [hR]; rfl⟩

variable (F : (Fin d → K) ≃ₗ[K] (Fin d → K))

/-- The tensor power of one coordinate change, in the product bases. -/
def tensorMatrix (n : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) K :=
  Matrix.of fun i j => ∏ k, F (Pi.single (j k) 1) (i k)

theorem tensorMatrix_apply (v : Fin n → Fin d → K) (i : Fin n → Fin d) :
    (∑ j, tensorMatrix F n i j * ∏ k, v k (j k)) = ∏ k, F (v k) (i k) := by
  have h (k : Fin n) : F (v k) (i k) =
      ∑ j, F (Pi.single j 1) (i k) * v k j := by
    have he : eval₂ (RingHom.id K) (v k) (linearForms F.toLinearMap (i k)) =
        F (v k) (i k) := eval_linearForms _ _ _
    rwa [eval₂_linearForms,eq_comm] at he
  simp_rw [h]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

theorem tensorMatrix_inv (n : ℕ) :
    tensorMatrix F.symm n * tensorMatrix F n = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  let y := fun k => F (Pi.single (j k) 1)
  refine (tensorMatrix_apply F.symm y i).trans ?_
  dsimp only [y]
  simp_rw [F.symm_apply_apply]
  by_cases h : i = j
  · subst i
    simp
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem tensorMatrix_det (n : ℕ) : (tensorMatrix F n).det ≠ 0 := by
  have he := congrArg Matrix.det (tensorMatrix_inv F n)
  rw [Matrix.det_mul,Matrix.det_one] at he
  exact right_ne_zero_of_mul (he.symm ▸ one_ne_zero)

end LinearSystem

namespace PairLift.Marked
open OAI.NumberTheory.Vojta.Geometry Valuative
variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s} {E : PairLift C}
  (h : E.Marked) (hb : E.b = E.q+1) (hW : E.P.W = E.P.V)
  {c : Fin k → LimitField s} {L : Normalized C c} (hc : E.Changed c L)
include h hb hW hc

theorem tensor (n : ℕ) :
    let S := E.P.systems true
    ∃ (B : Matrix (S.Axis n) (S.Axis n) (LimitField s))
      (p : E.P.X → L.T) (e : Fin S.dim ≃ Fin (L.q+1)), B.det ≠ 0 ∧
      (∀ x, L.ν (p x).val = E.L.ν (E.P.project x)) ∧
      ∀ z : Fin n → E.P.X, ∃ a : LimitField s, a ≠ 0 ∧
        ∀ j : S.Axis n, S.tensor B z j = a * ∏ i, (p (z i)).val.rep (e (j i)) := by
  obtain ⟨T,H,A,rfl⟩ := hc
  let L := (E.L.change T H).withField c A
  let S := E.P.systems true
  let P := projectivity T
  have hm (x : E.P.X) : P (E.P.project x) ∈ L.T := by
    refine ⟨Set.mem_image_of_mem P (h.on_lift x),?_⟩
    change E.L.ν (P.symm (P _)) ∈ marksOf s
    rw [P.symm_apply_apply]
    exact h.marked x
  let p : E.P.X → L.T := fun x => ⟨_,hm x⟩
  obtain ⟨e,F,hF⟩ := LinearSystem.change_two E.P.w E.P.v hb hW T
  refine ⟨LinearSystem.tensorMatrix F n,p,e,LinearSystem.tensorMatrix_det F n,?_,?_⟩
  · intro x
    change E.L.ν (P.symm (P _)) = _
    rw [P.symm_apply_apply]
  have he (x : E.P.X) : ∃ a : LimitField s, a ≠ 0 ∧
      ∀ j : Fin E.b, F (S.v x) j = a * (p x).val.rep (e j) := by
    let v := fun i => (E.P.v i).val x
    have hv : v ≠ 0 := Function.ne_iff.mpr (exists_eval_ne_zero E.P.v E.P.hV x)
    have ht := (map_ne_zero_iff _ T.injective).mpr hv
    have eq : Projectivization.mk _ _ ht = (p x).val := (projectivity_mk T v hv).symm
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' _ _ _ ht (p x).val.rep_nonzero).mp
      (eq.trans (p x).val.mk_rep.symm)
    refine ⟨a,?_,fun j => (hF x j).trans (congrFun ha.symm (e j))⟩
    intro hz
    rw [hz] at ha
    exact ht (ha.symm.trans (zero_smul (LimitField s) (p x).val.rep))
  intro z
  choose a ha heq using fun i => he (z i)
  refine ⟨∏ i, a i,Finset.prod_ne_zero_iff.mpr (fun i _ => ha i),?_⟩
  intro j
  refine (LinearSystem.tensorMatrix_apply F (fun i => S.v (z i)) j).trans ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => heq i (j i)

theorem tensor_face (n : ℕ) :
    let S := E.P.systems true
    ∃ (B : Matrix (S.Axis n) (S.Axis n) (LimitField s))
      (p : E.P.X → L.T) (e : Fin S.dim ≃ Fin (L.q+1)), B.det ≠ 0 ∧
      ∀ l : Ultrafilter (Fin n → E.P.X), ∃ t : Fin n → Fin (L.q+1),
        ∃ a : (Fin n → E.P.X) → LimitField s,
        ∀ᶠ z in l, (∀ i, (p (z i)).val.rep (t i) ≠ 0) ∧ a z ≠ 0 ∧
          ∀ j : S.Axis n, a z * S.tensor B z j =
            ∏ i, ((p (z i)).val.rep (e (j i)) / (p (z i)).val.rep (t i)) := by
  obtain ⟨B,p,e,det,_,he⟩ := h.tensor hb hW hc n
  refine ⟨B,p,e,det,?_⟩
  intro l
  have hcoord : ∃ t : Fin n → Fin (L.q+1),
      ∀ᶠ (z : Fin n → E.P.X) in l, ∀ i, (p (z i)).val.rep (t i) ≠ 0 := by
    apply Ultrafilter.eventually_exists_iff.mp
    apply Eventually.of_forall
    intro z
    exact Classical.axiomOfChoice fun i => Function.ne_iff.mp (p (z i)).val.rep_nonzero
  obtain ⟨t,ht⟩ := hcoord
  choose b hb' heq using he
  let d := fun z : Fin n → E.P.X => ∏ i, (p (z i)).val.rep (t i)
  refine ⟨t,fun z => (b z * d z)⁻¹,?_⟩
  filter_upwards [ht] with z hz
  have hd : d z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hz i)
  refine ⟨hz,inv_ne_zero (mul_ne_zero (hb' z) hd),?_⟩
  intro j
  rw [heq,Finset.prod_div_distrib]
  change (b z * d z)⁻¹ * (b z * _) = _ / d z
  rw [mul_inv_rev,← mul_assoc,mul_assoc _ (b z)⁻¹,inv_mul_cancel₀ (hb' z),mul_one,
    div_eq_mul_inv,mul_comm]

end PairLift.Marked

namespace Valuative
open OAI.NumberTheory.Vojta.Geometry
variable {N d D : ℕ} {s : ∀ i, Large N d D i} {Z : Type} (l : Ultrafilter Z)

/-- Multiplication and finite products commute with choosing
representatives in the inner ultraproduct. -/
def liftAlong (s : ∀ i, Large N d D i) (l : Ultrafilter Z) :
    (Z → LimitField s) →* Ultrafield (along l limitFilter) (fun t : Z × ℕ => (s t.2).K) where
  toFun x := Ultrafield.mk (fun t => Ultrafield.rep (x t.1) t.2)
  map_one' := by
    rw [← map_one (Ultrafield.mk (u := along l limitFilter) (F := fun t : Z × ℕ => (s t.2).K))]
    apply Ultrafield.mk_eq_mk.mpr
    apply along_iff.mpr
    apply Eventually.of_forall
    intro z
    exact Ultrafield.mk_eq_mk.mp ((Ultrafield.mk_rep (1 : LimitField s)).trans
      (map_one (Ultrafield.mk (u := limitFilter) (F := fun i => (s i).K))).symm)
  map_mul' x y := by
    rw [← map_mul]
    apply Ultrafield.mk_eq_mk.mpr
    apply along_iff.mpr
    apply Eventually.of_forall
    intro z
    have he : Ultrafield.mk (u := limitFilter)
        (Ultrafield.rep (x z * y z)) = Ultrafield.mk (u := limitFilter)
        (Ultrafield.rep (x z) * Ultrafield.rep (y z)) := by
      rw [map_mul,Ultrafield.mk_rep,Ultrafield.mk_rep,Ultrafield.mk_rep]
    exact Ultrafield.mk_eq_mk.mp he

theorem liftAlong_eq {x y : Z → LimitField s} (h : ∀ᶠ z in l, x z = y z) :
    liftAlong s l x = liftAlong s l y := by
  apply Ultrafield.mk_eq_mk.mpr
  apply along_iff.mpr
  filter_upwards [h] with z hz
  exact Eventually.of_forall fun i => congrArg (fun v => Ultrafield.rep v i) hz

theorem liftAlong_ne {x : Z → LimitField s} (h : ∀ᶠ z in l, x z ≠ 0) :
    liftAlong s l x ≠ 0 := by
  apply Ultrafield.mk_ne_zero.mpr
  apply along_iff.mpr
  filter_upwards [h] with z hz
  have hn : Ultrafield.mk (u := limitFilter) (Ultrafield.rep (x z)) ≠ 0 := by
    rwa [Ultrafield.mk_rep]
  exact Ultrafield.mk_ne_zero.mp hn

end Valuative

namespace PairLift.Marked
open OAI.NumberTheory.Vojta.Geometry Valuative
variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s} {E : PairLift C}
  (h : E.Marked) (hb : E.b = E.q+1) (hW : E.P.W = E.P.V)
  {c : Fin k → LimitField s} {L : Normalized C c} (hc : E.Changed c L)
include h hb hW hc

/-- A single matrix works for every ultrafilter on the product of marks.
Each factor of the resulting coordinate box contains a unit coordinate
and consists entirely of the bounded generator pool. -/
theorem tensor_family (n : ℕ) :
    let S := E.P.systems true
    ∃ (B : Matrix (S.Axis n) (S.Axis n) (LimitField s))
      (e : Fin S.dim ≃ Fin (L.q+1)), B.det ≠ 0 ∧
      ∀ l : Ultrafilter (Fin n → E.P.X),
        ∃ (x : Fin n → Fin (L.q+1) → Ultrafield (along l limitFilter)
          (fun t : (Fin n → E.P.X) × ℕ => (s t.2).K))
          (a : Ultrafield (along l limitFilter)
          (fun t : (Fin n → E.P.X) × ℕ => (s t.2).K)), a ≠ 0 ∧
          (∀ i k, x i k ∈ L.pool l) ∧ (∀ i, ∃ k, x i k = 1) ∧
          ∀ j : S.Axis n, a * Ultrafield.mk (u := along l limitFilter)
            (F := fun t : (Fin n → E.P.X) × ℕ => (s t.2).K)
            (fun t => Ultrafield.rep (S.tensor B t.1 j) t.2) =
              ∏ i, x i (e (j i)) := by
  obtain ⟨B,p,e,det,he⟩ := h.tensor_face hb hW hc n
  refine ⟨B,e,det,?_⟩
  intro l
  obtain ⟨t,a,ha⟩ := he l
  let v := fun (i : Fin n) (k : Fin (L.q+1)) (z : Fin n → E.P.X) =>
    (p (z i)).val.rep k / (p (z i)).val.rep (t i)
  refine ⟨fun i k => liftAlong s l (v i k),liftAlong s l a,
    liftAlong_ne l (ha.mono fun _ hz => hz.2.1),?_,?_,?_⟩
  · exact fun i k => L.pool_point l (fun z => p (z i)) k (t i)
  · intro i
    refine ⟨t i,?_⟩
    rw [← map_one (liftAlong s l)]
    exact liftAlong_eq l (ha.mono fun z hz => div_self (hz.1 i))
  · intro j
    change liftAlong s l a * liftAlong s l (fun z => (E.P.systems true).tensor B z j) =
      ∏ i, liftAlong s l (v i (e (j i)))
    rw [← map_mul,← map_prod]
    apply liftAlong_eq
    filter_upwards [ha] with z hz
    rw [Finset.prod_apply]
    exact hz.2.2 j

end PairLift.Marked
end
end MSPN

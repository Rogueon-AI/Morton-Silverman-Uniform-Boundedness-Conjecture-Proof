import MSPN.AdjacentPlan

/-!
# Independence of the lifts chosen for a sample

Each input point may independently rescale the two systems. The wedge
rows receive nonzero factors. Every Cramer column then receives the
same determinant factor, so each graph row is only rescaled.
-/
namespace MSPN.AdjacentPlan
open Matrix Module
open scoped Classical
noncomputable section
variable {a b h R : ℕ} {D : AdjacentPlan a b h R}
  {K X : Type} [Field K] {U W V : Submodule K (X → K)}
  {u : Module.Basis (Fin a) K U} {w : Module.Basis (Fin b) K W}
  {G : Set (X × X)} {Y : Fin D.q → X} {T : Fin D.s → G}
  (g : D.Good u w Y T) (A B : Fin D.q → K) (C : Fin D.s → Bool → K)

include g in
theorem Good.scaled_pivots (hA : ∀ i, A i ≠ 0) (hB : ∀ i, B i ≠ 0)
    (hC : ∀ j side, C j side ≠ 0) :
    (D.pattern.wedge (D.scaled u w Y T A B C)).toCols₁.det ≠ 0 ∧
    (D.pattern.rows (D.scaled u w Y T A B C)).toCols₁.det ≠ 0 := by
  let P := D.pattern
  let z := D.scaled u w Y T A B C
  let v := D.values u w Y T
  let L := diagonal (fun i => A i * B i)
  have hn : L.det ≠ 0 := by
    rw [show L = diagonal _ from rfl,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hA i) (hB i)
  have hw : P.wedge z = L * P.wedge v := by
    ext i c
    simp only [P,z,v,L,GraphPattern.wedge,of_apply,diagonal_mul,values,
      D.small,D.large,Pi.one_apply,one_mul]
    split_ifs <;> ring
  have h1 : (P.wedge z).toCols₁ = L * (P.wedge v).toCols₁ := by rw [hw]; rfl
  have h2 : (P.wedge z).toCols₂ = L * (P.wedge v).toCols₂ := by rw [hw]; rfl
  have hm : P.multipliers z = L.det • P.multipliers v := by
    unfold GraphPattern.multipliers
    rw [h1,h2,cramerColumns_row_change]
  let d := fun j side => L.det * C j side
  have hpoint (j : Fin D.s) (side : Bool) (k : Fin h) :
      P.point z j side k = d j side * P.point v j side k := by
    unfold GraphPattern.point
    rw [hm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [z,v,P,values,Matrix.smul_apply,smul_eq_mul,D.target,Pi.one_apply,one_mul,d]
    ac_rfl
  let r := fun j => (d j false * d j true)^R
  have hr : (P.rows z).toCols₁ =
      Matrix.of fun j i => r j * (P.rows v).toCols₁ j i := by
    ext j i
    simp only [Matrix.toCols₁,GraphPattern.rows,of_apply,hpoint,r]
    rw [show (d j false * d j true)^R = ∏ _ : Fin P.R, d j false * d j true by simp [P]]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  change (P.wedge z).toCols₁.det ≠ 0 ∧ (P.rows z).toCols₁.det ≠ 0
  rw [h1,det_mul,hr,det_mul_column]
  refine ⟨mul_ne_zero hn g.wedge,mul_ne_zero ?_ g.rows⟩
  exact Finset.prod_ne_zero_iff.mpr fun j _ =>
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero hn (hC j false)) (mul_ne_zero hn (hC j true)))

def Good.scaled_sample (g : D.Good u w Y T) (A B : Fin D.q → K) (C : Fin D.s → Bool → K)
    (hU : GeneratesAtPoints U) (hV : GeneratesAtPoints V)
    (hL : MultiplierExtension U W V) (hd : finrank K V = h)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, B i ≠ 0) (hC : ∀ j side, C j side ≠ 0) :
    D.pattern.Sample (D.scaled u w Y T A B C) G V :=
  D.scaled_sample u w Y T A B C hU hV hL hd hA hB hC g.tests
    (g.scaled_pivots A B C hA hB hC).1 (g.scaled_pivots A B C hA hB hC).2

end
end MSPN.AdjacentPlan

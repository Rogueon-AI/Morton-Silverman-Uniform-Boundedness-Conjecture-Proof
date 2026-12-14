import MSPN.ValLocal
import MSPN.ValSum

/-! # From purely algebraic valuation inequalities to projective heights -/
namespace MSPN.Valuative
open Filter Function Module OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith ArithmeticJacobian
open scoped Classical
noncomputable section

variable {I K U W T : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
  {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter I} {e : K → ∀ i, F i} [Fintype T] [DecidableEq T]
  {b : Basis T K Ω[K⁄ℚ]} [Finite W] [Finite U]
  {w : W → K} {a : U → K} {Q : ℕ}

theorem Covers.height_bound (h : Covers b w a Q) (hw : w ≠ 0) (he : IsEval u e)
    (hd : ∃ r, ∀ i, finrank ℚ (F i) ≤ r) {H : I → ℝ} (hH : Tendsto H u atTop)
    (hh : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height (e x i) ≤ C * H i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ℝ, ∀ᶠ i in u,
      (Q : ℝ) * ht (fun j => e (w j) i) ≤ ht (fun j => e (a j) i) +
      Q * (Real.log |NumberField.discr (F i)| / finrank ℚ (F i) + ε * H i) + E := by
  obtain ⟨S,P,hl⟩ := finite_charts b hw h he
  have hne : Nonempty S := by
    obtain ⟨i,hi⟩ := hl.exists
    obtain ⟨r,hr,_⟩ := hi (.inf Classical.ofNonempty)
    exact ⟨⟨r,hr⟩⟩
  let f : S → T → K := fun r => r.val.f
  let J : S → K := fun r => r.val.J b
  have hf (r : S) (j : T) : f r j ≠ 0 := r.val.nz j
  have hj := jacobian he hd hH hh b f hf J (fun r => rfl) (fun r => r.val.jac) hε
  refine ⟨∑ᶠ t, P t,?_⟩
  filter_upwards [hl,hj,eventually_all.mpr (fun r : S =>
    eventually_all.mpr (fun t => eventual_ne he (hf r t)))] with i hs hJ hne'
  choose r hr hb using hs
  let sel : Place (F i) → S := fun v => ⟨r v,hr v⟩
  have hsum := sum_bound (fun j => e (w j) i) (fun j => e (a j) i) Q
    (fun x j => e (f x j) i) hne' (fun x => e (J x) i) P sel hb
  exact hsum.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hJ sel) (Nat.cast_nonneg _))) le_rfl)

end
end MSPN.Valuative

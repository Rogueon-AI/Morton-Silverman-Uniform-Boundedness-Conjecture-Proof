import MSPN.FrameGrid

/-!
# Uniqueness from the anchor grid

A separately interpolable function is determined by its values on
the Cartesian grid. Replace one anchor coordinate at a time.
-/
namespace MSPN.LinearSystem
open scoped Classical
noncomputable section

variable {K X : Type} [Field K] {n : ℕ} (S : LinearSystem X K)

theorem slice_zero (x : Fin S.dim → X)
    (h : (Matrix.of fun i j => S.v (x i) j).det ≠ 0)
    (f : (Fin n → X) → K)
    (slice : ∀ z i, ∃ c : Fin S.dim → K,
      ∀ t : X, f (Function.update z i t) = ∑ j, c j * S.v t j)
    (zero : ∀ j : S.Axis n, f (x ∘ j) = 0) : f = 0 := by
  let A := Matrix.of fun i j => S.v (x i) j
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have vanish (s : Finset (Fin n)) (z : Fin n → X)
      (hz : ∀ i ∉ s, z i ∈ Set.range x) : f z = 0 := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
      choose j hj using fun i => hz i (Finset.notMem_empty _)
      exact (show z = x ∘ j from (funext hj).symm).symm ▸ zero j
    | @insert i s hi ih =>
      obtain ⟨c,hc⟩ := slice z i
      have hc0 : A.mulVec c = 0 := by
        funext k
        have hk : f (Function.update z i (x k)) = 0 := by
          apply ih
          intro l hl
          by_cases eq : l = i
          · subst l
            exact ⟨k,(Function.update_self i (x k) z).symm⟩
          · rw [Function.update_of_ne eq]
            exact hz l (by simp [eq,hl])
        rw [hc] at hk
        simpa only [A,Matrix.mulVec,Matrix.of_apply,dotProduct,Pi.zero_apply,
          mul_comm] using hk
      have cz : c = 0 := hinj (hc0.trans (Matrix.mulVec_zero A).symm)
      simpa [cz] using hc (z i)
  funext z
  exact vanish Finset.univ z (by simp)

end
end MSPN.LinearSystem

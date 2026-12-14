import MSPN.SliceSpan
import MSPN.RestrictionData

/-!
# Identifying the entire section space by restriction to one factor at a time

The linear map e is evaluation on the marked product in product frames.
It suffices that it separates sections, that pure products occur, and
that the sections on every one-factor slice lie in the given system.
-/
namespace MSPN.LinearSystem
open Module Matrix
open scoped Classical
noncomputable section

variable {K X H : Type} [Field K] [AddCommGroup H] [Module K H] {n : ℕ}
    (S : LinearSystem X K)

def synthesize (p : S.Axis n → H) : (S.Axis n → K) →ₗ[K] H where
  toFun c := ∑ j, c j • p j
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, mul_smul]

theorem coordinates (x : Fin S.dim → X)
    (hx : (Matrix.of fun i j => S.v (x i) j).det ≠ 0)
    (e : H →ₗ[K] ((Fin n → X) → K)) (hi : Function.Injective e)
    (pure : ∀ j : S.Axis n, ∃ v, ∀ z, e v z = ∏ i, S.v (z i) (j i))
    (slice : ∀ (v : H) z i, ∃ c : Fin S.dim → K,
      ∀ t, e v (Function.update z i t) = ∑ j, c j * S.v t j) :
    ∃ π : H ≃ₗ[K] (S.Axis n → K),
      ∀ v z, e v z = ∑ j, π v j * ∏ i, S.v (z i) (j i) := by
  choose p hp using pure
  let A := tensorGrid (fun _ : Fin n => Matrix.of fun i j => S.v (x i) j)
  have hu : IsUnit A := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,show A.det = _ from det_tensorGrid _]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hx
  let f := S.synthesize (K := K) p
  have he (c : S.Axis n → K) (z : Fin n → X) :
      e (f c) z = ∑ j, c j * ∏ i, S.v (z i) (j i) := by
    simp [f,synthesize, map_sum, Finset.sum_apply,hp]
  have ea (c : S.Axis n → K) (i : S.Axis n) : e (f c) (x ∘ i) = A.mulVec c i := by
    rw [he]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have inj : Function.Injective f := by
    intro c d h
    apply mulVec_injective_iff_isUnit.mpr hu
    funext i
    rw [← ea,← ea,h]
  have surj : Function.Surjective f := by
    intro v
    obtain ⟨c,hc⟩ := mulVec_surjective_iff_isUnit.mpr hu (fun i => e v (x ∘ i))
    refine ⟨c,sub_eq_zero.mp (hi ?_)⟩
    rw [map_zero]
    apply S.slice_zero x hx _ (slice _)
    intro i
    rw [map_sub,Pi.sub_apply,ea,hc]
    exact sub_self _
  let u := LinearEquiv.ofBijective f ⟨inj,surj⟩
  refine ⟨u.symm,fun v z => ?_⟩
  rw [← he]
  exact congrArg (fun a => e a z) (u.apply_symm_apply v).symm

end
end MSPN.LinearSystem

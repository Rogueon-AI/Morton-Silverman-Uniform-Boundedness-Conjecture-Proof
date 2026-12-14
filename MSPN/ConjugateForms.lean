import MSPN.RawForms
import MSPN.CoordinateChange

/-!
# Changing coordinates in a homogeneous presentation

The pullback of the equations and the conjugated tuple keep the same
degrees. Invertibility after extension of scalars proves that no new
geometric base point is introduced.
-/
namespace MSPN
open MvPolynomial Projectivization
open scoped Classical
noncomputable section
variable {K L σ : Type} [Field K] [Field L] [Fintype σ] [DecidableEq σ]

/-- A linear change of coordinates stays injective over any field extension.
The identity for its inverse is checked on the original coordinate vectors. -/
theorem eval₂_linearForms_ne_zero (T : (σ → K) ≃ₗ[K] (σ → K)) (φ : K →+* L)
    {x : σ → L} (hx : x ≠ 0) :
    (fun i => eval₂ φ x (linearForms T.toLinearMap i)) ≠ 0 := by
  intro h
  have hz (i : σ) : ∑ j, φ (T (Pi.single j 1) i) * x j = 0 := by
    have hi : eval₂ φ x (linearForms T.toLinearMap i) = 0 := congrFun h i
    rwa [eval₂_linearForms] at hi
  apply hx
  funext i
  have coeff (j : σ) :
      ∑ k, T.symm (Pi.single k 1) i * T (Pi.single j 1) k = (Pi.single j 1 : σ → K) i := by
    have he : eval₂ (RingHom.id K) (T (Pi.single j 1)) (linearForms T.symm.toLinearMap i) =
        (Pi.single j 1 : σ → K) i :=
      (eval_linearForms T.symm.toLinearMap _ i).trans (congrFun (T.symm_apply_apply _) i)
    rwa [eval₂_linearForms] at he
  have hsum : ∑ k, φ (T.symm (Pi.single k 1) i) *
      (∑ j, φ (T (Pi.single j 1) k) * x j) = 0 := by simp [hz]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.sum_mul, ← map_sum, coeff] at hsum
  simpa [Pi.single_apply] using hsum

namespace RawForms
variable {d q R : ℕ} {X : Set (Pt K q)} {g : Pt K q → Pt K q}

private def pull (T : (σ → K) ≃ₗ[K] (σ → K)) (p : MvPolynomial σ K) :=
  bind₁ (linearForms T.toLinearMap) p

private theorem pull_homogeneous (T : (σ → K) ≃ₗ[K] (σ → K))
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) : (pull T p).IsHomogeneous d := by
  have h := hp.aeval _ (linearForms_homogeneous T.toLinearMap)
  rw [one_mul] at h
  exact h

private theorem eval_pull (T : (σ → K) ≃ₗ[K] (σ → K)) (x : σ → K) (p : MvPolynomial σ K) :
    eval x (pull T p) = eval (T x) p := by
  have he : eval x (pull T p) =
      eval (fun j => eval x (linearForms T.toLinearMap j)) p :=
    eval₂Hom_bind₁ (RingHom.id K) x _ p
  simpa using he

private theorem aeval_pull [Algebra K L] (T : (σ → K) ≃ₗ[K] (σ → K)) (x : σ → L)
    (p : MvPolynomial σ K) :
    aeval x (pull T p) = aeval (fun j => aeval x (linearForms T.toLinearMap j)) p :=
  eval₂Hom_bind₁ (algebraMap K L) x _ p

attribute [local instance] projectiveZariski

/-- The degree bound on the defining equations and the degree of the
map are unchanged by conjugating with a projectivity. -/
theorem change (H : RawForms X g d R) (T : (Fin (q+1) → K) ≃ₗ[K] (Fin (q+1) → K)) :
    Nonempty (RawForms (projectivity T '' X)
      (projectivity T ∘ g ∘ (projectivity T).symm) d R) := by
  let U := fun i => pull T.symm (H.P i)
  let V := fun i => bind₁ U (linearForms T.toLinearMap i)
  have deg : ∀ i, (U i).IsHomogeneous d := fun i => pull_homogeneous T.symm (H.hP i)
  have mem (x : Fin (q+1) → K) (hx : x ≠ 0) :
      Projectivization.mk K x hx ∈ projectivity T '' X ↔
        Projectivization.mk K (T.symm x) ((map_ne_zero_iff _ T.symm.injective).mpr hx) ∈ X := by
    change _ ↔ (projectivity T).symm (Projectivization.mk K x hx) ∈ X
    constructor
    · rintro ⟨z,hz,h⟩
      rwa [← h, Homeomorph.symm_apply_apply]
    · exact fun h => ⟨_,h,(projectivity T).apply_symm_apply _⟩
  refine ⟨⟨H.t,H.b,V,fun j => pull T.symm (H.J j),?_,
    fun j => pull_homogeneous T.symm (H.hJ j),H.hb,?_,?_,?_,?_⟩⟩
  · intro i
    have h := (linearForms_homogeneous T.toLinearMap i).aeval U deg
    rw [mul_one] at h
    exact h
  · intro x hx hj
    let y := fun i => aeval x (linearForms T.symm.toLinearMap i)
    have hy : y ≠ 0 := eval₂_linearForms_ne_zero T.symm (algebraMap K _) hx
    have hn : (fun i => aeval x (U i)) ≠ 0 := by
      simp only [U, aeval_pull] at hj ⊢
      exact H.hn y hy hj
    have ev : (fun i => aeval x (V i)) = fun i =>
        eval₂ (algebraMap K (AlgebraicClosure K)) (fun j => aeval x (U j))
          (linearForms T.toLinearMap i) :=
      funext fun i => eval₂Hom_bind₁ (algebraMap K _) x U (linearForms T.toLinearMap i)
    rw [ev]
    exact eval₂_linearForms_ne_zero T _ hn
  · intro x hx
    rw [mem x hx, H.he]
    simp only [eval_pull]
  · intro x hx hxX
    obtain ⟨hn,ha⟩ := H.ha _ _ ((mem x hx).mp hxX)
    have ev : (fun i => eval x (V i)) = T (fun j => eval (T.symm x) (H.P j)) := by
      funext i
      have h : eval x (V i) = eval (fun j => eval x (U j)) (linearForms T.toLinearMap i) :=
        eval₂Hom_bind₁ (RingHom.id K) x U (linearForms T.toLinearMap i)
      rw [h,eval_linearForms]
      simp only [U,eval_pull]
      rfl
    rw [ev]
    refine ⟨(map_ne_zero_iff _ T.injective).mpr hn,?_⟩
    rw [Function.comp_apply,Function.comp_apply,projectivity_symm,
      projectivity_mk,ha,projectivity_mk]
  · rintro _ ⟨z,hz,rfl⟩
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact Set.mem_image_of_mem _ (H.hm hz)

end RawForms
end
end MSPN

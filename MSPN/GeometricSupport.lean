import MSPN.FiniteProjective
import MSPN.ProjectiveClosed
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Geometric irreducibility and density of the marked support

Restrict an equation to base-field points via linear functionals on its
coefficients. The field-extension map on projective points is continuous
and therefore preserves irreducibility of the support after closure.
-/
namespace MSPN
open MvPolynomial Projectivization Set
noncomputable section
variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L] {N : ℕ}

theorem extendVector_ne_zero (x : Fin (N+1) → K) (hx : x ≠ 0) :
    (algebraMap K L ∘ x) ≠ 0 := by
  intro h
  exact hx (funext fun i => (map_eq_zero (algebraMap K L)).mp (congrFun h i))

def baseChangePt : Pt K N → Pt L N :=
  Projectivization.lift
    (fun x => mk L _ (extendVector_ne_zero L x.val x.property)) (by
      intro x y a h
      refine (mk_eq_mk_iff' L _ _ _ _).mpr ⟨algebraMap K L a, ?_⟩
      funext i
      simp [h])

theorem baseChangePt_mk (x : Fin (N+1) → K) (hx : x ≠ 0) :
    baseChangePt L (mk K x hx) = mk L _ (extendVector_ne_zero L x hx) := rfl

theorem baseChangePt_injective :
    Function.Injective (baseChangePt L : Pt K N → Pt L N) := by
  intro x y h
  let φ := algebraMap K L
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' L _ _ (extendVector_ne_zero L x.rep x.rep_nonzero)
    (extendVector_ne_zero L y.rep y.rep_nonzero)).mp
      (by rw [← baseChangePt_mk L x.rep x.rep_nonzero,
              ← baseChangePt_mk L y.rep y.rep_nonzero, mk_rep,mk_rep,h])
  exact eq_of_scaled_reps φ (a := 1) (b := c) one_ne_zero ((one_smul _ _).trans hc.symm)

variable {L}
def projectCoefficients {σ : Type} (p : MvPolynomial σ L) (u : L →ₗ[K] K) :
    MvPolynomial σ K := ∑ m ∈ p.support, monomial m (u (p.coeff m))

theorem eval_projectCoefficients {σ : Type} (p : MvPolynomial σ L)
    (u : L →ₗ[K] K) (x : σ → K) :
    eval x (projectCoefficients p u) = u (eval (algebraMap K L ∘ x) p) := by
  unfold projectCoefficients
  rw [map_sum,eval_eq _ p,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial]
  simp only [Function.comp_apply, ← map_pow, ← map_prod, Finsupp.prod]
  rw [mul_comm (p.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable (L)
theorem baseChangePt_continuous :
    @Continuous (Pt K N) (Pt L N) (projectiveZariski K N) (projectiveZariski L N)
      (baseChangePt L) := by
  let _ := projectiveZariski K N
  let _ := projectiveZariski L N
  apply continuous_iff_isClosed.mpr
  intro W hw
  obtain ⟨A,hA⟩ := projective_closed_affine hw
  let E := {q : MvPolynomial (Fin (N+1)) K |
    ∃ p ∈ A, ∃ u : L →ₗ[K] K, projectCoefficients p u = q}
  apply isClosed_coinduced.mpr
  apply isClosed_induced_iff.mpr
  refine ⟨_,PrimeSpectrum.isClosed_zeroLocus E, ?_⟩
  ext x
  rw [mem_preimage, PrimeSpectrum.mem_zeroLocus, mem_preimage, mem_preimage, mk'_eq_mk,
      baseChangePt_mk, hA]
  change (∀ ⦃q⦄, q ∈ E → eval x.val q = 0) ↔ _
  constructor
  · intro h p hp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro u
    rw [← eval_projectCoefficients]
    exact h ⟨p,hp,u,rfl⟩
  · rintro h _ ⟨p,hp,u,rfl⟩
    rw [eval_projectCoefficients, h p hp, map_zero]

/-- For any extension, including an algebraic closure, the closure of the
extended marks is exactly the irreducible closure of the extended support. -/
theorem geometric_support {W T : Set (Pt K N)}
    (hw : @IsIrreducible (Pt K N) (projectiveZariski K N) W)
    (ht : @closure (Pt K N) (projectiveZariski K N) T = W)
    (hi : T.Infinite) :
    let _ := projectiveZariski L N
    IsIrreducible (closure (baseChangePt L '' W)) ∧
    closure (baseChangePt L '' T) = closure (baseChangePt L '' W) ∧
    (baseChangePt L '' T).Infinite := by
  let _ := projectiveZariski K N
  let _ := projectiveZariski L N
  have hc := baseChangePt_continuous (K := K) (N := N) L
  refine ⟨(hw.image _ hc.continuousOn).closure, ?_, hi.image (baseChangePt_injective L).injOn⟩
  rw [← ht,closure_image_closure hc]

end
end MSPN

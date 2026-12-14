import MSPN.GraphFrame
import MSPN.Target

/-!
# Coordinates on an embedded support

The evaluation vector in a basis of a space of functions is the dual
coordinate vector of the evaluation functional. Changing basis therefore
acts on all points simultaneously by a single linear equivalence.
-/

namespace MSPN
open Module Projectivization
open scoped Classical
noncomputable section

variable {K X ι : Type} [Field K] {V : Submodule K (X → K)} {q : ℕ}

theorem basis_evaluation_change_general (B B' : Module.Basis ι K V) :
    ∃ T : (ι → K) ≃ₗ[K] (ι → K),
      ∀ x : X, (fun i => (B' i).val x) = T (fun i => (B i).val x) := by
  refine ⟨(B.constr (M' := K) K).trans (B'.constr K).symm, fun x => ?_⟩
  let f : V →ₗ[K] K := (LinearMap.proj x).comp V.subtype
  change (B'.constr K).symm f = (B'.constr K).symm ((B.constr K) ((B.constr K).symm f))
  rw [LinearEquiv.apply_symm_apply]

theorem basis_evaluation_change (B B' : Module.Basis (Fin (q+1)) K V) :
    ∃ T : (Fin (q+1) → K) ≃ₗ[K] (Fin (q+1) → K),
      ∀ x : X, (fun i => (B' i).val x) = T (fun i => (B i).val x) :=
  basis_evaluation_change_general B B'

theorem basis_evaluation_ne_zero (B B' : Module.Basis ι K V) (x : X)
    (hx : (fun i => (B i).val x) ≠ 0) : (fun i => (B' i).val x) ≠ 0 := by
  obtain ⟨T,hT⟩ := basis_evaluation_change_general B B'
  rw [hT]
  exact fun h => hx (T.injective (h.trans (map_zero T).symm))

/-- Spanning by the chosen vectors makes their coordinate functions linearly independent. -/
theorem independent_coordinates [Fintype ι] (v : X → ι → K)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    LinearIndependent K (fun i x => v x i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let f : (ι → K) →ₗ[K] K := ∑ j, c j • LinearMap.proj j
  have he (u : ι → K) : f u = ∑ j, c j * u j := by
    simp [f,LinearMap.sum_apply]
  have hk : Submodule.span K (Set.range v) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,he]
    simpa only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc x
  rw [hv] at hk
  have hi : f (Pi.single i 1) = 0 := hk Submodule.mem_top
  simpa [he,Pi.single_apply] using hi

theorem coordinate_basis [Fintype ι] (v : X → ι → K)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ (V : Submodule K (X → K)) (B : Module.Basis ι K V),
      ∀ x, (fun i => (B i).val x) = v x := by
  have h := independent_coordinates v hv
  refine ⟨_,Module.Basis.span h,fun x => ?_⟩
  funext i
  exact congrFun (Module.Basis.coe_span_apply h i) x

/-- With the standard representatives of a linearly nondegenerate point
set, the linear system spanned by the coordinates recovers the embedding. -/
theorem projective_coordinate_basis (W : Set (Pt K q))
    (hW : Submodule.span K (Set.range fun x : W => x.val.rep) = ⊤) :
    ∃ (V : Submodule K (W → K)) (B : Module.Basis (Fin (q+1)) K V),
      ∀ x : W, (fun i => (B i).val x) = x.val.rep :=
  coordinate_basis _ hW

/-- The choice of a nonzero lift at every point does not change the
linear span and hence does not affect availability of a coordinate basis. -/
theorem coordinate_basis_of_representatives
    (p : X → Pt K q) (hp : Submodule.span K (Set.range fun x => (p x).rep) = ⊤)
    (v : X → Fin (q+1) → K) (hv : ∀ x, v x ≠ 0)
    (he : ∀ x, mk K (v x) (hv x) = p x) :
    ∃ (V : Submodule K (X → K)) (B : Module.Basis (Fin (q+1)) K V),
      ∀ x, (fun i => (B i).val x) = v x := by
  apply coordinate_basis
  apply top_unique
  rw [← hp]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' K _ _ (p x).rep_nonzero (hv x)).mp
    ((p x).mk_rep.trans (he x).symm)
  change (p x).rep ∈ Submodule.span K (Set.range v)
  rw [← hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x,rfl⟩)

/-- Every other basis of the same linear system has a simultaneous
description as an invertible change of ambient coordinates. -/
theorem projective_coordinate_system (W : Set (Pt K q))
    (hW : Submodule.span K (Set.range fun x : W => x.val.rep) = ⊤) :
    ∃ (V : Submodule K (W → K)) (B : Module.Basis (Fin (q+1)) K V),
      (∀ x : W, (fun i => (B i).val x) = x.val.rep) ∧
      ∀ B' : Module.Basis (Fin (q+1)) K V,
        ∃ T : (Fin (q+1) → K) ≃ₗ[K] (Fin (q+1) → K),
          ∀ x : W, (fun i => (B' i).val x) = T x.val.rep := by
  obtain ⟨V,B,hB⟩ := projective_coordinate_basis W hW
  refine ⟨V,B,hB,fun B' => ?_⟩
  obtain ⟨T,hT⟩ := basis_evaluation_change B B'
  exact ⟨T,fun x => (hT x).trans (congrArg T (hB x))⟩

end
end MSPN

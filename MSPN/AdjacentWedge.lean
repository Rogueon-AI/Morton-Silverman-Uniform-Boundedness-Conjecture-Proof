import MSPN.PivotFrame
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Choosing a nonsingular wedge subsystem

Each row uses two basis sections of the small system at a single point.
Their full kernel is the space of multipliers. A row basis and a column
permutation therefore give a square pivot with the required nullity.
-/

namespace MSPN
open Matrix Module
open scoped Classical
noncomputable section

variable {K X : Type} [Field K] {U W V : Submodule K (X → K)} {a b q h : ℕ}
  (u : Module.Basis (Fin a) K U) (w : Module.Basis (Fin b) K W)

theorem exists_eval_ne_zero (hU : GeneratesAtPoints U) (x : X) :
    ∃ i, (u i).val x ≠ 0 := by
  obtain ⟨s,hs⟩ := hU x
  by_contra! h
  let ev : U →ₗ[K] K := (LinearMap.proj x).comp U.subtype
  have he : ev = 0 := u.ext fun i => h i
  exact hs (LinearMap.congr_fun he s)

/-- Bilinearity in the two test sections permits testing on basis pairs. -/
theorem wedge_basis_iff (T : U →ₗ[K] W) :
    T ∈ LinearMap.ker (wedgeRows U W) ↔
      ∀ x i j, (T (u i)).val x * (u j).val x = (T (u j)).val x * (u i).val x := by
  rw [mem_wedge_kernel]
  refine ⟨fun h x i j => h x (u i) (u j), ?_⟩
  intro h x s t
  let e : U →ₗ[K] K := (LinearMap.proj x).comp U.subtype
  let f : U →ₗ[K] K := ((LinearMap.proj x).comp W.subtype).comp T
  have hh (i : Fin a) : f (u i) • e = e (u i) • f := by
    apply u.ext
    intro j
    change (T (u i)).val x * (u j).val x = (u i).val x * (T (u j)).val x
    rw [h,mul_comm]
  have hh' : e t • f = f t • e := by
    apply u.ext
    intro i
    change e t * f (u i) = f t * e (u i)
    rw [mul_comm,mul_comm (f t)]
    exact LinearMap.congr_fun (hh i) t
  rw [mul_comm]
  exact LinearMap.congr_fun hh' s

namespace AdjacentWedge

variable (col : Fin a × Fin b ≃ Fin q ⊕ Fin h)

def coords : (U →ₗ[K] W) ≃ₗ[K] (Fin q ⊕ Fin h → K) :=
  (LinearMap.toMatrix u w).trans {
    toFun := fun M c => M (col.symm c).2 (col.symm c).1
    invFun := fun v => Matrix.of fun i j => v (col (j,i))
    left_inv := by intro M; ext; simp
    right_inv := by intro v; funext c; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def allRows : Matrix (X × Fin a × Fin a) (Fin q ⊕ Fin h) K :=
  Matrix.of fun r c =>
    let k := col.symm c
    (w k.2).val r.1 *
      ((if k.1 = r.2.1 then (u r.2.2).val r.1 else 0) -
       (if k.1 = r.2.2 then (u r.2.1).val r.1 else 0))

theorem action (T : U →ₗ[K] W) (x : X) (i j : Fin a) :
    (allRows u w col *ᵥ coords u w col T) (x,i,j) =
      (T (u i)).val x * (u j).val x - (T (u j)).val x * (u i).val x := by
  have hs (l : Fin a) : ∑ k, coords u w col T (col (l,k)) * (w k).val x =
      (T (u l)).val x := by
    have he := congrArg (fun s : W => s.val x) (w.sum_repr (T (u l)))
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro k _
    change LinearMap.toMatrix u w T (col.symm (col (l,k))).2 (col.symm (col (l,k))).1 *
      (w k).val x = _
    rw [Equiv.symm_apply_apply,LinearMap.toMatrix_apply]
  rw [← hs,← hs,mulVec,dotProduct,← Equiv.sum_comp col,Fintype.sum_prod_type_right]
  simp only [allRows, of_apply, Equiv.symm_apply_apply, mul_sub, sub_mul, mul_ite, ite_mul,
    zero_mul, mul_zero, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [mul_comm,mul_assoc]

theorem kernel (hU : GeneratesAtPoints U) (hL : MultiplierExtension U W V) :
    finrank K (LinearMap.ker (allRows u w col).mulVecLin) = finrank K V := by
  have he : (LinearMap.ker (wedgeRows U W)).map (coords u w col).toLinearMap =
      LinearMap.ker (allRows u w col).mulVecLin := by
    ext v
    obtain ⟨T,rfl⟩ := (coords u w col).surjective v
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, wedge_basis_iff u,
      LinearMap.mem_ker, Matrix.mulVecLin_apply]
    simp only [funext_iff, Prod.forall, action, Pi.zero_apply, sub_eq_zero]
  rw [← he, ← ((coords u w col).submoduleMap _).finrank_eq, ← (multiplicationEquiv hU hL).finrank_eq]

theorem exists_pivot {n m : ℕ} (A : Matrix (Fin n) (Fin n ⊕ Fin m) K)
    (hA : Submodule.span K (Set.range A.col) = ⊤) :
    ∃ σ : Equiv.Perm (Fin n ⊕ Fin m), (A.submatrix id (σ ∘ Sum.inl)).det ≠ 0 := by
  obtain ⟨v,hv,_,hi⟩ := show ∃ v : Fin n → Fin n → K,
      (∀ i, v i ∈ Set.range A.col) ∧
      Submodule.span K (Set.range v) = ⊤ ∧ LinearIndependent K v from by
    have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
    have hh : Module.finrank K (Submodule.span K (Set.range A.col)) = n := by
      rw [hA, finrank_top]
      simp
    rw [hh,hA] at h
    exact h
  choose f hf using hv
  have hinj : Function.Injective f := by
    intro i j h
    apply hi.injective
    rw [← hf, ← hf, h]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl f Sum.inl_injective hinj
  have hh : (A.submatrix id (σ ∘ Sum.inl)).col = v := by
    funext j
    change A.col (σ (Sum.inl j)) = v j
    rw [hσ, hf]
  have hd : (A.submatrix id (σ ∘ Sum.inl)).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff, hh]
    exact hi
  exact ⟨σ,hd⟩

theorem choose_rows (hU : GeneratesAtPoints U) (hL : MultiplierExtension U W V)
    (hd : finrank K V = h) :
    ∃ (q : ℕ) (col : Fin a × Fin b ≃ Fin q ⊕ Fin h) (r : Fin q → X × Fin a × Fin a),
      ((allRows u w col).submatrix r id).toCols₁.det ≠ 0 := by
  let ρ : Fin a × Fin b ≃ Fin (a*b) ⊕ Fin 0 := Fintype.equivOfCardEq (by simp)
  let e := coords u w ρ
  let _ : Module.Finite K (U →ₗ[K] W) := Module.Finite.equiv e.symm
  have hle : h ≤ a*b := by
    rw [← hd,(multiplicationEquiv hU hL).finrank_eq]
    apply (Submodule.finrank_le (LinearMap.ker (wedgeRows U W))).trans
    rw [e.finrank_eq]
    simp
  let q := a*b-h
  have hc : q + h = a*b := Nat.sub_add_cancel hle
  let σ : Fin a × Fin b ≃ Fin q ⊕ Fin h := Fintype.equivOfCardEq (by simp [hc])
  obtain ⟨r,_,hr⟩ := finite_row_frame (allRows u w σ) ((kernel u w σ hU hL).trans hd)
  obtain ⟨π,hπ⟩ := exists_pivot _ hr
  exact ⟨q,σ.trans π.symm,r,hπ⟩

end AdjacentWedge
end
end MSPN

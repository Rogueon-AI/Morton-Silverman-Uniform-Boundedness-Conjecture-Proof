import MSPN.GraphFrame
import MSPN.UltraPolarized
import Mathlib.LinearAlgebra.Determinant

/-!
# Descent of the graph equations to the field of code ratios

A nonzero Plücker coordinate selects a pivot for the graph evaluation
matrix. Cramer's rule puts its row reduction over the ratio field. The
kernel is computed after extending scalars back to the original field.
-/
namespace MSPN.GraphPattern
open Matrix Module Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {J : ℕ} (P : GraphPattern J)
variable {L : Type} [Field L] {X : Type} {V : Submodule L (X → L)}
  (G : Set (X × X)) (e₀ : Module.Basis (Fin P.h) L V)

/-- Realize the simultaneous matrix as a change to a genuine basis. -/
theorem exists_changed_basis (M : Matrix (Fin P.h) (Fin P.h) L) (hm : M.det ≠ 0) :
    ∃ b : Module.Basis (Fin P.h) L V, (e₀.toMatrix b)ᵀ = M := by
  let v := e₀.toMatrixEquiv.symm Mᵀ
  have hv : e₀.toMatrix v = Mᵀ := e₀.toMatrixEquiv.apply_symm_apply _
  have hu : IsUnit (e₀.det v) := by
    rw [Module.Basis.det_apply,hv,det_transpose]
    exact isUnit_iff_ne_zero.mpr hm
  obtain ⟨hi,hs⟩ := (Module.Basis.is_basis_iff_det e₀).mpr hu
  refine ⟨Module.Basis.mk hi hs.ge, ?_⟩
  rw [Module.Basis.coe_mk,hv,transpose_transpose]

/-- Every nonzero ordered maximal minor occurs up to sign in the code. -/
theorem minor_in_code
    (A : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) L) (f : Fin P.s → Fin P.s ⊕ Fin P.t)
    (hf : (A.submatrix id f).det ≠ 0) :
    ∃ j, P.minors A j = (A.submatrix id f).det ∨
      P.minors A j = -(A.submatrix id f).det := by
  have hinj : Function.Injective f := by
    intro i j hij
    apply (Matrix.linearIndependent_cols_of_det_ne_zero hf).injective
    change A.col (f i) = A.col (f j)
    rw [hij]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl f Sum.inl_injective hinj
  have he : σ ∘ Sum.inl = f := funext hσ
  refine ⟨P.order.symm σ, ?_⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [minors,he,hs]

theorem minor_ratio_mem
    (A : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) L)
    (S : Subfield L) (hS : ∀ i j, P.minors A i / P.minors A j ∈ S)
    (f g : Fin P.s → Fin P.s ⊕ Fin P.t) (hg : (A.submatrix id g).det ≠ 0) :
    (A.submatrix id f).det / (A.submatrix id g).det ∈ S := by
  by_cases hf : (A.submatrix id f).det = 0
  · rw [hf,zero_div]; exact S.zero_mem
  obtain ⟨i,hi⟩ := P.minor_in_code A f hf
  obtain ⟨j,hj⟩ := P.minor_in_code A g hg
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    simpa [hi,hj,div_neg,neg_div] using hS i j

/-- Row reduction normalized by one common pivot, with all coefficients
in any subfield containing the code ratios. No assumption of generic
position for a predetermined order of the columns is needed. -/
theorem row_descent (A : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) L)
    (S : Subfield L) (hS : ∀ i j, P.minors A i / P.minors A j ∈ S)
    (hn : P.minors A ≠ 0) :
    ∃ (B : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) S)
      (f : Fin P.s → Fin P.s ⊕ Fin P.t), B.submatrix id f = 1 ∧
      LinearMap.ker (B.map S.subtype).mulVecLin = LinearMap.ker A.mulVecLin := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  let f := P.order k ∘ Sum.inl
  let M := A.submatrix id f
  have hm : M.det ≠ 0 := right_ne_zero_of_mul (show P.minors A k ≠ 0 from hk)
  let U := M.det⁻¹ • M.adjugate
  have h1 : U * M = 1 := by
    unfold U
    rw [Matrix.smul_mul, adjugate_mul, inv_smul_smul₀ hm]
  have h2 : M * U = 1 := by
    unfold U
    rw [Matrix.mul_smul, mul_adjugate, inv_smul_smul₀ hm]
  have hc (i : Fin P.s) (j : Fin P.s ⊕ Fin P.t) : (U * A) i j ∈ S := by
    let g := Function.update f i j
    have hM : M.updateCol i (A.col j) = A.submatrix id g := by
      ext r l
      by_cases h : l = i <;> simp [M,g,h]
    have hA : (M.adjugate * A) i j = (A.submatrix id g).det := by
      change (M.adjugate *ᵥ A.col j) i = _
      rw [← cramer_eq_adjugate_mulVec, cramer_apply, hM]
    unfold U
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,hA,mul_comm,← div_eq_mul_inv]
    exact P.minor_ratio_mem A S hS g f hm
  let B : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) S :=
    Matrix.of fun i j => ⟨(U * A) i j,hc i j⟩
  refine ⟨B,f,?_,?_⟩
  · have h : (U * A).submatrix id f = 1 := h1
    ext i j
    change (U * A).submatrix id f i j = S.subtype ((1 : Matrix (Fin P.s) (Fin P.s) S) i j)
    rw [h]
    simp [Matrix.one_apply]
  · have he : B.map S.subtype = U * A := rfl
    rw [he]
    ext v
    simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
    constructor
    · intro hv
      have h := congrArg (fun z => M *ᵥ z) hv
      rw [mulVec_mulVec, h2, one_mulVec, mulVec_zero] at h
      exact h
    · intro hv
      rw [hv, mulVec_zero]

/-- Kernel descent for an arbitrary graph code. The bound on the
codimension is read once in the original basis. -/
theorem descent {c : Fin P.size → L} (full : P.Complete)
    (hd : finrank L (P.equations G e₀) = P.t) (hc : P.IsGraphCode G e₀ c)
    (S : Subfield L) (hS : ∀ i j, c i / c j ∈ S) :
    ∃ (e : Module.Basis (Fin P.h) L V) (B : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) S)
      (f : Fin P.s → Fin P.s ⊕ Fin P.t), B.submatrix id f = 1 ∧
      LinearMap.ker (B.map S.subtype).mulVecLin = P.equations G e := by
  obtain ⟨T,M,hs,hm,rfl⟩ := hc
  obtain ⟨e,he⟩ := P.exists_changed_basis e₀ M hm.1
  let A := (P.evaluations G e).submatrix T id
  have hA : P.orbitCode (P.anchors T e₀) M = P.minors A := by
    rw [orbitCode, ← he, orbitRows_anchors]
  rw [hA] at hS
  obtain ⟨B,f,hB,hker⟩ := P.row_descent A S hS (hA ▸ hm.2)
  refine ⟨e,B,f,hB,hker.trans ?_⟩
  have hs' : Submodule.span L (Set.range A.col) = ⊤ :=
    top_unique (hs ▸ P.evaluations_span T e e₀ full)
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.range_mulVecLin,hs',finrank_top] at hr
  have hr' : finrank L (LinearMap.ker A.mulVecLin) = P.t := by simpa using hr
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact funext fun j => congrFun (show P.evaluations G e *ᵥ z = 0 from hz) (T j)
  · rw [hr',P.equations_finrank G e₀ e full,hd]

section Ultra
variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] {u : Ultrafilter ι}
  {W : Submodule (Ultrafield u F) (X → Ultrafield u F)}
  (b : Module.Basis (Fin P.h) (Ultrafield u F) W)
  {c : Fin P.size → Ultrafield u F}

theorem ratio_mem_codeField (c : Fin P.size → Ultrafield u F) (i j : Fin P.size) :
    c i / c j ∈ Subfield.closure (codeRatios u (P.realized c)) := by
  apply Subfield.subset_closure
  refine ⟨(i,j),?_⟩
  change Ultrafield.mk (u := u) (Ultrafield.rep (c i) / Ultrafield.rep (c j)) = _
  rw [Ultrafield.mk_div, Ultrafield.mk_rep, Ultrafield.mk_rep]

/-- The generic subspace of graph equations is cut out by a matrix
with an identity pivot and entries in the field generated by the code. -/
theorem code_descent (full : P.Complete)
    (hd : finrank (Ultrafield u F) (P.equations G b) = P.t)
    (hc : P.IsGraphCode G b c) :
    let S := Subfield.closure (codeRatios u (P.realized c))
    ∃ (e : Module.Basis (Fin P.h) (Ultrafield u F) W)
      (B : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) S)
      (f : Fin P.s → Fin P.s ⊕ Fin P.t), B.submatrix id f = 1 ∧
      LinearMap.ker (B.map S.subtype).mulVecLin = P.equations G e :=
  P.descent G b full hd hc _ (P.ratio_mem_codeField c)

/-- Columns of the projection onto the kernel give an explicit list of
equations with coefficients in S, spanning the whole equation space. -/
theorem kernel_generators {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (S : Subfield L) (B : Matrix α β S) (f : α → β)
    (hf : B.submatrix id f = 1) :
    ∃ Q : Matrix β β S, Submodule.span L (Set.range (Q.map S.subtype).col) =
      LinearMap.ker (B.map S.subtype).mulVecLin := by
  let E := (1 : Matrix β β S).submatrix id f
  have he : B * E = 1 := by
    refine (mul_submatrix_one (Equiv.refl _) f B).trans hf
  let Q := 1 - E * B
  have hq : B * Q = 0 := by
    unfold Q
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, he, Matrix.one_mul, sub_self]
  refine ⟨Q,?_⟩
  rw [← Matrix.range_mulVecLin]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,← Matrix.map_mul,hq,
      Matrix.map_zero _ (map_zero S.subtype),zero_mulVec]
  · intro hv
    change B.map S.subtype *ᵥ v = 0 at hv
    refine ⟨v,?_⟩
    unfold Q
    rw [mulVecLin_apply, Matrix.map_sub _ (map_sub S.subtype),
      Matrix.map_one _ (map_zero S.subtype) (map_one S.subtype), Matrix.map_mul, sub_mulVec,
      one_mulVec, ← mulVec_mulVec,hv,mulVec_zero,sub_zero]

/-- In the recovered basis, the complete degree-R space of equations of
the graph is spanned by forms with coefficients in the small field. -/
theorem code_equation_generators (full : P.Complete)
    (hd : finrank (Ultrafield u F) (P.equations G b) = P.t)
    (hc : P.IsGraphCode G b c) :
    let S := Subfield.closure (codeRatios u (P.realized c))
    ∃ (e : Module.Basis (Fin P.h) (Ultrafield u F) W)
      (Q : Matrix (Fin P.s ⊕ Fin P.t) (Fin P.s ⊕ Fin P.t) S),
      Submodule.span (Ultrafield u F) (Set.range (Q.map S.subtype).col) = P.equations G e := by
  obtain ⟨e,B,f,hf,hk⟩ := P.code_descent G b full hd hc
  obtain ⟨Q,hQ⟩ := kernel_generators _ B f hf
  exact ⟨e,Q,hQ.trans hk⟩

end Ultra

end
end MSPN.GraphPattern

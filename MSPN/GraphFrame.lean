import MSPN.GraphCode

/-!
# Intrinsic graph rank and a minimizing code

A single Hilbert function value in one basis determines the rank for
all bases. It supplies an ordered spanning list of graph pairs and the
simultaneous minimizer used in the row estimate.
-/
namespace MSPN
open Filter Matrix Module OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

/-- Even if the rows of A are indexed by an infinite type, one may
choose exactly s of them retaining the entire equation kernel. -/
theorem finite_row_frame {L I : Type} [Field L] {s t : ℕ}
    (A : Matrix I (Fin s ⊕ Fin t) L)
    (h : finrank L (LinearMap.ker A.mulVecLin) = t) :
    ∃ T : Fin s → I,
      LinearMap.ker (A.submatrix T id).mulVecLin = LinearMap.ker A.mulVecLin ∧
      Submodule.span L (Set.range (A.submatrix T id).col) = ⊤ := by
  let E := (Fin s ⊕ Fin t) → L
  let f : I → Module.Dual L E := fun i => (LinearMap.proj i).comp A.mulVecLin
  let W := Submodule.span L (Set.range f)
  have hW : W.dualCoannihilator = LinearMap.ker A.mulVecLin := by
    ext v
    change v ∈ ((Submodule.span L (Set.range f)).dualCoannihilator : Set E) ↔ _
    rw [Submodule.coe_dualCoannihilator_span]
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range, LinearMap.mem_ker]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have hd : finrank L W = s := by
    have hw := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [hW,h] at hw
    simpa [E] using hw
  obtain ⟨v,hv,hspan,_⟩ := show ∃ v : Fin s → Module.Dual L E,
      (∀ i, v i ∈ Set.range f) ∧ Submodule.span L (Set.range v) = W ∧
      LinearIndependent L v from by
    have hi := Submodule.exists_fun_fin_finrank_span_eq L (Set.range f)
    unfold W at hd
    rw [hd] at hi
    exact hi
  choose T hT using hv
  let B := A.submatrix T id
  have hk : LinearMap.ker B.mulVecLin = LinearMap.ker A.mulVecLin := by
    have hB : W = Submodule.span L (Set.range fun i => f (T i)) := by
      simp only [hT]
      exact hspan.symm
    rw [← hW,hB]
    ext z
    change _ ↔ z ∈ ((Submodule.span L (Set.range fun i => f (T i))).dualCoannihilator : Set E)
    rw [Submodule.coe_dualCoannihilator_span]
    simp only [Set.forall_mem_range, LinearMap.mem_ker]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  refine ⟨T,hk,?_⟩
  rw [← Matrix.range_mulVecLin]
  apply Submodule.eq_top_of_finrank_eq
  have hr := B.mulVecLin.finrank_range_add_finrank_ker
  rw [hk,h] at hr
  simpa [B] using hr

namespace GraphPattern
variable {J : ℕ} (P : GraphPattern J)
variable {X L : Type} [Field L] {V : Submodule L (X → L)}
  (G : Set (X × X)) (e₀ e : Module.Basis (Fin P.h) L V)

/-- Global change of basis. The rows may range over an infinite graph. -/
theorem global_span_le (full : P.Complete) :
    Submodule.span L (Set.range (P.evaluations G e).col) ≤
      Submodule.span L (Set.range (P.evaluations G e₀).col) := by
  let A := P.evaluations G e
  let B := P.evaluations G e₀
  let M := (e₀.toMatrix e)ᵀ
  have he (k : Fin P.h) (y : X) :
      (e k).val y = ∑ i, M k i * (e₀ i).val y := by
    have h := congrArg (fun s : V => s.val y) (e₀.sum_toMatrix_smul_self e k)
    simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, transpose_apply, M] using h.symm
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  let coeff (r : Fin P.R) (k : Fin P.h × Fin P.h) := M (P.word l r).1 k.1 * M (P.word l r).2 k.2
  let term (α : Fin P.R → Fin P.h × Fin P.h) (j : G) :=
    ∏ r, (e₀ (α r).1).val j.val.1 * (e₀ (α r).2).val j.val.2
  have expansion : A.col l = ∑ α, (∏ r, coeff r (α r)) • term α := by
    funext j
    change P.evaluations G e j l = _
    simp only [evaluations, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, term]
    let φ (r : Fin P.R) (k : Fin P.h × Fin P.h) :=
      coeff r k * ((e₀ k.1).val j.val.1 * (e₀ k.2).val j.val.2)
    refine Eq.trans (b := ∏ r, ∑ k, φ r k) ?_ ?_
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type, he, he, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        mul_mul_mul_comm _ _ _ _
    · rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib
  change A.col l ∈ Submodule.span L (Set.range B.col)
  rw [expansion]
  apply Submodule.sum_mem
  intro α _
  apply Submodule.smul_mem
  obtain ⟨k,σ,hσ⟩ := full α
  apply Submodule.subset_span
  refine ⟨k,?_⟩
  funext j
  change (∏ r, (e₀ (P.word k r).1).val j.val.1 *
    (e₀ (P.word k r).2).val j.val.2) = term α j
  rw [hσ]
  exact Equiv.prod_comp σ (fun r => (e₀ (α r).1).val j.val.1 *
    (e₀ (α r).2).val j.val.2)

/-- The Hilbert function value does not depend on a basis of V. -/
theorem equations_finrank (full : P.Complete) :
    finrank L (P.equations G e) = finrank L (P.equations G e₀) := by
  have hf : LinearMap.range (P.evaluations G e).mulVecLin =
      LinearMap.range (P.evaluations G e₀).mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    exact le_antisymm (P.global_span_le G e₀ e full) (P.global_span_le G e e₀ full)
  have h := (P.evaluations G e).mulVecLin.finrank_range_add_finrank_ker.trans
    (P.evaluations G e₀).mulVecLin.finrank_range_add_finrank_ker.symm
  rw [hf] at h
  exact Nat.add_left_cancel h

/-- One sample of exactly s points works for every basis simultaneously. -/
theorem exists_frame (full : P.Complete) (hd : finrank L (P.equations G e₀) = P.t) :
    ∃ T : Fin P.s → G, ∀ b : Module.Basis (Fin P.h) L V,
      Submodule.span L (Set.range ((P.evaluations G b).submatrix T id).col) = ⊤ ∧
      LinearMap.ker ((P.evaluations G b).submatrix T id).mulVecLin = P.equations G b ∧
      finrank L (P.equations G b) = P.t := by
  obtain ⟨T,_,hs⟩ := finite_row_frame (P.evaluations G e₀) hd
  refine ⟨T, fun b => ?_⟩
  let B := (P.evaluations G b).submatrix T id
  have hb : Submodule.span L (Set.range B.col) = ⊤ :=
    top_unique (hs ▸ P.evaluations_span T b e₀ full)
  have hb' := (P.equations_finrank G e₀ b full).trans hd
  refine ⟨hb,Eq.symm ?_,hb'⟩
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    exact funext fun i => congrFun (show P.evaluations G b *ᵥ v = 0 from hv) (T i)
  · have hr := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.range_mulVecLin, hb, finrank_top] at hr
    have hn : finrank L (LinearMap.ker B.mulVecLin) = P.t := by simpa using hr
    exact hn.le.trans hb'.ge

/-- The code is obtained from an actual spanning graph frame by one
simultaneous invertible change of basis. -/
def IsGraphCode (c : Fin P.size → L) : Prop :=
  ∃ (T : Fin P.s → G) (M : Matrix (Fin P.h) (Fin P.h) L),
    Submodule.span L (Set.range ((P.evaluations G e₀).submatrix T id).col) = ⊤ ∧
    P.admissible (P.anchors T e₀) M ∧ c = P.orbitCode (P.anchors T e₀) M

theorem IsGraphCode.ne_zero {c : Fin P.size → L} (hc : P.IsGraphCode G e₀ c) : c ≠ 0 := by
  obtain ⟨T,M,_,hm,rfl⟩ := hc
  exact hm.2

section Ultra

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {V : Submodule (Ultrafield u F) (X → Ultrafield u F)}
  (e₀ : Module.Basis (Fin P.h) (Ultrafield u F) V)

/-- The graph height scale is selected before the later samples and
requires only one dimension computation in the original coordinates. -/
theorem minimizing_code (full : P.Complete)
    (hd : finrank (Ultrafield u F) (P.equations G e₀) = P.t) :
    ∃ c : Fin P.size → Ultrafield u F, P.IsGraphCode G e₀ c ∧
      ∀ (x : Fin J → Ultrafield u F) (z : ∀ i, Fin J → F i),
        (∀ j, Ultrafield.mk (fun i => z i j) = x j) → P.Sample x G V →
        ∀ᶠ i in u, chartValue P.polynomials (z i) ≠ 0 ∧
          ht (P.realized c i) ≤ ht (chartValue P.polynomials (z i)) := by
  obtain ⟨T,hT⟩ := P.exists_frame G e₀ full hd
  obtain ⟨M,hM,h⟩ := P.minimizing_scale T e₀
    (fun b => P.minors_ne_of_span _ (hT b).1) (fun b => (hT b).2.2.ge)
  exact ⟨_,⟨T,M,(hT e₀).1,hM,rfl⟩,h⟩

theorem minimizing_lower_code (p : Rates) (Q : GraphPattern p.J)
    (e₀ : Module.Basis (Fin Q.h) (Ultrafield u F) V)
    (hr : Q.degree ≤ p.r) (full : Q.Complete)
    (hd : finrank (Ultrafield u F) (Q.equations G e₀) = Q.t) :
    ∃ c : Fin Q.size → Ultrafield u F, Q.IsGraphCode G e₀ c ∧
      let H := fun i => 1 + ht (Q.realized c i)
      ∀ᶠ E : ℝ in atTop, ∀ (x : Fin p.J → Ultrafield u F) (z : ∀ i, Fin p.J → F i),
        (∀ j, Ultrafield.mk (fun i => z i j) = x j) → Q.Sample x G V →
        ∀ᶠ i in u, Lower p (H i) E (fun j => ![z i j,1]) := by
  obtain ⟨T,hT⟩ := Q.exists_frame G e₀ full hd
  obtain ⟨M,hM,h⟩ := minimizing_lower p Q hr full T e₀ (hT e₀).1 (fun b => (hT b).2.2.ge)
  exact ⟨_,⟨T,M,(hT e₀).1,hM,rfl⟩,h⟩

end Ultra

end GraphPattern
end
end MSPN

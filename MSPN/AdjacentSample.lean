import MSPN.AdjacentPlan

/-!
# Producing the adjacent-system sample

Choose wedge tests first. Their Cramer columns determine a single basis
of the multiplier space. Only then choose the graph rows and word order,
so that their pivot is nonzero in that particular basis.
-/

namespace MSPN
open Matrix Module
open scoped Classical
noncomputable section
variable {K X : Type} [Field K] {U W V : Submodule K (X → K)}
  {a b h n R : ℕ}

namespace AdjacentPlan
variable (D : AdjacentPlan a b h R)
  (u : Module.Basis (Fin a) K U) (w : Module.Basis (Fin b) K W)
  {G : Set (X × X)} (Y : Fin D.q → X) (T : Fin D.s → G)

/-- The unscaled wedge does not depend on the subsequently chosen graph rows. -/
theorem wedge_eq :
    D.pattern.wedge (D.values u w Y T) =
    (AdjacentWedge.allRows u w D.col).submatrix
      (fun i => (Y i,D.first i,D.second i)) id := by
  ext i c
  simp only [GraphPattern.wedge, values, of_apply, D.small, D.large,
    Pi.one_apply, one_mul]
  rfl

/-- The Cramer basis, recovered before the choice of the graph pivot. -/
theorem recover_basis (hU : GeneratesAtPoints U) (hL : MultiplierExtension U W V)
    (hd : finrank K V = h)
    (hp : (D.pattern.wedge (D.values u w Y T)).toCols₁.det ≠ 0) :
    ∃ e : Module.Basis (Fin h) K V, ∀ (x : X) (l : Fin a) (i : Fin h),
      (∑ k, D.pattern.multipliers (D.values u w Y T) (D.col (l,k)) i * (w k).val x) =
      (u l).val x * (e i).val x := by
  let P := D.pattern
  let v := D.values u w Y T
  have he := P.kernel_eq u w v (fun j => ⟨Y j,1,1,D.small u w Y T 1 1 1 j,
    D.large u w Y T 1 1 1 j⟩) hp hU hL hd
  rw [← fromCols_toCols (P.wedge v)] at he
  let H := (P.coeffs u w).ofSubmodules _ _ he
  let B := (cramerBasis (P.wedge v).toCols₁ (P.wedge v).toCols₂ hp).map H.symm
  have hB (i : Fin h) : P.coeffs u w (B i).val = (P.multipliers v).col i := by
    change (H (B i)).val = _
    unfold B
    rw [Module.Basis.map_apply, H.apply_symm_apply, cramerBasis_apply]
    rfl
  refine ⟨B.map (multiplicationEquiv hU hL).symm, fun x l i => ?_⟩
  have h := P.contract_eval u w (B i).val l x (fun k => (w k).val x) 1 (by simp)
  rw [hB, one_mul, recovered_section_eval hU hL, mul_comm] at h
  exact h

theorem rows_pivot (e : Module.Basis (Fin h) K V)
    (he : ∀ (x : X) (l : Fin a) (i : Fin h),
      (∑ k, D.pattern.multipliers (D.values u w Y T) (D.col (l,k)) i * (w k).val x) =
      (u l).val x * (e i).val x)
    (ht : D.Tests u T)
    (hr : ((D.pattern.evaluations G e).submatrix T id).toCols₁.det ≠ 0) :
    (D.pattern.rows (D.values u w Y T)).toCols₁.det ≠ 0 := by
  let c := fun j side => (u (D.test j side)).val (endpoint (T j) side)
  let v := fun j => (c j false * c j true)^R
  have hpoint (j : Fin D.s) (side : Bool) (i : Fin h) :
      D.pattern.point (D.values u w Y T) j side i = c j side * (e i).val (endpoint (T j) side) := by
    simp only [GraphPattern.point,values,D.target,Pi.one_apply, one_mul]
    exact he _ _ _
  let M := ((D.pattern.evaluations G e).submatrix T id).toCols₁
  have hM : (D.pattern.rows (D.values u w Y T)).toCols₁ =
      Matrix.of fun j i => v j * M j i := by
    ext j i
    change (∏ r, D.pattern.point (D.values u w Y T) j false (D.word (.inl i) r).1 *
      D.pattern.point (D.values u w Y T) j true (D.word (.inl i) r).2) = (c j false * c j true)^R * M j i
    simp_rw [hpoint]
    rw [show (c j false * c j true)^R = ∏ _ : Fin R, c j false * c j true by simp]
    change _ = _ * ∏ r, (e (D.word (.inl i) r).1).val (T j).val.1 *
      (e (D.word (.inl i) r).2).val (T j).val.2
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => mul_mul_mul_comm _ _ _ _
  rw [hM,Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ =>
    pow_ne_zero _ (mul_ne_zero (ht j false) (ht j true))) hr

end AdjacentPlan

/-- A freely chosen pair of bases suffices. The two lists of nodes and
all discrete test indices are selected here, with no genericity assumptions. -/
theorem exists_adjacent_plan
    (u : Module.Basis (Fin a) K U) (w : Module.Basis (Fin b) K W)
    (hU : GeneratesAtPoints U) (_hV : GeneratesAtPoints V)
    (hL : MultiplierExtension U W V) (hd : finrank K V = n+1)
    (G : Set (X × X)) (R : ℕ) :
    ∃ (D : AdjacentPlan a b (n+1) R) (Y : Fin D.q → X) (T : Fin D.s → G),
      D.Good u w Y T ∧ ∀ e : Module.Basis (Fin (n+1)) K V,
        finrank K (D.pattern.equations G e) = D.t := by
  obtain ⟨q,col,r,hp⟩ := AdjacentWedge.choose_rows u w hU hL hd
  let Y := fun i => (r i).1
  let f := fun i => (r i).2.1
  let g := fun i => (r i).2.2
  let I := Fin R → Fin (n+1) × Fin (n+1)
  let D₀ : AdjacentPlan a b (n+1) R :=
    ⟨q,0,Fintype.card I,col,f,g,fun i => Fin.elim0 i,
      Fintype.equivOfCardEq (by simp [I])⟩
  let T₀ : Fin D₀.s → G := Fin.elim0
  have hp₀ : (D₀.pattern.wedge (D₀.values u w Y T₀)).toCols₁.det ≠ 0 := by
    rw [D₀.wedge_eq]
    exact hp
  obtain ⟨e,he⟩ := D₀.recover_basis u w Y T₀ hU hL hd hp₀
  obtain ⟨s,t,word,T,hk,hr⟩ := exists_pivot_words e G R
  choose test ht using fun (j : Fin s) (side : Bool) =>
    exists_eval_ne_zero u hU (AdjacentPlan.endpoint (T j) side)
  let D : AdjacentPlan a b (n+1) R := ⟨q,s,t,col,f,g,test,word⟩
  have hM : D.pattern.wedge (D.values u w Y T) = D₀.pattern.wedge (D₀.values u w Y T₀) := by
    rw [D.wedge_eq,D₀.wedge_eq]
  have hMult : D.pattern.multipliers (D.values u w Y T) =
      D₀.pattern.multipliers (D₀.values u w Y T₀) := by
    unfold GraphPattern.multipliers
    rw [hM]
  refine ⟨D,Y,T,⟨by rw [hM]; exact hp₀,ht,D.rows_pivot u w Y T e ?_ ht hr⟩,?_⟩
  · rw [hMult]
    exact he
  · exact fun e' => (D.pattern.equations_finrank G e e' D.complete).trans hk

theorem exists_adjacent_sample [Nonempty X] [Module.Finite K U] [Module.Finite K W]
    [Module.Finite K V] (hU : GeneratesAtPoints U) (hV : GeneratesAtPoints V)
    (hL : MultiplierExtension U W V) (G : Set (X × X)) (R : ℕ) :
    ∃ (J : ℕ) (P : GraphPattern J) (B : Module.Basis (Fin P.h) K V),
      P.R = R ∧ P.Complete ∧ finrank K (P.equations G B) = P.t ∧
      ∃ (v : Fin J → K) (S : P.Sample v G V), S.U = U ∧ S.W = W := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v,hv⟩ := hV x
  have : Nontrivial V := ⟨v,0,fun hv0 => hv (by rw [hv0];rfl)⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Module.finrank_pos (R := K) (M := V)).ne'
  let u := Module.finBasis K U
  let w := Module.finBasis K W
  obtain ⟨D,Y,T,hD,hk⟩ := exists_adjacent_plan u w hU hV hL hn G R
  let B := Module.finBasisOfFinrankEq K V hn
  exact ⟨D.J,D.pattern,B,rfl,D.complete,hk B,D.values u w Y T,
    hD.sample hU hV hL hn,rfl,rfl⟩

end
end MSPN

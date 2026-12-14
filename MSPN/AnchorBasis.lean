import MSPN.AdjacentWedge
import MSPN.Grid

/-!
# Normalized bases from projective frames

Independent evaluation columns supply the anchors. The Cramer minors
are sections, so one additional point can avoid all their zero sets.
Dividing by their values there normalizes every coordinate at once.
-/

namespace MSPN
open Matrix Module Set
open scoped Classical
noncomputable section

variable {K X : Type} [Field K] {a : ℕ} {U : Submodule K (X → K)}
  (u : Module.Basis (Fin a) K U)

theorem replacement_section (x : Fin a → X) (i : Fin a) :
    ∃ s : U, ∀ z, s.val z = replacementDet (fun y j => (u j).val y) x i z := by
  let M := Matrix.of fun r j => (u r).val (x j)
  refine ⟨∑ j, M.adjugate i j • u j, fun z => ?_⟩
  change _ = M.cramer (fun j => (u j).val z) i
  rw [Matrix.cramer_eq_adjugate_mulVec]
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct]

theorem replacement_at_anchor (v : X → Fin a → K) (x : Fin a → X) (i j : Fin a) :
    replacementDet v x i (x j) =
      if j = i then (Matrix.of fun r k => v (x k) r).det else 0 := by
  let M := Matrix.of fun r k => v (x k) r
  change M.cramer (v (x j)) i = _
  rw [Matrix.cramer_row_self M (v (x j)) j (fun _ => rfl),Pi.single_apply]
  by_cases h : i = j <;> simp [M,h,eq_comm]

theorem exists_anchor_basis (x : Fin a → X) (star : X)
    (hx : (Matrix.of fun i j => (u i).val (x j)).det ≠ 0)
    (hs : ∀ i, replacementDet (fun z j => (u j).val z) x i star ≠ 0) :
    ∃ u' : Module.Basis (Fin a) K U, ∀ (i : Fin a) (z : X),
      (u' i).val z = replacementDet (fun y j => (u j).val y) x i z /
        replacementDet (fun y j => (u j).val y) x i star := by
  let V := fun z j => (u j).val z
  let _ : Module.Finite K U := Module.Finite.of_basis u
  choose t ht using replacement_section u x
  let b := fun i => (replacementDet V x i star)⁻¹ • t i
  have hb (i : Fin a) (z : X) : (b i).val z =
      replacementDet V x i z / replacementDet V x i star := by
    change (replacementDet V x i star)⁻¹ * (t i).val z = _
    rw [ht,div_eq_mul_inv,mul_comm]
  have hi : LinearIndependent K b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have he := congrArg (fun t : U => t.val (x i)) hc
    simp only [Submodule.coe_sum, Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul,
      hb,replacement_at_anchor,ite_div,zero_div,mul_ite,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,Submodule.coe_zero,Pi.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_right (div_ne_zero hx (hs i))
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' b hi
    (Module.finrank_eq_card_basis u).symm, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact hb

/-- Any set which separates sections contains a full evaluation frame. -/
theorem exists_anchors_on {M : Set X} (hM : ∀ s : U, (∀ x ∈ M, s.val x = 0) → s = 0) :
    ∃ x : Fin a → X, (∀ i, x i ∈ M) ∧ (Matrix.of fun i j => (u i).val (x j)).det ≠ 0 := by
  let _ : Module.Finite K U := Module.Finite.of_basis u
  let f : M → Module.Dual K U := fun x => (LinearMap.proj x.val).comp U.subtype
  let W := Submodule.span K (Set.range f)
  have hk : W.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro s hs
    rw [Submodule.mem_bot]
    change s ∈ ((Submodule.span K (Set.range f)).dualCoannihilator : Set U) at hs
    rw [Submodule.coe_dualCoannihilator_span] at hs
    exact hM s (fun x hx => hs _ (Set.mem_range_self (⟨x,hx⟩ : M)))
  have hd : finrank K W = a := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [hk,Module.finrank_eq_card_basis u] at h
    simpa using h
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range f)
  unfold W at hd
  rw [hd] at h
  obtain ⟨v,hv,_,hi⟩ := h
  choose x hx using hv
  have he : v = fun j => f (x j) := funext fun j => (hx j).symm
  rw [he] at hi
  refine ⟨fun j => (x j).val, fun j => (x j).property, ?_⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  let e := (u.constr (M' := K) K).symm
  exact hi.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

variable [TopologicalSpace X] [IrreducibleSpace X]

theorem exists_good_anchors_on {M : Set X} (hM : Dense M)
    (ho : ∀ s : U, IsOpen {z | s.val z ≠ 0}) :
    ∃ (x : Fin a → X) (star : X), (∀ i, x i ∈ M) ∧ star ∈ M ∧
      (Matrix.of fun i j => (u i).val (x j)).det ≠ 0 ∧
      ∀ i, replacementDet (fun z j => (u j).val z) x i star ≠ 0 := by
  have hsep (s : U) (hs : ∀ x ∈ M, s.val x = 0) : s = 0 := by
    apply Subtype.ext
    funext z
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := hM.exists_mem_open (ho s) ⟨z,hn⟩
    exact hy' (hs y hy)
  obtain ⟨x,hx,hdet⟩ := exists_anchors_on u hsep
  choose t ht using replacement_section u x
  have hn (i : Fin a) : {z | (t i).val z ≠ 0}.Nonempty := by
    refine ⟨x i,?_⟩
    change (t i).val (x i) ≠ 0
    rw [ht,replacement_at_anchor,ite_eq_left rfl]
    exact hdet
  obtain ⟨star,hstar,hs⟩ := simultaneous_avoidance (Y := fun _ : Fin a => X) hM
    (fun _ => id) (fun _ => continuous_id) (fun _ => denseRange_id)
    (fun i => {z | (t i).val z ≠ 0}) (fun i => ho _) hn
  exact ⟨x,star,hx,hstar,hdet,fun i => by rw [← ht]; exact hs i⟩

theorem exists_good_anchors (ho : ∀ s : U, IsOpen {z | s.val z ≠ 0}) :
    ∃ (x : Fin a → X) (star : X), (Matrix.of fun i j => (u i).val (x j)).det ≠ 0 ∧
      ∀ i, replacementDet (fun z j => (u j).val z) x i star ≠ 0 := by
  obtain ⟨x,star,_,_,hx,hs⟩ := exists_good_anchors_on u dense_univ ho
  exact ⟨x,star,hx,hs⟩

end
end MSPN

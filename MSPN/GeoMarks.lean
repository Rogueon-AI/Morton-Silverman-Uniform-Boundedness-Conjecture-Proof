import MSPN.PairRecovery

/-!
# Recovering the marked tuples in the changed coordinates

The condition that every projected mark belongs to the raw lift follows
from the regular multiplier system and density of the source of the graph.
-/
namespace MSPN
open MvPolynomial Projectivization Set
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {E : PairLift C} {L : Normalized C c}

namespace PairLift

private theorem eval_reg {K A ι : Type} [Field K] (B : Subalgebra K (A → K))
    (v : A → ι → K) (hv : ∀ j, (fun x => v x j) ∈ B) (p : MvPolynomial ι K) :
    (fun x => eval (v x) p) ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact B.algebraMap_mem a
  | add _ _ h h' =>
    simp only [map_add]
    exact B.add_mem h h'
  | mul_X _ i h =>
    simp only [map_mul,eval_X]
    exact B.mul_mem h (hv i)

/-- A local nonzero multiplier makes the homogeneous equation regular
on the mark space. It vanishes there by density of the graph source. -/
theorem project_mem (E : PairLift C) (x : E.P.X) : E.P.project x ∈ E.L.X := by
  let v := fun (y : E.P.X) i => (E.P.v i).val y
  have hv (y : E.P.X) : v y ≠ 0 :=
    Function.ne_iff.mpr (exists_eval_ne_zero E.P.v E.P.hV y)
  obtain ⟨u,hu⟩ := E.P.hU x
  let w := fun y => u.val y • v y
  have hw (i : Fin (E.q+1)) : (fun y => w y i) ∈ E.P.A := by
    have e : (fun y => w y i) = (E.P.v i).val * u.val := funext fun y => mul_comm _ _
    rw [e]
    exact E.P.AW ⟨_,(E.P.hL _).mp (E.P.v i).property u⟩
  apply (E.L.forms.he (v x) (hv x)).mpr
  intro j
  let f := fun y => eval (w y) (E.L.forms.J j)
  have ho := E.P.regA f (eval_reg E.P.A w hw _)
  have eq (y : E.P.X) : f y = u.val y ^ E.L.forms.b j * eval (v y) (E.L.forms.J j) :=
    eval_homogeneous_smul (E.L.forms.hJ j) (v y) (u.val y)
  by_contra hx
  have hn : {y | f y ≠ 0}.Nonempty := ⟨x,by
    change f x ≠ 0
    rw [eq]
    exact mul_ne_zero (pow_ne_zero _ hu) hx⟩
  obtain ⟨z,hz⟩ := (E.P.dom false).exists_mem_open ho hn
  let y := z.val.1
  have hy : E.P.project y ∈ E.L.X := by
    rw [← E.dense]
    exact subset_closure ⟨z,rfl⟩
  have h0 := (E.L.forms.he (v y) (hv y)).mp hy j
  apply (show f y ≠ 0 from hz)
  rw [eq,h0,mul_zero]

/-- One coordinate change, valid on the entire embedded lift, and its
restriction to the marked points in the normalized model. -/
structure GeoMarks (E : PairLift C) (L : Normalized C c) where
  dim : E.q = L.q
  T : (Fin (E.q+1) → LimitField s) ≃ₗ[LimitField s] (Fin (L.q+1) → LimitField s)
  F : Pt (LimitField s) E.q ≃ₜ Pt (LimitField s) L.q
  linear : ∀ x, F x = Projectivization.map T.toLinearMap T.injective x
  image : F '' E.L.X = L.X
  over : ∀ x, L.ν (F x) = E.L.ν x
  comm : Function.Semiconj F E.L.g L.g
  t : E.P.X → L.T
  mark : ∀ x, (t x).val = F (E.P.project x)

theorem geoMarks_of_change (h : E.Changed c L)
    (ho : ∀ x, E.P.project x ∈ E.L.X)
    (hm : ∀ x, E.L.ν (E.P.project x) ∈ marksOf s) :
    Nonempty (GeoMarks E L) := by
  obtain ⟨T,H,A,rfl⟩ := h
  let F := projectivity T
  have ht (x : E.P.X) : F (E.P.project x) ∈ ((E.L.change T H).withField c A).T := by
    refine ⟨Set.mem_image_of_mem F (ho x),?_⟩
    change E.L.ν (F.symm (F _)) ∈ marksOf s
    rw [F.symm_apply_apply]
    exact hm x
  refine ⟨⟨rfl,T,F,fun _ => rfl,rfl,?_,?_,fun x => ⟨_,ht x⟩,fun _ => rfl⟩⟩
  · intro x
    change E.L.ν (F.symm (F x)) = _
    rw [F.symm_apply_apply]
  · intro x
    change F (E.L.g x) = F (E.L.g (F.symm (F x)))
    rw [F.symm_apply_apply]

theorem geoMarks (h : E.IdealChange c L)
    (hm : ∀ x, E.L.ν (E.P.project x) ∈ marksOf s) :
    Nonempty (GeoMarks E L) :=
  geoMarks_of_change h.1 E.project_mem hm

namespace GeoMarks
variable (A : GeoMarks E L)

theorem iterate (m : ℕ) (x : E.P.X) :
    L.g^[m] (A.t x).val = A.F (E.L.g^[m] (E.P.project x)) := by
  rw [A.mark]
  exact (A.comm.iterate_right m _).symm

theorem project (x : E.P.X) : L.ν (A.t x).val = E.L.ν (E.P.project x) := by
  rw [A.mark,A.over]

theorem graph (z : E.P.G) : L.g (A.t z.val.1).val = (A.t z.val.2).val := by
  rw [A.mark,A.mark,← A.comm _,E.graph z]

theorem tuples {n : ℕ} (z : Fin n → E.P.X) (m : ℕ) :
    ∃ t : Fin n → L.T, (∀ i, (t i).val = A.F (E.P.project (z i))) ∧
      ∀ i, L.g^[m] (t i).val = A.F (E.L.g^[m] (E.P.project (z i))) :=
  ⟨A.t ∘ z,fun i => A.mark (z i),fun i => A.iterate m (z i)⟩

theorem orbit (m : ℕ) (x : E.P.X) :
    L.ν (L.g^[m] (A.t x).val) = C.g^[C.period*m] (E.L.ν (E.P.project x)) := by
  rw [Function.iterate_mul]
  induction m with
  | zero => exact A.project x
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      L.comm _ (L.presentation.stable.iterate m (A.t x).property.1),ih]

theorem dense : closure (Set.range fun x => (A.t x).val) = L.X := by
  rw [← A.image]
  refine le_antisymm ?_ ?_
  · refine closure_minimal ?_ (A.F.isClosedMap _ E.L.closed)
    rintro _ ⟨x,rfl⟩
    exact ⟨_,E.project_mem x,(A.mark x).symm⟩
  · rw [← E.dense,A.F.image_closure,← Set.range_comp]
    apply closure_mono
    rintro _ ⟨z,rfl⟩
    exact ⟨z.val.1,A.mark _⟩

end GeoMarks
end PairLift
end
end MSPN

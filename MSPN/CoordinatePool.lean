import MSPN.FilterCharts
import MSPN.RatioChart

/-! # Bounded generators from graph coordinates and marked points -/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry Projectivization
open scoped Classical
noncomputable section

theorem ratio_bound_total {K : Type} [Field K] [NumberField K]
    {k : ℕ} (v : Fin k → K) {X : ℝ} (h : ht v ≤ X) (a b : Fin k) :
    RatioBound X (v a / v b) := by
  by_cases hb : v b = 0
  · rw [hb,div_zero]
    refine ⟨2,![0,1],0,1,one_ne_zero,?_,?_⟩
    · exact (zero_div (1 : K)).symm
    · rw [ht,← Height.logHeight₁_eq_logHeight,Height.logHeight₁_zero,zero_div]
      exact (ht_nonneg _).trans h
  · exact ⟨_,v,a,b,hb,rfl,h⟩

theorem code_ratio_bound {I : Type} {F : I → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] {k : ℕ} {u : Ultrafilter I}
    {H : I → ℝ} (v : ∀ i, Fin k → F i) (h : ∀ᶠ i in u, ht (v i) ≤ H i)
    (z : Ultrafield u F) (hz : z ∈ codeRatios u v) :
    ∀ᶠ i in u, RatioBound (H i) (Ultrafield.rep z i) := by
  obtain ⟨⟨a,b⟩,he⟩ := hz
  filter_upwards [h,Ultrafield.mk_eq_iff.mp he] with i hi hz
  rw [← hz]
  exact ratio_bound_total _ hi _ _

namespace Normalized
open Valuative
variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} (L : Normalized C c) {Z : Type} (l : Ultrafilter Z)

theorem mark_height {R : ℝ} (hb : L.Bounded R) (x : L.T) :
    ∀ᶠ i in limitFilter, ht (codeAt x.val.rep i) ≤ R * scaleOf c i := by
  let v := codeAt x.val.rep
  have hv : uvec limitFilter v = x.val.rep := funext fun _ => Ultrafield.mk_rep _
  have hn : uvec limitFilter v ≠ 0 := hv ▸ x.val.rep_nonzero
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have nz : ∀ᶠ i in limitFilter, v i ≠ 0 :=
    (Ultrafield.mk_ne_zero.mp hj).mono fun _ h => Function.ne_iff.mpr ⟨j,h⟩
  let y := fun i => if h : v i ≠ 0 then Projectivization.mk (s i).K (v i) h
    else Projectivization.mk (s i).K (fun _ : Fin (L.q+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)
  have hy : upoint limitFilter y = x.val := by
    refine (upoint_of_lifts limitFilter hn ?_).trans (Eq.trans ?_ x.val.mk_rep)
    · exact nz.mono fun i h => ⟨h,dite_eq_left h⟩
    · exact (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,(one_smul _ _).trans hv.symm⟩
  filter_upwards [hb y (hy.symm ▸ x.property),nz] with i hi hne
  have he : y i = Projectivization.mk _ _ hne := dite_eq_left hne
  rw [he,normalizedProjectiveHeight,Projectivization.logHeight_mk] at hi
  rw [ht,NumberField.totalWeight_eq_finrank]
  exact hi

/-- The parameter code and every family of marked points have a common
ratio-height bound. Iterates are allowed because the marks are forward invariant. -/
def pool : Set (Ultrafield (along l limitFilter) (fun i : Z × ℕ => (s i.2).K)) :=
  codeRatios (along l limitFilter) (fun i => codeAt c i.2) ∪
    ⋃ x : Z → L.T, codeRatios (along l limitFilter) (fun i => codeAt (x i.1).val.rep i.2)

theorem pool_bound {R : ℝ} (hR : 1 ≤ R) (hb : L.Bounded R)
    (z : Ultrafield (along l limitFilter) (fun i : Z × ℕ => (s i.2).K)) (hz : z ∈ L.pool l) :
    ∀ᶠ (i : Z × ℕ) in along l limitFilter,
      RatioBound (R * scaleOf c i.2) (Ultrafield.rep z i) := by
  rcases hz with hz | hz
  · refine code_ratio_bound _ ?_ z hz
    apply Eventually.of_forall
    intro i
    exact (show ht (codeAt c i.2) ≤ scaleOf c i.2 from le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans (scaleOf_ge c i.2)) hR)
  · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hz
    refine code_ratio_bound _ ?_ z hx
    exact along_iff.mpr (Eventually.of_forall fun t => L.mark_height hb (x t))

private theorem mem_family_ratios {a : ℕ} (v : Z → Fin a → LimitField s) (i j : Fin a) :
    Ultrafield.mk (u := along l limitFilter) (F := fun t : Z × ℕ => (s t.2).K)
      (fun t => Ultrafield.rep (v t.1 i / v t.1 j) t.2) ∈
      codeRatios (along l limitFilter) (fun t => codeAt (v t.1) t.2) := by
  refine ⟨(i,j),Ultrafield.mk_eq_mk.mpr (along_iff.mpr ?_)⟩
  apply Eventually.of_forall
  intro x
  refine (Ultrafield.mk_eq_iff (x := Ultrafield.rep (v x i) / Ultrafield.rep (v x j))
    (y := v x i / v x j)).mp ?_
  exact (Ultrafield.mk_div (Ultrafield.rep (v x i)) (Ultrafield.rep (v x j))).trans
    (by rw [Ultrafield.mk_rep,Ultrafield.mk_rep])

theorem pool_code (i j : Fin k) :
    Ultrafield.mk (u := along l limitFilter) (F := fun t : Z × ℕ => (s t.2).K)
      (fun t => Ultrafield.rep (c i / c j) t.2) ∈ L.pool l :=
  Or.inl (mem_family_ratios l (fun _ => c) i j)

theorem pool_point (x : Z → L.T) (i j : Fin (L.q+1)) :
    Ultrafield.mk (u := along l limitFilter) (F := fun t : Z × ℕ => (s t.2).K)
      (fun t => Ultrafield.rep ((x t.1).val.rep i / (x t.1).val.rep j) t.2) ∈ L.pool l :=
  Or.inr (Set.mem_iUnion.mpr ⟨x,mem_family_ratios l (fun z => (x z).val.rep) i j⟩)

theorem pool_iterate (x : Z → L.T) (m : ℕ) (i j : Fin (L.q+1)) :
    Ultrafield.mk (u := along l limitFilter) (F := fun t : Z × ℕ => (s t.2).K)
      (fun t => Ultrafield.rep ((L.g^[m] (x t.1).val).rep i /
        (L.g^[m] (x t.1).val).rep j) t.2) ∈ L.pool l :=
  L.pool_point l (fun z => ⟨_,L.marks.2.2.iterate m (x z).property⟩) i j

end Normalized
end
end MSPN

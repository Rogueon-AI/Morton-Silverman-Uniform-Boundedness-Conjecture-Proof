import MSPN.LiveMarks
import MSPN.ProjectiveClosed

/-! # Density of a restricted projective basis via section ratios -/
namespace MSPN.BirationalSystems
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open MSPN.SectionGluing
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y Z : Scheme.{0}} {f : Y ⟶ X}
open Projectivization MvPolynomial
attribute [local instance] projectiveZariski
namespace Invariant
variable {π : X ⟶ Sp K} {H : X.Line} (V : Invariant π H) (R : ResolutionChart π H)

variable {q : ℕ} (v : Basis (Fin (q+1)) K (restriction V.p π V.over H))

theorem at_nonzero (t : V.T) : (fun i => (v i).val t) ≠ 0 := by
  have hg : GeneratesAtPoints (restriction V.p π V.over H) := by
    intro i
    obtain ⟨r,hr,h⟩ := V.free (V.p i).support
    exact ⟨⟨_,r,hr,rfl⟩,(h.map (V.p i).evalOs).ne_zero⟩
  exact Function.ne_iff.mpr (exists_eval_ne_zero v hg t)

abbrev imagePoint (t : V.T) : Pt K q :=
  Projectivization.mk _ _ (V.at_nonzero v t)

private theorem eval_mem {J : Type} (A : Subalgebra K (J → K)) (w : J → Fin (q+1) → K)
    (hw : ∀ j, (fun x => w x j) ∈ A) (p : MvPolynomial (Fin (q+1)) K) :
    (fun x => eval (w x) p) ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact A.algebraMap_mem a
  | add _ _ h h' => simp only [eval_add]; exact A.add_mem h h'
  | mul_X _ i h => simp only [eval_mul,eval_X]; exact A.mul_mem h (hw i)

theorem same_closure (z : I → V.T) (hd : DenseRange fun i => (V.p (z i)).support) :
    closure (Set.range (V.imagePoint v ∘ z)) = closure (Set.range (V.imagePoint v)) := by
  refine le_antisymm (closure_mono (Set.range_comp_subset_range _ _))
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨t,rfl⟩
  let S := closure (Set.range (V.imagePoint v ∘ z))
  obtain ⟨P,hP⟩ := projective_closed_affine (W := S) isClosed_closure
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (V.at_nonzero v t)
  let J := {x : V.T // (v k).val x ≠ 0}
  let p (x : J) := V.p x.val
  have rat (x : J) : (π.pt (p x)).toRingHom = RingHom.id K := V.over x.val
  let w (x : J) := ((v k).val x.val)⁻¹ • (fun i => (v i).val x.val)
  have wn (x : J) : w x ≠ 0 := smul_ne_zero (inv_ne_zero x.property) (V.at_nonzero v x.val)
  have we (x : J) : V.imagePoint v x.val = Projectivization.mk K _ (wn x) :=
    ((mk_eq_mk_iff' K _ _ (wn x) (V.at_nonzero v x.val)).mpr ⟨_,rfl⟩).symm

  have mem (i) : (fun x : J => (v i).val x.val) ∈ restriction p π rat H := by
    obtain ⟨s,hs,he⟩ := (v i).property
    exact ⟨s,hs,funext fun x => congrFun he x.val⟩
  have wm (i) : (fun x => w x i) ∈ LineSystems.algebra p π rat := by
    have h := LineSystems.ratio_mem (mem i) (mem k) (fun x => x.property)
    convert h using 1
    funext x
    simp [w,div_eq_mul_inv,mul_comm]
  let t' : J := ⟨t,hk⟩
  change V.imagePoint v t'.val ∈ S
  rw [we,hP]
  intro b hb
  obtain ⟨s,hs,he⟩ := eval_mem _ w wm b
  obtain ⟨r,hr,er⟩ := (v k).property
  have hit (x : V.T) : (V.p x).support ∈ X.unitOpen r ↔ (v k).val x ≠ 0 := by
    rw [← er,hr.mem_unitOpen]
    change _ ↔ (V.p x).evalOs (r (V.p x).support) ≠ 0
    rw [← isUnit_iff_ne_zero,isUnit_map_iff]
  have test (x : J) : (p x).support ∈ X.unitOpen s ↔ eval (w x) b ≠ 0 := by
    rw [← congrFun he x,(hs x).mem_unitOpen]
    change _ ↔ (p x).evalOs (s (p x).support) ≠ 0
    rw [← isUnit_iff_ne_zero,isUnit_map_iff]
  by_contra hn
  obtain ⟨i,hi,hi'⟩ := hd.exists_mem_open ((X.unitOpen r).isOpen.inter (X.unitOpen s).isOpen)
    ⟨_,(hit t).mpr hk,(test t').mpr hn⟩
  let x : J := ⟨z i,(hit _).mp hi⟩
  have hx : V.imagePoint v x.val ∈ S := subset_closure (Set.mem_range_self
    (f := V.imagePoint v ∘ z) i)
  rw [we,hP] at hx
  exact (test x).mp hi' (hx b hb)

end Invariant
end
end MSPN.BirationalSystems

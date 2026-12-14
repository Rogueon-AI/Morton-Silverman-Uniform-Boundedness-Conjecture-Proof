import MSPN.PairLift

/-! # The actual marked graph on an affine chart -/
namespace MSPN
open Set AdjacentPlan
open scoped Classical
noncomputable section

section
variable {Z : Type} [TopologicalSpace Z] {S W O : Set Z}

theorem closure_marked_open (h : closure S = W) (hi : IsIrreducible W)
    (ho : IsOpen O) (hne : (W ∩ O).Nonempty) : closure (S ∩ O) = W := by
  refine Subset.antisymm ((closure_mono inter_subset_left).trans h.le) ?_
  have hs : W ∩ O ⊆ closure (S ∩ O) := by
    rintro x ⟨hx,hxo⟩
    apply mem_closure_iff.mpr
    intro U hu hxu
    obtain ⟨z,⟨hz,hzo⟩,hzs⟩ :=
      mem_closure_iff.mp (h.ge hx) (U ∩ O) (hu.inter ho) ⟨hxu,hxo⟩
    exact ⟨z,hz,hzs,hzo⟩
  exact (subset_closure_inter_of_isPreirreducible_of_isOpen hi.2 ho hne).trans
    (closure_minimal hs isClosed_closure)

theorem marked_graph_open (h : closure S = W) (hi : IsIrreducible W)
    (ho : IsOpen O) (hne : (W ∩ O).Nonempty)
    {f : Z → Z} (hf : Continuous f) (hp : closure (f '' W) = W) :
    closure (S ∩ (O ∩ f ⁻¹' O)) = W := by
  obtain ⟨y,hy,hyo⟩ := hne
  obtain ⟨_,hz,x,hx,rfl⟩ := mem_closure_iff.mp (hp.ge hy) O ho hyo
  exact closure_marked_open h hi (ho.inter (ho.preimage hf))
    (hi.2 _ _ ho (ho.preimage hf) ⟨y,hy,hyo⟩ ⟨x,hx,hz⟩)

theorem marked_induced_irreducible {A : Type} (p : A → Z)
    (h : closure (range p) = W) (hi : IsIrreducible W) :
    @IrreducibleSpace A (TopologicalSpace.induced p inferInstance) := by
  let _ := TopologicalSpace.induced p inferInstance
  have hir : IsIrreducible (range p) := isIrreducible_iff_closure.mp (h.symm ▸ hi)
  have : PreirreducibleSpace A := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro U V hu hv au av
    obtain ⟨S,hS,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hv
    obtain ⟨a,ha⟩ := au
    obtain ⟨b,hb⟩ := av
    obtain ⟨_,⟨c,rfl⟩,hz⟩ := hir.2 _ _ hS hT ⟨_,mem_range_self a,ha⟩ ⟨_,mem_range_self b,hb⟩
    exact ⟨c,hz⟩
  obtain ⟨_,a,_⟩ := hir.nonempty
  exact ⟨⟨a⟩⟩

structure MarkedLocus (S W O : Set Z) (f : Z → Z) : Prop where
  cl : closure S = W
  irr : IsIrreducible W
  op : IsOpen O
  ne : (W ∩ O).Nonempty
  ct : Continuous f
  dom : closure (f '' W) = W
  stable : MapsTo f S S

namespace MarkedLocus
variable {f : Z → Z}
abbrev locus (S O : Set Z) := (S ∩ O : Set Z)
def graph (S O : Set Z) (f : Z → Z) : Set (locus S O × locus S O) :=
  {z | f z.1.val = z.2.val}
abbrev src (z : graph S O f) : Z := z.val.1.val
abbrev graphTopology (S O : Set Z) (f : Z → Z) : TopologicalSpace (graph S O f) :=
  TopologicalSpace.induced src inferInstance

variable (H : MarkedLocus S W O f)
include H

theorem closure_src : closure (range (src (S := S) (O := O) (f := f))) = W := by
  have he : range (src (S := S) (O := O) (f := f)) = S ∩ (O ∩ f ⁻¹' O) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val.1.property.1,z.val.1.property.2,show f z.val.1.val ∈ O by
        rw [show f z.val.1.val = _ from z.property]
        exact z.val.2.property.2⟩
    · rintro ⟨hx,hxo,hxf⟩
      exact ⟨⟨(⟨x,hx,hxo⟩,⟨f x,H.stable hx,hxf⟩),rfl⟩,rfl⟩
  rw [he]
  exact marked_graph_open H.cl H.irr H.op H.ne H.ct H.dom

theorem closure_locus : closure (locus S O) = W :=
  closure_marked_open H.cl H.irr H.op H.ne

theorem source_irr : IrreducibleSpace (locus S O) :=
  isIrreducible_iff_irreducibleSpace.mp (isIrreducible_iff_closure.mp
    (H.closure_locus.symm ▸ H.irr))

theorem graph_irr : @IrreducibleSpace (graph S O f) (graphTopology S O f) :=
  marked_induced_irreducible _ H.closure_src H.irr

theorem endpoints (side : Bool) :
    let _ := graphTopology S O f
    Continuous (fun z : graph S O f => endpoint z side) ∧
      DenseRange (fun z : graph S O f => endpoint z side) := by
  let _ := graphTopology S O f
  let p := fun z : graph S O f => (endpoint z side).val
  have hh : Continuous p ∧ closure (range p) = W := by
    cases side with
    | false => exact ⟨continuous_induced_dom,H.closure_src⟩
    | true =>
      have he : p = f ∘ src := funext fun z => z.property.symm
      rw [he,range_comp,← closure_image_closure H.ct,H.closure_src,H.dom]
      exact ⟨H.ct.comp continuous_induced_dom,rfl⟩
  refine ⟨continuous_induced_rng.mpr hh.1,?_⟩
  intro x
  rw [closure_subtype,← range_comp]
  exact hh.2.ge (H.cl.le (subset_closure x.property.1))

end MarkedLocus
end
end
end MSPN

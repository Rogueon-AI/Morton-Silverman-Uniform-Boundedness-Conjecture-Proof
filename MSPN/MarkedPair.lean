import MSPN.MarkedRegular

/-! # Adjacent systems on a dense open of the actual marked component -/
namespace MSPN
open MvPolynomial Set Projectivization AdjacentPlan Module
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K : Type} [Field K] {N q d D : ℕ}

namespace MarkedLocus
variable {S W O : Set (Pt K N)} {f : Pt K N → Pt K N}
  (H : MarkedLocus S W O f) (hf : Presented d f)
  (i : Fin (N+1)) (hi : ∀ z : locus S O, z.val.rep i ≠ 0)

theorem endpoint_regular (hf : Presented d f)
    (side : Bool) {a : locus S O → K} (ha : a ∈ regular Subtype.val) :
    (fun z : graph S O f => a (endpoint z side)) ∈ regular src := by
  cases side
  · exact regular_comp (fun z : graph S O f => z.val.1) ha
  · exact regular_pull hf (fun z : graph S O f => z.val.2) (fun z => z.property.symm) ha

def data {U V : Submodule K (locus S O → K)}
    (u : Basis (Fin 1) K U) (v : Basis (Fin (q+1)) K V)
    (hU : GeneratesAtPoints U) (hV : GeneratesAtPoints V) (hL : MultiplierExtension U V V)
    (hu : ∀ i, (u i).val ∈ regular Subtype.val) (hv : ∀ k, (v k).val ∈ regular Subtype.val)
    (H : MarkedLocus S W O f) (hf : Presented d f)
    (i : Fin (N+1)) (hi : ∀ z : locus S O, z.val.rep i ≠ 0) :
    PairData K 1 (q+1) q where
  X := locus S O
  xi := H.source_irr
  G := graph S O f
  gt := graphTopology S O f
  gi := H.graph_irr
  cont := fun side => (H.endpoints side).1
  dom := fun side => (H.endpoints side).2
  U := U
  W := V
  V := V
  u := u
  w := v
  v := v
  i0 := 0
  j0 := 0
  hU := hU
  hV := hV
  hL := hL
  A := regular Subtype.val
  B := regular src
  AU := basis_mem u hu
  AW := basis_mem v hv
  BU := fun a side => endpoint_regular hf side (basis_mem u hu a)
  BW := fun a side => endpoint_regular hf side (basis_mem v hv a)
  regA := regular_open continuous_subtype_val i hi
  regB := by
    let _ := graphTopology S O f
    exact regular_open continuous_induced_dom i (fun z => hi z.val.1)

end MarkedLocus

namespace SpanMap
variable (T : SpanMap K q N)

theorem closure_projected {A : Type} {W : Set (Pt K N)} (hc : T.Covers W)
    (p : A → Pt K q) (h : closure (range (T.emb ∘ p)) = W) :
    closure (range p) = T.emb ⁻¹' W := by
  have hi : IsClosed W := h ▸ isClosed_closure
  apply Subset.antisymm
  · apply closure_minimal _ (hi.preimage T.continuous)
    rintro _ ⟨a,rfl⟩
    exact h.le (subset_closure (mem_range_self a))
  rw [← T.inv_image hc,← h]
  have he : T.inv '' range (T.emb ∘ p) = range p := by
    rw [← range_comp]
    exact congrArg range (funext fun a => T.inverse (p a))
  rw [← he]
  exact ContinuousOn.image_closure (h.symm ▸ T.continuous_inv hc)

end SpanMap

variable {s : ∀ i, Large N d D i} {C : Core s}

structure PairLift.Marked (E : PairLift C) : Prop where
  on_lift : ∀ x : E.P.X, E.P.project x ∈ E.L.X
  marked : ∀ x : E.P.X, E.L.ν (E.P.project x) ∈ marksOf s
  embedded : Topology.IsEmbedding (E.L.ν ∘ E.P.project)
  chart : ∃ O : Set (Pt (LimitField s) N), IsOpen O ∧ (C.W ∩ O).Nonempty ∧
    range (E.L.ν ∘ E.P.project) = (marksOf s ∩ C.W) ∩ O
  graph : ∀ x y : E.P.X, (x,y) ∈ E.P.G ↔ E.L.g (E.P.project x) = E.P.project y

open MarkedLocus

theorem Core.marked_pair (C : Core s) :
    ∃ E : PairLift C, E.Marked ∧ E.a = 1 ∧ E.b = E.q+1 ∧ E.P.W = E.P.V := by
  let K := LimitField s
  let S := marksOf s ∩ C.W
  let f := C.g^[C.period]
  obtain ⟨x,hx⟩ := C.irreducible.nonempty
  obtain ⟨i,hi⟩ : ∃ i, x.rep i ≠ 0 := Function.ne_iff.mp x.rep_nonzero
  let O := {z : Pt (LimitField s) N | z.rep i ≠ 0}
  have ho : IsOpen O := by
    have h := homogeneous_zero_closed zero_lt_one (isHomogeneous_X (LimitField s) i)
    simpa only [eval_X,compl_ofPred] using h.isOpen_compl
  have H : MarkedLocus S C.W O f :=
    ⟨C.dense,C.irreducible,ho,⟨x,hx,hi⟩,C.presented.continuous_zariski.iterate _,
      C.periodic,C.forward⟩
  let _ : IrreducibleSpace (locus S O) := H.source_irr
  let p := (Subtype.val : locus S O → Pt (LimitField s) N)
  let z := fun a : locus S O => affine i a.val
  have hz (a : locus S O) : z a ≠ 0 := affine_ne a.property.2
  have hp (a : locus S O) : p a = Projectivization.mk K _ (hz a) := affine_mk a.property.2
  obtain ⟨q,T,hT,hs⟩ := SpanMap.exists_spanMap z hz
  have hc : T.Covers C.W := by
    have h := T.covers_of_dense p z hz hp hT
    rw [show range p = locus S O from Subtype.range_val,H.closure_locus] at h
    exact h
  obtain ⟨V,v,hv⟩ := coordinate_basis _ hs
  have hv' (a : locus S O) : (fun j => (v j).val a) ≠ 0 := by
    rw [hv,Function.comp_apply]
    intro h
    exact hz a ((hT a).symm.trans ((congrArg T.A h).trans (map_zero _)))
  have hV : GeneratesAtPoints V := by
    intro a
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hv' a)
    exact ⟨v j,hj⟩
  obtain ⟨U,u,hu,hU,hL⟩ := GraphPattern.constant_basis V
  have hu' (j) : (u j).val ∈ regular p := by
    have h : (u j).val = 1 := funext fun a => hu j a
    rw [h]
    exact (regular p).one_mem
  have hw (j) : (v j).val ∈ regular p := by
    have h : (v j).val = fun a => T.B (affine i (p a)) j := funext fun a => congrFun (hv a) j
    rw [h]
    exact linear_regular i (fun a => a.property.2) _ _
  let P := data u v hU hV hL hu' hw H (C.presented.iterate C.period) i (fun a => a.property.2)
  have proj (a : locus S O) : T.emb (P.project a) = p a := by
    change T.emb (Projectivization.mk K _ (hv' a)) = p a
    rw [T.emb_mk,hp]
    apply (mk_eq_mk_iff' _ _ _ _ _).mpr
    refine ⟨1,?_⟩
    rw [one_smul,hv,Function.comp_apply,hT]
  let R := max C.deg (d^C.period)
  obtain ⟨L,hX,hν,hg⟩ := T.raw (R := R) C hc (le_max_left _ _) (le_max_right _ _)
  have on_lift (a : locus S O) : P.project a ∈ L.X := by
    rw [hX,mem_preimage,proj]
    exact a.property.1.2
  have ν (a : locus S O) : L.ν (P.project a) = p a := by rw [hν,proj]
  have gr (a b : locus S O) : (a,b) ∈ P.G ↔ L.g (P.project a) = P.project b := by
    change f (p a) = p b ↔ _
    rw [← T.emb_inj.eq_iff,hg,Function.comp_apply,Function.comp_apply,proj,
      T.inverse_on hc (C.mapsTo_component a.property.1.2),proj]
  have hd : closure (range (fun r : P.G => P.project r.val.1)) = L.X := by
    rw [hX]
    apply T.closure_projected hc
    have eq : T.emb ∘ (fun r : P.G => P.project r.val.1) =
        (src (S := S) (O := O) (f := f)) := funext fun r => proj r.val.1
    rw [eq]
    exact H.closure_src
  let E : PairLift C := ⟨1,q+1,q,R,L,P,le_max_right _ _,fun r => (gr _ _).mp r.property,hd⟩
  refine ⟨E,⟨on_lift,?_,?_,?_,gr⟩,rfl,rfl,rfl⟩
  · intro a
    change L.ν (P.project a) ∈ _
    rw [ν a]
    exact (show ↥(locus S O) from a).property.1.1
  · change Topology.IsEmbedding (L.ν ∘ P.project)
    rw [show L.ν ∘ P.project = p from funext ν]
    exact Topology.IsEmbedding.subtypeVal
  · refine ⟨O,ho,H.ne,?_⟩
    change range (L.ν ∘ P.project) = _
    rw [show L.ν ∘ P.project = p from funext ν]
    exact Subtype.range_val

end
end MSPN

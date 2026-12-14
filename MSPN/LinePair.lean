import MSPN.PairData
import MSPN.LineSystems

/-!
# Interpolation data from adjacent systems on a graph

Starting with a geometric realization of the section spaces, obtain
the dimensions, tests and regularity algebras. The basis of V can be
specified so that the resulting projective coordinates are unchanged.
-/
namespace MSPN
open AlgebraicGeometry CategoryTheory Module AdjacentPlan
open scoped Classical
noncomputable section

variable {K I : Type} [Field K] {a b q : ℕ}
    {U W V : Submodule K (I → K)}

theorem LineSystems.hW (h : LineSystems U W V) : GeneratesAtPoints W := by
  intro i
  obtain ⟨u,hu⟩ := h.hU i
  obtain ⟨v,hv⟩ := h.hV i
  exact ⟨⟨_,(h.hL v.val).mp v.property u⟩,mul_ne_zero hv hu⟩

theorem GeneratesAtPoints.finrank_pos [Nonempty I] [FiniteDimensional K U]
    (h : GeneratesAtPoints U) : 0 < finrank K U := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨k,_⟩ := exists_eval_ne_zero (Module.finBasis K U) h i
  exact Nat.zero_lt_of_lt k.isLt

namespace PairData
section

variable [TopologicalSpace I] [IrreducibleSpace I] (G : Set (I × I)) [gt : TopologicalSpace G]
    [gi : IrreducibleSpace G]
    (cont : ∀ side, Continuous (fun r : G => endpoint r side))
    (dom : ∀ side, DenseRange (fun r : G => endpoint r side))
    (h : LineSystems.GraphFramed U W V (fun r : G => endpoint r))

/-- The fixed bases and graph are retained by definition. -/
def ofLines (u : Basis (Fin a) K U) (w : Basis (Fin b) K W) (v : Basis (Fin (q+1)) K V) :
    PairData K a b q := by
  let z : I := Classical.arbitrary I
  have hs := h.framed.systems
  have H := h.algebras.choose_spec.choose_spec
  exact {
    X := I
    G := G
    gt := gt
    gi := gi
    cont := cont
    dom := dom
    U := U
    W := W
    V := V
    u := u
    w := w
    v := v
    i0 := (exists_eval_ne_zero u hs.hU z).choose
    j0 := (exists_eval_ne_zero w hs.hW z).choose
    hU := hs.hU
    hV := hs.hV
    hL := hs.hL
    A := h.algebras.choose
    B := h.algebras.choose_spec.choose
    AU := H.1
    AW := H.2.1
    BU := H.2.2.1
    BW := H.2.2.2.1
    regA := H.2.2.2.2.1
    regB := H.2.2.2.2.2 }

variable [FiniteDimensional K U] [FiniteDimensional K W]

/-- Only the basis defining the projective coordinates is prescribed. -/
def ofLinesWithBasis (v : Basis (Fin (q+1)) K V) :
    PairData K (finrank K U) (finrank K W) q :=
  ofLines G cont dom h (Module.finBasis K U) (Module.finBasis K W) v

/-- All dimensions, bases and distinguished indices can be extracted. -/
def ofFiniteLines [FiniteDimensional K V] :
    PairData K (finrank K U) (finrank K W) (finrank K V - 1) :=
  ofLinesWithBasis G cont dom h (Module.finBasisOfFinrankEq K V
    (Nat.sub_add_cancel h.framed.systems.hV.finrank_pos).symm)

end
end PairData

namespace PairData

private theorem induced_irreducible {A Z : Type} [TopologicalSpace Z] [IrreducibleSpace Z]
    {f : A → Z} (hf : DenseRange f) :
    @IrreducibleSpace A (TopologicalSpace.induced f inferInstance) := by
  let _ := TopologicalSpace.induced f inferInstance
  have : PreirreducibleSpace A := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro U V hU hV hn hm
    obtain ⟨S,hS,rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb⟩ := hm
    obtain ⟨_,hz,c,rfl⟩ := dense_iff_inter_open.mp hf _ (hS.inter hT)
      (nonempty_preirreducible_inter hS hT ⟨f a,ha⟩ ⟨f b,hb⟩)
    exact ⟨c,hz⟩
  obtain ⟨_,_,a,_⟩ := dense_iff_inter_open.mp hf _ isOpen_univ Set.univ_nonempty
  exact ⟨⟨a⟩⟩

private theorem induced_dense {A Z T : Type} [TopologicalSpace Z]
    (f : A → Z) (g : T → A) (h : DenseRange (f ∘ g)) :
    @DenseRange A (TopologicalSpace.induced f inferInstance) T g := by
  let _ := TopologicalSpace.induced f inferInstance
  apply dense_iff_inter_open.mpr
  intro U hU hn
  obtain ⟨S,hS,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨a,ha⟩ := hn
  obtain ⟨_,hz,t,rfl⟩ := dense_iff_inter_open.mp h _ hS ⟨f a,ha⟩
  exact ⟨g t,hz,Set.mem_range_self t⟩

/-- The two index types need no topologies as input. The graph points
land densely in an irreducible scheme with two dominant projections. -/
structure SchemeGraph (G : Set (I × I)) (U W V : Submodule K (I → K)) where
  S : LineSystems.Witness U W V
  unitU : (1 : I → K) ∈ SectionGluing.restriction S.p S.π S.over S.M
  unitW : (1 : I → K) ∈ SectionGluing.restriction S.p S.π S.over (S.M * S.L)
  Y : Scheme.{0}
  [irr : IrreducibleSpace Y]
  z : G → Y.pt K
  dense : DenseRange fun i => (z i).support
  g : Bool → (Y ⟶ S.X)
  dom : ∀ side, IsDominant (g side)
  comm : ∀ i side, (g side).pt (z i) = S.p (endpoint i side)

attribute [instance] SchemeGraph.irr

namespace SchemeGraph

variable {G : Set (I × I)} (H : SchemeGraph G U W V)

abbrev sourceTopology : TopologicalSpace I :=
  TopologicalSpace.induced (fun i => (H.S.p i).support) inferInstance

abbrev graphTopology : TopologicalSpace G :=
  TopologicalSpace.induced (fun i => (H.z i).support) inferInstance

theorem comm_support (side : Bool) :
    (fun i => (H.S.p i).support) ∘ (fun i : G => endpoint i side) =
      H.g side ∘ (fun i => (H.z i).support) := by
  funext i
  simp only [Function.comp_apply,← H.comm,Scheme.pt.support_pt]

theorem continuous (side : Bool) :
    @Continuous _ _ H.graphTopology H.sourceTopology (fun i : G => endpoint i side) := by
  let _ := H.graphTopology
  apply continuous_induced_rng.mpr
  rw [H.comm_support]
  exact (H.g side).continuous.comp continuous_induced_dom

theorem dominant (side : Bool) :
    @DenseRange I H.sourceTopology G (fun i => endpoint i side) := by
  apply induced_dense
  rw [H.comm_support]
  have hd : DenseRange (H.g side) := (H.dom side).denseRange
  exact hd.comp H.dense (H.g side).continuous

/-- Scheme presentations supply all the algebraic and topological
hypotheses, for any three specified bases. -/
def fixed (u : Basis (Fin a) K U) (w : Basis (Fin b) K W) (v : Basis (Fin (q+1)) K V) :
    PairData K a b q := by
  let _ := H.sourceTopology
  let _ := H.graphTopology
  let _ : IrreducibleSpace I := induced_irreducible H.S.dense
  let _ : IrreducibleSpace G := induced_irreducible H.dense
  have hf : LineSystems.GraphFramed U W V (fun r : G => endpoint r) :=
    ⟨H.S, continuous_induced_dom,H.unitU,H.unitW,H.Y,H.z,H.g,continuous_induced_dom,H.comm⟩
  exact ofLines G H.continuous H.dominant hf u w v

variable [FiniteDimensional K U] [FiniteDimensional K W]

def withBasis (v : Basis (Fin (q+1)) K V) :
    PairData K (finrank K U) (finrank K W) q :=
  H.fixed (Module.finBasis K U) (Module.finBasis K W) v

def toPairData [FiniteDimensional K V] :
    PairData K (finrank K U) (finrank K W) (finrank K V - 1) := by
  have hs : LineSystems U W V := ⟨H.S⟩
  let _ := H.sourceTopology
  let _ : IrreducibleSpace I := induced_irreducible H.S.dense
  exact H.withBasis (Module.finBasisOfFinrankEq K V (Nat.sub_add_cancel hs.hV.finrank_pos).symm)

end SchemeGraph
end PairData

end
end MSPN

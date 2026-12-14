import MSPN.AdjointPair

/-! # Restrict an invariant dense family to the chosen adjoint chart -/
namespace MSPN.BirationalSystems
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open MSPN.SectionGluing
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y Z : Scheme.{0}} {f : Y ⟶ X}

structure Invariant (π : X ⟶ Sp K) (H : X.Line) where
  [base : IsIntegral X]
  [proper : IsProper π]
  normal : ∀ x : X, IsIntegrallyClosed (X.Os x)
  ample : H.IsAmple
  free : H.GloballyGenerated
  g : X ⟶ X
  [dom : IsDominant g]
  T : Type
  p : T → X.pt K
  over : ∀ t, (π.pt (p t)).toRingHom = RingHom.id K
  dense : DenseRange fun t => (p t).support
  step : T → T
  eq : ∀ t, g.pt (p t) = p (step t)

attribute [instance] Invariant.dom

namespace Invariant
variable {π : X ⟶ Sp K} {H : X.Line} (V : Invariant π H) (R : ResolutionChart π H)

abbrev j := R.U.ι ≫ R.f
def O : Set X := j R '' (R.U.ι ⁻¹' (R.W : Set R.Y))
theorem op : IsOpen (O R) := (j R).isOpenMap _ (R.W.isOpen.preimage R.U.ι.continuous)
theorem ne : (O R).Nonempty := by
  obtain ⟨y,hy⟩ := R.inhabited
  exact Set.Nonempty.image _ ⟨⟨y,R.sub hy⟩,hy⟩

abbrev Idx := {t : V.T // (V.p t).support ∈ O R}
def point (t : V.Idx R) : R.U.toScheme.pt K :=
  (V.p t.val).lift (j R) (Set.image_subset_range _ _ t.property)

theorem point_eq (t : V.Idx R) : (j R).pt (V.point R t) = V.p t.val :=
  Scheme.pt.pt_lift ..

theorem support_eq (t : V.Idx R) : j R (V.point R t).support = (V.p t.val).support :=
  congrArg Scheme.pt.support (V.point_eq R t)

theorem point_dense : DenseRange fun t : V.Idx R => (V.p t.val).support := by
  have := V.base
  apply dense_iff_inter_open.mpr
  intro U hu hn
  obtain ⟨t,ht,ho⟩ := V.dense.exists_mem_open (hu.inter (op R))
    (nonempty_preirreducible_inter hu (op R) hn (ne R))
  exact ⟨_,ht,⟨t,ho⟩,rfl⟩

def marks : R.Marks (V.Idx R) := by
  have := V.base
  have := V.proper
  refine { normal := V.normal, generated := V.free, p := V.point R,
           inside := ?_, dense := ?_, over := ?_ }
  · intro t
    obtain ⟨z,hz,he⟩ := t.property
    have e := (j R).injective (he.trans (V.support_eq R t).symm)
    exact e ▸ (show R.U.ι z ∈ R.W from hz)
  · apply dense_of_open_comp (j R).isOpenEmbedding
    simp only [Function.comp_def,V.support_eq]
    exact V.point_dense R
  · intro t
    rw [← Category.assoc,Scheme.pt.pt_comp]
    change (π.pt ((j R).pt (V.point R t))).toRingHom = _
    rw [V.point_eq,V.over]

def edges : Set (V.Idx R × V.Idx R) := {z | V.step z.1.val = z.2.val}

theorem edge_dense :
    DenseRange fun z : V.edges R => (V.p z.val.1.val).support := by
  have := V.base
  apply dense_iff_inter_open.mpr
  intro U hu hn
  obtain ⟨a,ha⟩ := V.g.denseRange.exists_mem_open (op R) (ne R)
  have hw := nonempty_preirreducible_inter (hu.inter (op R)) ((op R).preimage V.g.continuous)
    (nonempty_preirreducible_inter hu (op R) hn (ne R)) ⟨a,ha⟩
  obtain ⟨t,⟨ht,ho⟩,hg⟩ := V.dense.exists_mem_open
    ((hu.inter (op R)).inter ((op R).preimage V.g.continuous)) hw
  have he : (V.p (V.step t)).support ∈ O R := by
    rw [← V.eq,Scheme.pt.support_pt]; exact hg
  exact ⟨_,ht,⟨(⟨t,ho⟩,⟨_,he⟩),rfl⟩,rfl⟩

def dynamics : (V.marks R).chart.Dynamics where
  g := V.g
  G := V.edges R
  eq := by
    intro z
    change V.g.pt ((j R).pt (V.point R z.val.1)) = (j R).pt (V.point R z.val.2)
    rw [V.point_eq,V.point_eq,V.eq,show V.step z.val.1.val = z.val.2.val from z.property]
  dense := by
    apply dense_of_open_comp (j R).isOpenEmbedding
    change DenseRange (fun z : V.edges R => j R (V.point R z.val.1).support)
    simp only [V.support_eq]
    exact V.edge_dense R

end Invariant
end
end MSPN.BirationalSystems

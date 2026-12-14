import MSPN.BirationalSeries

/-! # The graph on the common open and its complete adjoint systems -/
namespace MSPN.BirationalSystems
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open MSPN.SectionGluing
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y Z : Scheme.{0}} {f : Y ⟶ X}

open CategoryTheory.Limits AdjacentPlan

theorem dense_of_open_comp {A B T : Type} [TopologicalSpace A] [TopologicalSpace B]
    {j : A → B} (hj : Topology.IsOpenEmbedding j) {p : T → A}
    (hd : DenseRange (j ∘ p)) : DenseRange p := by
  apply dense_iff_inter_open.mpr
  intro U hU hn
  obtain ⟨t,a,ha,he⟩ := hd.exists_mem_open (hj.isOpenMap U hU) (hn.image j)
  exact ⟨p t,(hj.injective he) ▸ ha,Set.mem_range_self t⟩

namespace Chart
variable {L : X.Line} (C : Chart K I f L)

abbrev down (i : I) := (C.j ≫ f).pt (C.p i)

structure Dynamics where
  g : X ⟶ X
  [dom : IsDominant g]
  G : Set (I × I)
  eq : ∀ z : G, g.pt (C.down z.val.1) = C.down z.val.2
  dense : DenseRange fun z : G => (C.p z.val.1).support

attribute [instance] Dynamics.dom

namespace Dynamics
variable {C} (D : C.Dynamics) {M : Y.Line}
  (gen : ∀ z : C.Z, ∃ s : Y.Raw, M.Reg s ∧ IsUnit (s (C.j z)))
  (hU : (1 : I → K) ∈ C.space M) (hW : (1 : I → K) ∈ C.space (M * f.lineMap L))

def graph : PairData.SchemeGraph D.G (C.space M) (C.space (M * f.lineMap L)) C.V := by
  let j := C.j ≫ f
  let p := j ≫ D.g
  let A := pullback p j
  let a : A ⟶ C.Z := pullback.fst p j
  let b : A ⟶ C.Z := pullback.snd p j
  have pb : IsPullback a b p j := IsPullback.of_hasPullback p j
  have ho : IsOpenImmersion a := MorphismProperty.of_isPullback pb.flip inferInstance
  let z (t : D.G) : A.pt K :=
    ⟨pb.lift (C.p t.val.1).hom (C.p t.val.2).hom (by
      have h := congrArg Scheme.pt.hom (D.eq t)
      change ((C.p t.val.1).hom ≫ j) ≫ D.g = (C.p t.val.2).hom ≫ j at h
      rwa [Category.assoc] at h)⟩
  have ha (t : D.G) : a.pt (z t) = C.p t.val.1 := Scheme.pt.ext (pb.lift_fst ..)
  have hb (t : D.G) : b.pt (z t) = C.p t.val.2 := Scheme.pt.ext (pb.lift_snd ..)

  have hj : IsDominant j := by
    have := C.normalBase
    exact ⟨j.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have da : IsDominant a := by
    constructor
    have h : DenseRange (a ∘ fun t => (z t).support) := by
      simp only [Function.comp_def,← Scheme.pt.support_pt,ha]
      exact D.dense
    exact h.mono (Set.range_comp_subset_range _ _)
  have db : IsDominant b := by
    have hh : IsDominant (b ≫ j) := pb.w ▸ (inferInstance : IsDominant (a ≫ p))
    exact ⟨dense_of_open_comp j.isOpenEmbedding (p := b) (b ≫ j).denseRange⟩
  have hd : DenseRange fun t => (z t).support := by
    apply dense_of_open_comp a.isOpenEmbedding
    simp only [Function.comp_def,← Scheme.pt.support_pt,ha]
    exact D.dense
  have : Nonempty A := da.denseRange.nonempty
  have := isIntegral_of_isOpenImmersion a
  let S := C.witness gen
  exact {
    S := S
    unitU := S.small hU
    unitW := S.large hW
    Y := A
    z := z
    dense := hd
    g := fun side => if side then b else a
    dom := by intro side; cases side <;> assumption
    comm := by intro t side; cases side; exact ha t; exact hb t }

end Dynamics
end Chart
end
end MSPN.BirationalSystems

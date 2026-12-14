import MSPN.Slices

/-!
# Configurations with coordinates in a common open

The topology on configurations records the existence of a nonempty
open in which all coordinates can be placed simultaneously. Any choice
of one of the coordinates then gives a continuous map with dense range.
-/
namespace MSPN
open Set
open scoped Classical
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {A : Type} (family : A → Set X)

@[instance_reducible] def populationTopology : TopologicalSpace A where
  IsOpen U := U = ∅ ∨ ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ ∀ a, family a ⊆ O → a ∈ U
  isOpen_univ := .inr ⟨univ,isOpen_univ,univ_nonempty,fun a _ => mem_univ a⟩
  isOpen_inter U V hu hv := by
    rcases hu with rfl | ⟨O,ho,hO,hU⟩
    · exact .inl (empty_inter _)
    rcases hv with rfl | ⟨P,hp,hP,hV⟩
    · exact .inl (inter_empty _)
    exact .inr ⟨O ∩ P, ho.inter hp, nonempty_preirreducible_inter ho hp hO hP,
      fun a ha => ⟨hU a (ha.trans inter_subset_left), hV a (ha.trans inter_subset_right)⟩⟩
  isOpen_sUnion S hs := by
    rcases (⋃₀ S).eq_empty_or_nonempty with he | ⟨a,ha⟩
    · exact .inl he
    obtain ⟨U,hu,ha⟩ := mem_sUnion.mp ha
    obtain ⟨O,ho,hn,hU⟩ := (hs U hu).resolve_left (nonempty_iff_ne_empty.mp ⟨a,ha⟩)
    exact .inr ⟨O,ho,hn,fun x hx => mem_sUnion.mpr ⟨U,hu,hU x hx⟩⟩

theorem population_irreducible
    (meets : ∀ O : Set X, IsOpen O → O.Nonempty → ∃ a : A, family a ⊆ O) :
    @IrreducibleSpace A (populationTopology family) := by
  let _ := populationTopology family
  have : PreirreducibleSpace A := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro U V hu hv hn hm
    obtain ⟨O,ho,hO,hU⟩ := hu.resolve_left hn.ne_empty
    obtain ⟨P,hp,hP,hV⟩ := hv.resolve_left hm.ne_empty
    obtain ⟨a,ha⟩ := meets (O ∩ P) (ho.inter hp) (nonempty_preirreducible_inter ho hp hO hP)
    exact ⟨a,hU a (ha.trans inter_subset_left),hV a (ha.trans inter_subset_right)⟩
  obtain ⟨a,_⟩ := meets univ isOpen_univ univ_nonempty
  exact ⟨⟨a⟩⟩

theorem population_continuous (f : A → X) (hf : ∀ a, f a ∈ family a) :
    @Continuous _ _ (populationTopology family) _ f := by
  let _ := populationTopology family
  apply continuous_def.mpr
  intro O ho
  rcases O.eq_empty_or_nonempty with rfl | hn
  · exact isOpen_empty
  exact .inr ⟨O,ho,hn,fun a ha => ha (hf a)⟩

omit [IrreducibleSpace X] in
theorem population_dense
    (meets : ∀ O : Set X, IsOpen O → O.Nonempty → ∃ a : A, family a ⊆ O)
    (f : A → X) (hf : ∀ a, f a ∈ family a) : DenseRange f := by
  apply dense_iff_inter_open.mpr
  intro O ho hn
  obtain ⟨a,ha⟩ := meets O ho hn
  exact ⟨f a,ha (hf a),mem_range_self a⟩

/-- A single index works on every nonempty open whenever a finite menu
of monotone tests suffices separately on each such open. -/
theorem uniform_open_choice {ι : Type} [Finite ι] (P : ι → Set X → Prop)
    (mono : ∀ i {O O'}, O ⊆ O' → P i O → P i O')
    (all : ∀ O, IsOpen O → O.Nonempty → ∃ i, P i O) :
    ∃ i, ∀ O, IsOpen O → O.Nonempty → P i O := by
  by_contra! h
  choose U ho hn hbad using h
  obtain ⟨z,_,hz⟩ := simultaneous_avoidance (Y := fun _ : ι => X)
    dense_univ (fun _ => id) (fun _ => continuous_id) (fun _ => denseRange_id) U ho hn
  obtain ⟨i,hi⟩ := all (⋂ i, U i) (isOpen_iInter_of_finite ho) ⟨z,mem_iInter.mpr hz⟩
  exact hbad i (mono i (iInter_subset U i) hi)

end
end MSPN

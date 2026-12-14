import MSPN.Assembly

/-!
# Independent choices with separately open tests

A test on tuples may mix all the entries. We only require each of its
one-coordinate slices to be open. This suffices for simultaneous avoidance
for finitely many independent selections of marked points.
-/
namespace MSPN
open Function Set
open scoped Classical
noncomputable section
variable {I X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[instance_reducible] def slices (I X : Type) [TopologicalSpace X] : TopologicalSpace (I → X) where
  IsOpen U := ∀ (x : I → X) (i : I), IsOpen ((fun t => update x i t) ⁻¹' U)
  isOpen_univ _ _ := isOpen_univ
  isOpen_inter _ _ h g x i := (h x i).inter (g x i)
  isOpen_sUnion s h x i := by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun u hu => h u hu x i

theorem continuous_update_slice (x : I → X) (i : I) :
    @Continuous X (I → X) _ (slices I X) (fun t => update x i t) :=
  continuous_def.mpr fun _ h => h x i

theorem continuous_slice_iff (f : (I → X) → Z) :
    @Continuous _ _ (slices I X) _ f ↔ ∀ x i, Continuous (fun t => f (update x i t)) := by
  let _ := slices I X
  constructor
  · exact fun h x i => h.comp (continuous_update_slice x i)
  · intro h
    apply continuous_def.mpr
    exact fun U hu x i => hu.preimage (h x i)

theorem slice_irreducible [Finite I] [IrreducibleSpace X] :
    @IrreducibleSpace (I → X) (slices I X) := by
  let _ := slices I X
  exact irreducible_of_dense_tuples (A := fun _ : I => X) id denseRange_id
    (fun x i => continuous_update_slice x i)

theorem slice_dense [Finite I] {M : Set X} (h : Dense M) :
    @Dense (I → X) (slices I X) {x | ∀ i, x i ∈ M} := by
  let _ := slices I X
  have hm := dense_marked_tuples (A := fun _ : I => X) (M := fun _ => M)
    (fun _ => h) id denseRange_id (fun x i => continuous_update_slice x i)
  rw [image_id] at hm
  exact hm

omit [TopologicalSpace X] in
theorem slice_dominant [Finite I] (f : I → X → Y) (hd : ∀ i, DenseRange (f i)) :
    @DenseRange (I → Y) (slices I Y) (I → X) (fun x i => f i (x i)) := by
  let _ := slices I Y
  exact denseRange_independent_selection f hd id denseRange_id
    (fun x i => continuous_update_slice x i)

theorem slice_continuous (f : I → X → Y) (hc : ∀ i, Continuous (f i)) :
    @Continuous _ _ (slices I X) (slices I Y) (fun x i => f i (x i)) := by
  let _ := slices I Y
  apply (continuous_slice_iff _).mpr
  intro x i
  have he : (fun t j => f j (update x i t j)) =
      (fun t => update (fun j => f j (x j)) i (f i t)) := by
    funext t j
    by_cases e : j = i
    · subst j
      simp
    · simp [update_of_ne e]
  rw [he]
  exact (continuous_update_slice _ _).comp (hc i)

theorem slice_projection (i : I) :
    @Continuous _ _ (slices I X) _ (fun x => x i) := by
  apply (continuous_slice_iff _).mpr
  intro x j
  by_cases e : i = j
  · subst j
    simp only [update_self]
    exact continuous_id
  · simp only [update_of_ne e]
    exact continuous_const

theorem generic_finite {ι : Type} [Finite ι] [IrreducibleSpace X]
    {M : Set X} (hm : Dense M) {p : ι → X → Prop} (h : ∀ i, Generically M (p i)) :
    Generically M (fun x => ∀ i, p i x) := by
  unfold Generically at h
  choose U ho hn hh using h
  obtain ⟨z,_,hz⟩ := simultaneous_avoidance (Y := fun _ : ι => X)
    hm (fun _ => id) (fun _ => continuous_id) (fun _ => denseRange_id) U ho hn
  exact ⟨⋂ i, U i, isOpen_iInter_of_finite ho, ⟨z,mem_iInter.mpr hz⟩,
    fun x hx he i => hh i x hx (mem_iInter.mp he i)⟩

end
end MSPN

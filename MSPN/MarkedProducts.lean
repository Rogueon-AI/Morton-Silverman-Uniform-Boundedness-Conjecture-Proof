import MSPN.TupleTopology

/-!
# Marked products and exceptional sets

A dominant iterate on the extracted support acts independently on
selected coordinates of an algebraic product. Each selection has to
use distinct input coordinates. Different selections may overlap.
-/
namespace MSPN
open Set Function
variable {K : Type} [Field K] {N d : ℕ} {I J : Type} {W S : Set (Pt K N)}

theorem support_product (I : Type) [Finite I]
    (hw : @IsIrreducible (Pt K N) (projectiveZariski K N) W)
    (ht : @closure (Pt K N) (projectiveZariski K N) (S ∩ W) = W) :
    let _ := supportZariski W I
    IrreducibleSpace (I → W) ∧ Dense {x : I → W | ∀ i, (x i).val ∈ S} := by
  classical
  let _ := projectiveZariski K N
  let _ := supportZariski W I
  let _ := Subtype.irreducibleSpace hw
  have hm : Dense {y : W | y.val ∈ S} := by
    intro y
    rw [closure_subtype]
    apply closure_mono (s := S ∩ W) _ (by rw [ht]; exact y.property)
    intro z hz
    exact ⟨⟨z,hz.2⟩, hz.1, rfl⟩
  have hr : DenseRange (id : (I → W) → I → W) := surjective_id.denseRange
  refine ⟨irreducible_of_dense_tuples (A := fun _ : I => W) id hr support_slice, ?_⟩
  have h := dense_marked_tuples (M := fun _ : I => {y : W | y.val ∈ S})
    (fun _ => hm) id hr support_slice
  rw [image_id] at h
  exact h

theorem support_dominant_selection [Finite J]
    (hw : W.Nonempty) (s : J → I) (hinj : Injective s)
    (f : J → Pt K N → Pt K N)
    (hd : ∀ j, @closure (Pt K N) (projectiveZariski K N) (f j '' W) = W)
    (hs : ∀ j, MapsTo (f j) W W) :
    let _ := supportZariski W J
    DenseRange (fun (x : I → W) (j : J) => (⟨f j (x (s j)).val,hs j (x (s j)).property⟩ : W)) := by
  classical
  let _ := projectiveZariski K N
  let _ := supportZariski W J
  let G (j : J) (y : W) : W := ⟨f j y.val,hs j y.property⟩
  have hdg (j : J) : DenseRange (G j) := by
    intro y
    rw [closure_subtype]
    refine closure_mono (s := f j '' W) ?_ (by rw [hd]; exact y.property)
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨⟨z,hz⟩,rfl⟩,rfl⟩
  have hr : DenseRange (id : (J → W) → J → W) := surjective_id.denseRange
  have hg := denseRange_independent_selection (Y := fun _ : J => W) G hdg id hr support_slice
  obtain ⟨w,hw'⟩ := hw
  apply Dense.mono _ hg
  rintro _ ⟨x,rfl⟩
  refine ⟨extend s x (fun _ => ⟨w,hw'⟩), ?_⟩
  change (fun j => G j (extend s x (fun _ => ⟨w,hw'⟩) (s j))) = fun j => G j (x j)
  exact funext fun j => congrArg (G j) (hinj.extend_apply _ _ _)

theorem dense_iterates_on_support {g : Pt K N → Pt K N}
    (hg : @Continuous (Pt K N) (Pt K N) (projectiveZariski K N) (projectiveZariski K N) g)
    (hw : @IsClosed (Pt K N) (projectiveZariski K N) W)
    (hd : @closure (Pt K N) (projectiveZariski K N) (g '' W) = W) (m : ℕ) :
    @closure (Pt K N) (projectiveZariski K N) (g^[m] '' W) = W := by
  let _ := projectiveZariski K N
  induction m with
  | zero => rw [iterate_zero, image_id, hw.closure_eq]
  | succ m ih =>
    rw [iterate_succ', image_comp, ← closure_image_closure hg, ih, hd]

/-- A common configuration avoiding any finite family of exceptional sets,
including the given initial reconstruction open. The same variable may be
used in different selections, including with different iterates. -/
theorem projective_simultaneous_marks {R : Type} [Finite R] [Finite I] [Finite J]
    {f : Pt K N → Pt K N} {p : ℕ} (hf : Presented d f)
    (hc : @IsClosed (Pt K N) (projectiveZariski K N) W)
    (hw : @IsIrreducible (Pt K N) (projectiveZariski K N) W)
    (ht : @closure (Pt K N) (projectiveZariski K N) (S ∩ W) = W)
    (hd : @closure (Pt K N) (projectiveZariski K N) (f^[p] '' W) = W)
    (s : R → J → I) (hinj : ∀ r, Injective (s r)) (m : R → J → ℕ)
    (U : Set (I → W)) (V : R → Set (J → W)) (hu : @IsOpen _ (supportZariski W I) U)
    (hne : U.Nonempty) (hv : ∀ r, @IsOpen _ (supportZariski W J) (V r))
    (hnv : ∀ r, (V r).Nonempty) :
    ∃ x : I → W, (∀ i, (x i).val ∈ S) ∧ x ∈ U ∧
      ∀ r, ∃ y ∈ V r, ∀ j, (y j).val = (f^[p])^[m r j] (x (s r j)).val := by
  classical
  let _ := projectiveZariski K N
  let _ := supportZariski W I
  let _ := supportZariski W J
  have hmap : MapsTo f^[p] W W :=
    mapsTo_iff_image_subset.mpr (subset_closure.trans hd.le)
  let g (r : R) (j : J) := (f^[p])^[m r j]
  have hs (r : R) (j : J) : MapsTo (g r j) W W := hmap.iterate _
  let F (r : R) (x : I → W) (j : J) : W :=
    ⟨g r j (x (s r j)).val,hs r j (x (s r j)).property⟩
  have hcont (r : R) : Continuous (F r) :=
    support_selection (s r) (g r) (fun j => (hf.polynomialLift.iterate p).iterate _) (hs r)
  have hdense (r : R) : DenseRange (F r) :=
    support_dominant_selection hw.nonempty (s r) (hinj r) (g r)
      (fun j => dense_iterates_on_support (hf.continuous_zariski.iterate p) hc hd (m r j)) (hs r)
  obtain ⟨hI,hT⟩ := support_product I hw ht
  let _ := hI
  have hT' : Dense ({x : I → W | ∀ i, (x i).val ∈ S} ∩ U) := by
    apply dense_iff_inter_open.mpr
    intro O ho hO
    obtain ⟨x,hx,hxU,hxO⟩ := hT.exists_mem_open (hu.inter ho)
      (nonempty_preirreducible_inter hu ho hne hO)
    exact ⟨x,hxO,hx,hxU⟩
  obtain ⟨x,⟨hxs,hxu⟩,hx⟩ := simultaneous_avoidance (Y := fun _ : R => J → W)
    hT' F hcont hdense V hv hnv
  exact ⟨x,hxs,hxu,fun r => ⟨F r x,hx r,fun _ => rfl⟩⟩

end MSPN

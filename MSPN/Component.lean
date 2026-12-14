import Mathlib.Topology.NoetherianSpace
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Finite.Lattice

/-!
# Periodic irreducible supports carrying infinitely many marks

Stabilize the closures of the forward images. On the stable image the
dynamics has dense range, so every component has a predecessor with
dense image. The finite collection of components forces periodicity.
All closures may be taken on the given points over the base field.
-/

namespace MSPN
open TopologicalSpace Function Set
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]

/-- Every component of a Noetherian space is periodic under a continuous
self-map with dense range, taking the closure of each image. -/
theorem component_dense_cycle {g : X → X} (hg : Continuous g) (hd : DenseRange g)
    (C : Set X) (hC : C ∈ irreducibleComponents X) :
    ∃ p : ℕ, 0 < p ∧ closure (g^[p] '' C) = C := by
  classical
  let M := irreducibleComponents X
  have hM : M.Finite := NoetherianSpace.finite_irreducibleComponents
  let F (Z : Set X) := closure (g '' Z)
  have hcov : univ ⊆ ⋃₀ (F '' M) := by
    rw [← hd.closure_range]
    refine closure_minimal ?_ ((hM.image F).isClosed_sUnion ?_)
    · rintro _ ⟨x,rfl⟩
      exact mem_sUnion.mpr ⟨_, ⟨irreducibleComponent x,
        irreducibleComponent_mem_irreducibleComponents x,rfl⟩,
        subset_closure ⟨x,mem_irreducibleComponent,rfl⟩⟩
    · rintro _ ⟨Z,_,rfl⟩
      exact isClosed_closure
  have prev (W : M) : ∃ Z : M, closure (g '' Z.val) = W.val := by
    have hm := hM.image F
    have hsub : W.val ⊆ ⋃₀ (hm.toFinset : Set (Set X)) := by
      rw [hm.coe_toFinset]
      exact (subset_univ _).trans hcov
    obtain ⟨Y,hY,hWY⟩ := isIrreducible_iff_sUnion_isClosed.mp W.property.1 hm.toFinset
      (fun Y hY => by
        obtain ⟨Z,_,rfl⟩ := hm.mem_toFinset.mp hY
        exact isClosed_closure) hsub
    obtain ⟨Z,hZ,rfl⟩ := hm.mem_toFinset.mp hY
    exact ⟨⟨Z,hZ⟩,Subset.antisymm
      (W.property.2 ((hZ.1.image g hg.continuousOn).closure) hWY) hWY⟩
  choose u hu using prev
  have hinj : Injective u := by
    intro A B he
    apply Subtype.ext
    rw [← hu A, ← hu B, he]
  let _ : Finite M := hM
  let W : M := ⟨C,hC⟩
  obtain ⟨p,hp,he⟩ := mem_periodicPts.mp (hinj.mem_periodicPts W)
  have iter : ∀ n, closure (g^[n] '' (u^[n] W).val) = W.val := by
    intro n
    induction n with
    | zero =>
      simpa using (isClosed_of_mem_irreducibleComponents _ W.property).closure_eq
    | succ n ih =>
      rw [iterate_succ g, iterate_succ_apply' u, image_comp, ← closure_image_closure (hg.iterate n),
        hu, ih]
  have eq : u^[p] W = W := he
  exact ⟨p,hp, by simpa only [eq] using iter p⟩

/-- Stabilization uses only that the marked set is forward invariant.
The chosen image can still contain points with infinite orbits. -/
theorem stable_image {f : X → X} {S : Set X}
    (hs : MapsTo f S S) (hi : ∀ n : ℕ, (f^[n] '' S).Infinite) :
    ∃ R : Set X, R ⊆ S ∧ R.Infinite ∧ MapsTo f R R ∧ closure (f '' R) = closure R := by
  let T (n : ℕ) : Closeds X := ⟨closure (f^[n] '' S), isClosed_closure⟩
  obtain ⟨U,⟨n,rfl⟩,hmin⟩ :=
    WellFoundedLT.exists_minimal (inferInstance : WellFoundedLT (Closeds X)) (range T)
      (range_nonempty T)
  have hsub : f^[n+1] '' S ⊆ f^[n] '' S := by
    rw [iterate_succ, image_comp]
    exact image_mono hs.image_subset
  have hle : T (n+1) ≤ T n := closure_mono hsub
  have he : T (n+1) = T n := le_antisymm hle (hmin (mem_range_self _) hle)
  rw [iterate_succ',image_comp] at hsub
  refine ⟨_,(hs.iterate n).image_subset, hi n,mapsTo_iff_image_subset.mpr hsub,?_⟩
  rw [← image_comp, ← iterate_succ']
  exact congrArg (fun U : Closeds X => (U : Set X)) he

/-- A form of the extraction theorem requiring only infinite forward images. -/
theorem periodic_component_of_infinite_images {f : X → X} {S : Set X}
    (hf : Continuous f) (hi : ∀ n : ℕ, (f^[n] '' S).Infinite) (hs : MapsTo f S S) :
    ∃ (W : Set X) (p : ℕ), 0 < p ∧ IsClosed W ∧ IsIrreducible W ∧
      (S ∩ W).Infinite ∧ closure (S ∩ W) = W ∧ closure (f^[p] '' W) = W := by
  classical
  obtain ⟨R,hRS,hR,hr,hd⟩ := stable_image hs hi
  let g : R → R := fun x => ⟨f x,hr x.property⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgd : DenseRange g := by
    intro x
    rw [closure_subtype]
    have h : Subtype.val '' range g = f '' R := by
      ext y
      constructor
      · rintro ⟨_, ⟨z,rfl⟩, rfl⟩
        exact ⟨z,z.property,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,⟨⟨z,hz⟩,rfl⟩,rfl⟩
    rw [h,hd]
    exact subset_closure x.property
  have hcomp : ∃ C ∈ irreducibleComponents R, C.Infinite := by
    by_contra! h
    have hu := NoetherianSpace.finite_irreducibleComponents.sUnion h
    rw [sUnion_irreducibleComponents] at hu
    have hr' := hu.image (Subtype.val : R → X)
    rw [image_univ, Subtype.range_val] at hr'
    exact hR hr'
  obtain ⟨C,hC,hci⟩ := hcomp
  obtain ⟨p,hp,he⟩ := component_dense_cycle hg hgd C hC
  let T := (Subtype.val : R → X) '' C
  have ht : T ⊆ S ∩ closure T := by
    rintro _ ⟨c,hc,rfl⟩
    exact ⟨hRS c.property, subset_closure ⟨c,hc,rfl⟩⟩
  refine ⟨closure T,p,hp,isClosed_closure,(hC.1.image _ continuous_subtype_val.continuousOn).closure,
    (hci.image Subtype.val_injective.injOn).mono ht, ?_, ?_⟩
  · exact Subset.antisymm (closure_minimal inter_subset_right isClosed_closure) (closure_mono ht)
  · have hsem : Semiconj (Subtype.val : R → X) g f := fun _ => rfl
    have hiter : f^[p] '' T = Subtype.val '' (g^[p] '' C) := by
      rw [show T = _ from rfl, ← image_comp, ← image_comp]
      exact congrArg (fun F : R → X => F '' C) (funext fun x => (hsem.iterate_right p x).symm)
    rw [closure_image_closure (hf.iterate p), hiter, ← closure_image_closure continuous_subtype_val, he]

/-- Infinite forward-invariant sets under finite-fiber maps yield a closed
irreducible support with a dense set of marks and a dominant iterate. -/
theorem periodic_component {f : X → X} {S : Set X}
    (hf : Continuous f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (hi : S.Infinite) (hs : MapsTo f S S) :
    ∃ (W : Set X) (p : ℕ), 0 < p ∧ IsClosed W ∧ IsIrreducible W ∧
      (S ∩ W).Infinite ∧ closure (S ∩ W) = W ∧ closure (f^[p] '' W) = W := by
  refine periodic_component_of_infinite_images hf ?_ hs
  intro n
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [iterate_succ',image_comp]
    intro h
    apply ih
    refine (h.biUnion (fun y _ => hfin y)).subset ?_
    intro x hx
    exact mem_iUnion₂.mpr ⟨f x, ⟨x,hx,rfl⟩,rfl⟩

end MSPN

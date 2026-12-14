import Mathlib.Topology.Irreducible
import Mathlib.Topology.Separation.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Simultaneous avoidance and interpolation

Sections 13–14 of the audit. Each space of configurations or targets can carry
its own Zariski topology. We use continuity of the indicated maps and of
individual coordinate slices. No product topology is imposed on a space of
tuples. For interpolation, closedness is only needed for the zero locus of
each fixed equation.
-/

namespace MSPN

open Set Function

section Avoidance

variable {X : Type*} [TopologicalSpace X] {T : Set X}

/-- Irreducible factors give an irreducible tuple space whenever ordinary
tuples are dense and the one-coordinate slices are continuous. Starting at
tuples in two opens, make their coordinates agree one at a time while
keeping each tuple in its original open. -/
theorem irreducible_of_dense_tuples {I : Type*} [Finite I] [DecidableEq I]
    {A : I → Type*} [∀ i, TopologicalSpace (A i)] [∀ i, IrreducibleSpace (A i)]
    (tuple : (∀ i, A i) → X) (hr : DenseRange tuple)
    (hs : ∀ x i, Continuous (fun y => tuple (update x i y))) :
    IrreducibleSpace X := by
  let _ := Fintype.ofFinite I
  have hpre : PreirreducibleSpace X := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro U V hU hV hnu hnv
    have aux (s : Finset I) : ∀ x y, tuple x ∈ U → tuple y ∈ V →
        (∀ j ∉ s, x j = y j) → (U ∩ V).Nonempty := by
      induction s using Finset.induction_on with
      | empty =>
        intro x y hx hy heq
        have hxy : x = y := funext fun j => heq j (Finset.notMem_empty _)
        exact ⟨tuple y, hxy ▸ hx, hy⟩
      | insert i s _ ih =>
        intro x y hx hy heq
        obtain ⟨z, hzU, hzV⟩ := nonempty_preirreducible_inter
          (hU.preimage (hs x i)) (hV.preimage (hs y i))
          ⟨x i, by simpa using hx⟩ ⟨y i, by simpa using hy⟩
        apply ih (update x i z) (update y i z) hzU hzV
        intro j hj
        by_cases hji : j = i
        · subst j
          simp
        rw [update_of_ne hji, update_of_ne hji]
        exact heq j (by simp [hji, hj])
    obtain ⟨x, hx⟩ := hr.exists_mem_open hU hnu
    obtain ⟨y, hy⟩ := hr.exists_mem_open hV hnv
    exact aux Finset.univ x y hx hy (by simp)
  exact ⟨⟨tuple fun _ => Classical.arbitrary _⟩⟩

/-- Marked tuples are dense whenever the parametrization has dense image and
is continuous separately in each coordinate. Only one coordinate is varied
at any step of the induction. -/
theorem dense_marked_tuples {I : Type*} [Finite I] [DecidableEq I]
    {A : I → Type*} [∀ i, TopologicalSpace (A i)]
    {M : ∀ i, Set (A i)} (hM : ∀ i, Dense (M i))
    (tuple : (∀ i, A i) → X) (hr : DenseRange tuple)
    (hs : ∀ x i, Continuous (fun y => tuple (update x i y))) :
    Dense (tuple '' {x | ∀ i, x i ∈ M i}) := by
  let _ := Fintype.ofFinite I
  let C := closure (tuple '' {x | ∀ i, x i ∈ M i})
  have aux (s : Finset I) :
      ∀ x : ∀ i, A i, (∀ i ∉ s, x i ∈ M i) → tuple x ∈ C := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      exact subset_closure ⟨x, fun i => hx i (Finset.notMem_empty _), rfl⟩
    | insert i s _ ih =>
      intro x hx
      have hmem (y : A i) (hy : y ∈ M i) : tuple (update x i y) ∈ C := by
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          simpa using hy
        rw [update_of_ne hji]
        exact hx j (by simp [hji, hj])
      have hcl : IsClosed {y : A i | tuple (update x i y) ∈ C} :=
        isClosed_closure.preimage (hs x i)
      simpa using (hM i).induction (P := fun y => tuple (update x i y) ∈ C)
        hmem hcl (x i)
  have hsub : range tuple ⊆ C := by
    rintro _ ⟨x, rfl⟩
    exact aux Finset.univ x (by simp)
  exact fun x => closure_minimal hsub isClosed_closure (hr x)

/-- In a selection with one target per independent copy the resulting tuple
map is dominant if each selected map is dominant. There is no hypothesis on
the joint image of two different selections from the same copy. -/
theorem denseRange_independent_selection {I : Type*} [Finite I] [DecidableEq I]
    {A Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, A i → Y i) (hd : ∀ i, DenseRange (f i))
    (tuple : (∀ i, Y i) → X) (hr : DenseRange tuple)
    (hs : ∀ x i, Continuous (fun y => tuple (update x i y))) :
    DenseRange (fun x : ∀ i, A i => tuple (fun i => f i (x i))) := by
  have h := dense_marked_tuples (M := fun i => range (f i)) (fun i => hd i) tuple hr hs
  apply Dense.mono _ h
  rintro _ ⟨y, hy, rfl⟩
  choose x hx using show ∀ i, ∃ a, f i a = y i from hy
  exact ⟨x, congrArg tuple (funext hx)⟩

/-- A finite list of dominant continuous maps admits one marked argument
satisfying all the nonempty open conditions. The targets may differ, and
the maps need only be dominant individually. -/
theorem simultaneous_avoidance [IrreducibleSpace X] {I : Type*} [Finite I]
    {Y : I → Type*} [∀ i, TopologicalSpace (Y i)] (hT : Dense T)
    (f : ∀ i, X → Y i) (hc : ∀ i, Continuous (f i)) (hd : ∀ i, DenseRange (f i))
    (U : ∀ i, Set (Y i)) (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) :
    ∃ x ∈ T, ∀ i, f i x ∈ U i := by
  classical
  let _ := Fintype.ofFinite I
  let V (i : I) := f i ⁻¹' U i
  have hV (i : I) : IsOpen (V i) := (ho i).preimage (hc i)
  have hne (s : Finset I) : (⋂ i ∈ s, V i).Nonempty := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.set_biInter_insert]
      exact nonempty_preirreducible_inter (hV i)
        (isOpen_biInter_finset fun j _ => hV j) ((hd i).exists_mem_open (ho i) (hn i)) ih
  obtain ⟨x, hx, h⟩ := hT.exists_mem_open
    (isOpen_biInter_finset fun i _ => hV i) (hne Finset.univ)
  exact ⟨x, hx, fun i => mem_iInter₂.mp h i (Finset.mem_univ i)⟩

/-- A simultaneous choice directly in the marked factors. The source space
is allowed its own topology, as are all the selected target spaces. -/
theorem simultaneous_avoidance_on_marked_tuples {I J : Type*}
    [Finite I] [DecidableEq I] [Finite J]
    {A : I → Type*} [∀ i, TopologicalSpace (A i)] [∀ i, IrreducibleSpace (A i)]
    {M : ∀ i, Set (A i)} (hM : ∀ i, Dense (M i))
    (tuple : (∀ i, A i) → X) (hr : DenseRange tuple)
    (hs : ∀ x i, Continuous (fun y => tuple (update x i y)))
    {Y : J → Type*} [∀ j, TopologicalSpace (Y j)]
    (f : ∀ j, X → Y j) (hc : ∀ j, Continuous (f j)) (hd : ∀ j, DenseRange (f j))
    (U : ∀ j, Set (Y j)) (ho : ∀ j, IsOpen (U j)) (hn : ∀ j, (U j).Nonempty) :
    ∃ x : ∀ i, A i, (∀ i, x i ∈ M i) ∧ ∀ j, f j (tuple x) ∈ U j := by
  let _ := irreducible_of_dense_tuples tuple hr hs
  obtain ⟨_, ⟨x, hx, rfl⟩, hu⟩ := simultaneous_avoidance
    (dense_marked_tuples hM tuple hr hs) f hc hd U ho hn
  exact ⟨x, hx, hu⟩

end Avoidance

section Interpolation

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A finite subfamily cuts out the same common subspace as an arbitrary
family of linear constraints. Minimize the dimension over finite samples
and then adjoin one further constraint. -/
theorem exists_finite_intersection [FiniteDimensional K E] {I : Type*}
    (V : I → Submodule K E) :
    ∃ s : Finset I, (⨅ i ∈ s, V i) = ⨅ i, V i := by
  classical
  let W (s : Finset I) := ⨅ i ∈ s, V i
  let d (s : Finset I) := Module.finrank K (W s)
  let s := argmin d
  refine ⟨s, le_antisymm (le_iInf fun i => ?_) (le_iInf₂ fun i _ => iInf_le _ i)⟩
  have hle : W (insert i s) ≤ W s :=
    le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_insert_of_mem hj)
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (not_lt.mp (not_lt_argmin d (insert i s)))
  exact heq.ge.trans (iInf₂_le i (Finset.mem_insert_self i s))

/-- For vector-valued linear equations the conclusion holds without
any finite-dimensionality assumption on their codomain. -/
theorem exists_finite_common_kernel [FiniteDimensional K E] {I F : Type*}
    [AddCommGroup F] [Module K F] (L : I → E →ₗ[K] F) :
    ∃ s : Finset I, (⨅ i ∈ s, LinearMap.ker (L i)) = ⨅ i, LinearMap.ker (L i) :=
  exists_finite_intersection fun i => LinearMap.ker (L i)

variable {X : Type*} [TopologicalSpace X] {T : Set X}

/-- A fixed vector vanishes under every evaluation if it vanishes on a
dense set of marks. This applies to any closed vanishing conditions. -/
theorem common_kernel_of_dense {F : Type*} [AddCommGroup F] [Module K F]
    (hT : Dense T) (L : X → E →ₗ[K] F)
    (hclosed : ∀ v, IsClosed {x | L x v = 0}) :
    (⨅ x : T, LinearMap.ker (L x)) = ⨅ x : X, LinearMap.ker (L x) := by
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h => hT.induction (fun x hx => h ⟨x, hx⟩) (hclosed v),
    fun h x => h x⟩

/-- Finite marked samples recover the full kernel, including when a point
contributes several equations at once. -/
theorem exists_finite_marked_kernel [FiniteDimensional K E]
    {F : Type*} [AddCommGroup F] [Module K F] (hT : Dense T) (L : X → E →ₗ[K] F)
    (hclosed : ∀ v, IsClosed {x | L x v = 0}) :
    ∃ s : Finset T, (⨅ x ∈ s, LinearMap.ker (L x)) = ⨅ x : X, LinearMap.ker (L x) := by
  rw [← common_kernel_of_dense hT L hclosed]
  exact exists_finite_common_kernel fun x : T => L x

/-- Scalar evaluations on the marked points span the space of all rows. -/
theorem span_rows_of_dense [FiniteDimensional K E] (hT : Dense T)
    (L : X → E →ₗ[K] K) (hclosed : ∀ v, IsClosed {x | L x v = 0}) :
    Submodule.span K (range fun x : T => L x) = Submodule.span K (range L) := by
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    rw [common_kernel_of_dense hT L hclosed]
    exact iInf_le _ x

/-- A row space determines its common kernel. -/
theorem common_kernel_of_span_eq {I J : Type*} (L : I → E →ₗ[K] K)
    (M : J → E →ₗ[K] K) (h : Submodule.span K (range L) = Submodule.span K (range M)) :
    (⨅ i, LinearMap.ker (L i)) = ⨅ j, LinearMap.ker (M j) := by
  have hh := congrArg (fun S : Submodule K (Module.Dual K E) =>
    (S.dualCoannihilator : Set E)) h
  rw [Submodule.coe_dualCoannihilator_span, Submodule.coe_dualCoannihilator_span] at hh
  ext v
  simpa only [Submodule.mem_iInf, LinearMap.mem_ker, mem_ofPred_eq, forall_mem_range]
    using Set.ext_iff.mp hh v

/-- One can take exactly as many marks as the rank of the complete family.
Their rows form a basis of the row space and impose the full kernel. -/
theorem exists_full_rank_marked_sample [FiniteDimensional K E] (hT : Dense T)
    (L : X → E →ₗ[K] K) (hclosed : ∀ v, IsClosed {x | L x v = 0}) :
    ∃ p : Fin (Module.finrank K (Submodule.span K (range L))) → T,
      LinearIndependent K (fun i => L (p i)) ∧
      Submodule.span K (range fun i => L (p i)) = Submodule.span K (range L) ∧
      (⨅ i, LinearMap.ker (L (p i))) = ⨅ x, LinearMap.ker (L x) := by
  have hspan := span_rows_of_dense hT L hclosed
  have basis := Submodule.exists_fun_fin_finrank_span_eq K (range fun x : T => L x)
  rw [hspan] at basis
  obtain ⟨r, hr, hsp, hind⟩ := basis
  choose p hp using hr
  have hpr : (fun i => L (p i)) = r := funext hp
  have hsp' : Submodule.span K (range fun i => L (p i)) = Submodule.span K (range L) := by
    rw [hpr, hsp]
  exact ⟨p, hpr.symm ▸ hind, hsp', common_kernel_of_span_eq _ _ hsp'⟩

/-- Continuity of each scalar evaluation suffices for interpolation with a
T1 topology on the scalars, such as the Zariski topology on the affine line. -/
theorem exists_finite_marked_kernel_of_continuous [FiniteDimensional K E]
    [TopologicalSpace K] [T1Space K] (hT : Dense T) (L : X → E →ₗ[K] K)
    (hc : ∀ v, Continuous (fun x => L x v)) :
    ∃ s : Finset T, (⨅ x ∈ s, LinearMap.ker (L x)) = ⨅ x : X, LinearMap.ker (L x) :=
  exists_finite_marked_kernel hT L fun v =>
    (isClosed_singleton (x := (0 : K))).preimage (hc v)

end Interpolation

end MSPN

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Irreducible

/-!
# Functions stabilizing a space of sections

Evaluation at x is an eigenvector of the dual action of multiplication,
with eigenvalue the multiplier at x.
-/
namespace MSPN
open scoped Classical
variable {K X : Type} [Field K] {V : Submodule K (X → K)} [FiniteDimensional K V]
    {a : X → K}

/-- A multiplier of a finite-dimensional space of functions without
common zeros has finite range, even on an infinite index type. -/
theorem finite_multiplier_range (hn : ∀ x, ∃ v ∈ V, v x ≠ 0)
    (h : ∀ v ∈ V, a * v ∈ V) : (Set.range a).Finite := by
  let T : Module.End K V := (LinearMap.mulLeft K a).restrict h
  apply (Module.End.finite_hasEigenvalue T.dualMap).subset
  rintro _ ⟨x,rfl⟩
  let e : Module.Dual K V := (LinearMap.proj x).comp V.subtype
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := e)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    rfl
  · obtain ⟨v,hv,hx⟩ := hn x
    intro he
    exact hx (congrArg (fun f : Module.Dual K V => f ⟨v,hv⟩) he)

/-- On an irreducible space, closed level sets force this multiplier
to be constant. -/
theorem constant_multiplier [TopologicalSpace X] [IrreducibleSpace X]
    (hn : ∀ x, ∃ v ∈ V, v x ≠ 0) (h : ∀ v ∈ V, a * v ∈ V)
    (hc : ∀ t, IsClosed {x | a x = t}) : ∃ t, ∀ x, a x = t := by
  let L (t : K) := {x | a x = t}
  have hf := (finite_multiplier_range hn h).image L
  have hclosed : ∀ S ∈ hf.toFinset, IsClosed S := by
    intro S hS
    obtain ⟨t,_,rfl⟩ := hf.mem_toFinset.mp hS
    exact hc t
  have hcover : Set.univ ⊆ ⋃₀ (hf.toFinset : Set (Set X)) := by
    rw [hf.coe_toFinset]
    intro x _
    exact ⟨L (a x),⟨a x,Set.mem_range_self _,rfl⟩,rfl⟩
  obtain ⟨S,hS,hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X) _ hclosed hcover
  obtain ⟨t,_,rfl⟩ := hf.mem_toFinset.mp hS
  exact ⟨t,fun x => hsub (Set.mem_univ x)⟩

end MSPN

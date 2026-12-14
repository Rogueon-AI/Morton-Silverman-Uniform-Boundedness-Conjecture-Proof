import MSPN.SheafCuts
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinates after extension of the base field

An arbitrary extension, possibly infinite, has a vector-space basis.
Every affine chart admits unique finite expansions in that same basis.
-/
namespace MSPN.BaseSections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta
open scoped Classical TensorProduct
noncomputable section

structure RingExpansion {ι : Type} {A C : CommRingCat.{0}} (j : A ⟶ C)
    (v : ι → C) : Prop where
  expand : ∀ x : C, ∃ (s : Finset ι) (u : ι → A), ∑ i ∈ s, j (u i) * v i = x
  unique : ∀ (s : Finset ι) (u : ι → A), ∑ i ∈ s, j (u i) * v i = 0 → ∀ i ∈ s, u i = 0

private theorem ringExpansion_of_basis {ι : Type} {A C : CommRingCat.{0}} (j : A ⟶ C) :
    letI := j.hom.toAlgebra
    ∀ B : Module.Basis ι A C, RingExpansion j B := by
  let _ := j.hom.toAlgebra
  intro B
  constructor
  · intro x
    refine ⟨(B.repr x).support,B.repr x,?_⟩
    have h := B.linearCombination_repr x
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
    simp_rw [Algebra.smul_def] at h
    exact h
  · intro s u hu
    apply linearIndependent_iff'.mp B.linearIndependent s u
    simp_rw [Algebra.smul_def]
    exact hu

private theorem ringExpansion_of_pushout {ι : Type} {R A B C : CommRingCat.{0}}
    {a : R ⟶ A} {b : R ⟶ B} {j : A ⟶ C} {k : B ⟶ C}
    (H : IsPushout a b j k) :
    letI := b.hom.toAlgebra
    ∀ E : Module.Basis ι R B, RingExpansion j (fun i => k (E i)) := by
  let _ := a.hom.toAlgebra
  let _ := b.hom.toAlgebra
  let _ := j.hom.toAlgebra
  intro E
  let φ := (CommRingCat.isPushout_tensorProduct R A B).isoIsPushout A B H
  have hl (r : A) : φ.hom (r ⊗ₜ[R] (1 : B)) = j r :=
    ConcreteCategory.congr_hom
      (IsPushout.inl_isoIsPushout_hom A B (CommRingCat.isPushout_tensorProduct R A B) H) r
  have hr (s : B) : φ.hom ((1 : A) ⊗ₜ[R] s) = k s :=
    ConcreteCategory.congr_hom
      (IsPushout.inr_isoIsPushout_hom A B (CommRingCat.isPushout_tensorProduct R A B) H) s
  let e : A ⊗[R] B ≃ₐ[A] C := {
    __ := φ.commRingCatIsoToRingEquiv
    commutes' := hl }
  let D := (E.baseChange A).map e.toLinearEquiv
  have he : (fun i => k (E i)) = ⇑D := by
    funext i
    simp only [D,Module.Basis.map_apply,Module.Basis.baseChange_apply]
    exact (hr _).symm
  rw [he]
  exact ringExpansion_of_basis j D

variable {S T X Y : Scheme.{0}}

abbrev coeff (p : Y ⟶ T) (V : Y.Opens) : Γ(T,⊤) ⟶ Γ(Y,V) :=
  p.appLE ⊤ V (by simp)

/-- One indexing set works for every affine open, so coefficients
on intersections are unambiguously comparable. -/
theorem affine_scalars {f : T ⟶ S} {p : X ⟶ S} {q : Y ⟶ T} {g : Y ⟶ X}
    (H : IsPullback g q p f) [IsAffine S] [IsAffine T] (hS : IsField Γ(S,⊤)) :
    ∃ (ι : Type) (b : ι → Γ(T,⊤)), ∀ U : X.Opens, IsAffineOpen U →
      RingExpansion (g.app U) (fun i => coeff q (g ⁻¹ᵁ U) (b i)) := by
  let _ := hS.toField
  let _ := (coeff f ⊤).hom.toAlgebra
  let E := Module.Free.chooseBasis Γ(S,⊤) Γ(T,⊤)
  refine ⟨_,E,?_⟩
  intro U hU
  have h : IsPushout (coeff p U) (coeff f ⊤) (g.app U) (coeff q (g ⁻¹ᵁ U)) := by
    rw [g.app_eq_appLE]
    have ht : (⊤ : T.Opens) ≤ f ⁻¹ᵁ ⊤ := by simp
    have hu : U ≤ p ⁻¹ᵁ ⊤ := by simp
    have hy : g ⁻¹ᵁ U = g ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp
    exact (isIso_pushoutSection_iff H ht hu hy).mp
      (isIso_pushoutSection_of_isAffineOpen H ht hu hy (isAffineOpen_top S) (isAffineOpen_top T) hU)
  exact ringExpansion_of_pushout h E

theorem spec_isField (k : Type) [Field k] : IsField Γ(sp k,⊤) :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField k)

end
end MSPN.BaseSections

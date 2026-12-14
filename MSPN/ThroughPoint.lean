import MSPN.AssociatedCuts
import MSPN.FiberRestriction
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Choosing hyperplanes through one closed base point -/
namespace MSPN.SheafCuts
open AlgebraicGeometry CategoryTheory IsLocalRing Module
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence
open scoped Classical
noncomputable section

section
variable {R : Type} [CommRing R] [IsLocalRing R]

def directions (I : Ideal R) : Submodule (ResidueField R) (CotangentSpace R) :=
  Submodule.span _ ((maximalIdeal R).toCotangent '' {a : maximalIdeal R | a.val ∈ I})

theorem directions_mono {I J : Ideal R} (h : I ≤ J) : directions I ≤ directions J :=
  Submodule.span_mono (Set.image_mono (fun _ ha => h ha))

theorem directions_full [IsNoetherianRing R] {I : Ideal R} (h : I ≤ maximalIdeal R)
    (hd : directions I = ⊤) : I = maximalIdeal R := by
  refine le_antisymm h ?_
  intro r hr
  let T : Submodule R (maximalIdeal R) := Submodule.comap (maximalIdeal R).subtype I
  have htop : T = ⊤ := top_unique (by
    rw [← CotangentSpace.span_image_eq_top_iff.mp hd]
    exact Submodule.span_le.mpr fun _ ha => ha)
  exact show (⟨r,hr⟩ : maximalIdeal R) ∈ T from htop.symm ▸ Submodule.mem_top

end

variable {X B : Scheme.{0}} {D : B.Line} {y : B}

/-- The linear system through y. Separating the point from any
other point and separating tangent directions are the only two
very-ampleness properties used by the selection argument. -/
structure Through (D : B.Line) (y : B) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module (ResidueField (O y)) V]
  s : V → B.Raw
  reg : ∀ v, D.Reg (s v)
  zero : ∀ v, s v y ∈ maximalIdeal (O y)
  jet : V →ₗ[ResidueField (O y)] CotangentSpace (O y)
  jet_eq : ∀ v, jet v = (maximalIdeal (O y)).toCotangent ⟨s v y,zero v⟩
  onto : Function.Surjective jet
  bad : B → Submodule (ResidueField (O y)) V
  proper : ∀ z, z ≠ y → bad z ≠ ⊤
  unit : ∀ z v, v ∉ bad z → IsUnit (s v z)

attribute [instance] Through.add Through.mod

namespace Through
variable (L : Through D y) (p : X ⟶ B) [Infinite (ResidueField (O y))]

theorem choose_step (W : Submodule (ResidueField (O y)) (CotangentSpace (O y)))
    {T : Set X} (hf : T.Finite) (hy : ∀ x ∈ T, p x ≠ y) :
    ∃ v : L.V, (∀ x ∈ T, IsUnit (p.rawMap (L.s v) x)) ∧
      (W ≠ ⊤ → L.jet v ∉ W) := by
  have : Finite T := hf.to_subtype
  by_cases h : W = ⊤
  · obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun x : T => L.bad (p x)) (fun x => L.proper _ (hy x x.property))
    exact ⟨v,fun x hx => (L.unit _ _ (hv ⟨x,hx⟩)).map (p.mapOs x),fun hn => (hn h).elim⟩
  · let Z : Option T → Submodule (ResidueField (O y)) L.V
      | none => W.comap L.jet
      | some x => L.bad (p x)
    have hz : ∀ i, Z i ≠ ⊤ := by
      rintro (_|x)
      · intro he
        apply h
        apply top_unique
        intro a _
        obtain ⟨v,rfl⟩ := L.onto a
        exact show v ∈ Z none from he.symm ▸ Submodule.mem_top
      · exact L.proper _ (hy x x.property)
    obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top Z hz
    exact ⟨v,fun x hx => (L.unit _ _ (hv (some ⟨x,hx⟩))).map (p.mapOs x),
      fun _ => hv none⟩

end Through
end
end MSPN.SheafCuts

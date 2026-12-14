import MSPN.Specializes

/-! # Algebraic points from one affine chart -/
namespace MSPN
open Filter OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {X : Scheme.{0}} {π : X ⟶ sp ℚ} {y : X}

structure AffineModel (u : Ultrafilter ι) (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] {X : Scheme.{0}} (y : X) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra ℚ A]
  j : sp A ⟶ X
  [imm : IsOpenImmersion j]
  r : A →ₐ[ℚ] Ultrafield u F
  point : supp (spMap r.toRingHom ≫ j) = y
  m : ℕ
  a : Fin m → A
  gen : Algebra.adjoin ℚ (Set.range a) = ⊤

attribute [instance] AffineModel.ring AffineModel.algebra AffineModel.imm

namespace AffineModel
variable (M : AffineModel u F y)

/-- Realization requires equalities on a single large set of indices. -/
def Realizes (x : ι → AlgPt π) : Prop :=
  ∃ v : ∀ i, M.A → F i,
    (∀ a, Ultrafield.mk (fun i => v i a) = M.r a) ∧
    ∀ᶠ i in u, ∃ (s : M.A →ₐ[ℚ] F i) (φ : F i →ₐ[ℚ] AlgebraicClosure ℚ),
      (∀ a, s a = v i a) ∧ (x i).val = spMap (φ.toRingHom.comp s.toRingHom) ≫ M.j

theorem specializes {x : ι → AlgPt π} (h : M.Realizes x) : AffinelySpecializes u F x y := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨M.A,M.ring,M.j,M.imm,M.r.toRingHom,v,M.point,hv,?_⟩
  filter_upwards [he] with i hi
  obtain ⟨s,φ,hs,hx⟩ := hi
  exact ⟨s.toRingHom,φ,hs,hx⟩

private theorem overQ (v : sp (AlgebraicClosure ℚ) ⟶ sp ℚ) :
    v = spMap (algebraMap ℚ (AlgebraicClosure ℚ)) := by
  obtain ⟨w,rfl⟩ := Spec.map_surjective v
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (Subsingleton.elim _ _)

theorem realize_of_transfer (π : X ⟶ sp ℚ)
    (transfer : ∃ v : ∀ i, M.A → F i, (∀ a, Ultrafield.mk (fun i => v i a) = M.r a) ∧
      ∀ᶠ i in u, ∃ s : M.A →ₐ[ℚ] F i, ∀ a, s a = v i a) :
    ∃ x : ι → AlgPt π, M.Realizes x := by
  obtain ⟨v,hv,he⟩ := transfer
  let φ : ∀ i, F i →ₐ[ℚ] AlgebraicClosure ℚ := fun i => IsAlgClosed.lift
  let f := fun i (s : M.A →ₐ[ℚ] F i) =>
    (⟨spMap ((φ i).toRingHom.comp s.toRingHom) ≫ M.j, overQ _⟩ : AlgPt π)
  obtain ⟨i,s,_⟩ := he.exists
  let _ : Nonempty (AlgPt π) := ⟨f i s⟩
  let p := fun j => ∃ s : M.A →ₐ[ℚ] F j, ∀ a, s a = v j a
  let x := fun j => if h : p j then f j h.choose else Classical.arbitrary _
  refine ⟨x,v,hv,?_⟩
  filter_upwards [he] with j hj
  refine ⟨hj.choose,φ j,hj.choose_spec,?_⟩
  rw [show x j = f j hj.choose from dite_eq_left hj]

end AffineModel
end
end MSPN

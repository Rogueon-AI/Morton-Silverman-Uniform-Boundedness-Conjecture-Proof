import MSPN.AffineModel
import MSPN.AffineTransfer
import MSPN.TupleTransfer

/-! # Simultaneous realization and rational recovery on affine charts -/
namespace MSPN.AffineModel
open Filter OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section
variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {X : Scheme.{0}} {y : X} {α : Type} [Fintype α] {n : α → ℕ}

theorem charts (M : AffineModel u F y) (π : X ⟶ sp ℚ)
    (t : ∀ i, ∀ j, MSPN.Pt (F i) (n j))
    (h : PointField.Birational (fun j => upoint u (fun i => t i j)) (fun k => M.r (M.a k))) :
    ∃ x : ι → AlgPt π, M.Realizes x ∧ AffinelySpecializes u F x y ∧
      ∀ᶠ i in u, Nonempty (PointField.Chart (x i) (t i)) := by
  obtain ⟨x,hx⟩ := M.realize_of_transfer π (affine_transfer M.a M.gen M.r)
  refine ⟨x,hx,M.specializes hx,?_⟩
  obtain ⟨v,hv,he⟩ := hx
  have hh := PointField.birational_transfer (u := u) t (fun i j => v i (M.a j))
    (by simpa only [hv] using h)
  filter_upwards [he,hh] with i hi ht
  obtain ⟨s,φ,hs,eq⟩ := hi
  have h' : PointField.Birational (t i) (fun j => s (M.a j)) := by simpa only [hs] using ht
  exact ⟨⟨M.A,M.j,φ,s,eq.symm,M.m,M.a,M.gen,h'.1,h'.2⟩⟩

end
end MSPN.AffineModel

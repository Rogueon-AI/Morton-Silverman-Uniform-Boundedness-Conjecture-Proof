import MSPN.Specializes
import MSPN.RatioTransfer
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Simultaneous specialization of an affine point

Represent the finitely many generator values independently. The ideal of
relations has a finite generating set, so all relations hold together on
one member of the ultrafilter. At exceptional indices a chosen polynomial
representative gives values without requiring any rational point.
-/
namespace MSPN
open Filter MvPolynomial OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {A : Type} [CommRing A] [Algebra ℚ A] {m : ℕ}

/-- Simultaneous specialization from compatible maps on a Noetherian
presentation. The coordinate values need agree with the chosen lifts
only on the member of the ultrafilter where the relations all hold. -/
theorem affine_transfer_of_presentation {B : Type} [CommRing B] [Algebra ℚ B]
    [IsNoetherianRing B] (π : B →ₐ[ℚ] A) (hπ : Function.Surjective π)
    (r : A →ₐ[ℚ] Ultrafield u F) (f : ∀ i, B →ₐ[ℚ] F i)
    (ev : ∀ p, Ultrafield.mk (fun i => f i p) = r (π p)) :
    ∃ v : ∀ i, A → F i, (∀ x, Ultrafield.mk (fun i => v i x) = r x) ∧
      ∀ᶠ i in u, ∃ s : A →ₐ[ℚ] F i, (∀ x, s x = v i x) ∧ s.comp π = f i := by
  let I := RingHom.ker π.toRingHom
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian I
  have he : ∀ᶠ i in u, ∀ p : T, f i p.val = 0 := by
    apply eventually_all.mpr
    intro p
    have hz : π p.val = 0 := by
      change p.val ∈ I
      rw [← hT]
      exact Ideal.subset_span p.property
    apply (Ultrafield.mk_eq_zero (u := u) (x := fun i => f i p.val)).mp
    rw [ev,hz,map_zero]
  choose p hp using fun x => hπ x
  refine ⟨fun i x => f i (p x),fun x => (ev (p x)).trans (congrArg r (hp x)),?_⟩
  filter_upwards [he] with i hi
  have hk : I ≤ RingHom.ker (f i).toRingHom := by
    rw [← hT]
    exact Ideal.span_le.mpr fun z hz => hi ⟨z,hz⟩
  refine ⟨AlgHom.liftOfSurjective π hπ (f i) hk,?_,AlgHom.liftOfSurjective_comp ..⟩
  intro x
  rw [← AlgHom.liftOfSurjective_apply π hπ (f i) hk (p x),hp]

/-- Prescribe arbitrary representatives of the generator values.
They become exactly the values of the specialized algebra map on
one member of the ultrafilter. -/
theorem affine_transfer_with {α : Type} [Finite α] (a : α → A)
    (gen : Algebra.adjoin ℚ (Set.range a) = ⊤) (r : A →ₐ[ℚ] Ultrafield u F)
    (b : ∀ i, α → F i) (hb : ∀ j, Ultrafield.mk (fun i => b i j) = r (a j)) :
    ∃ v : ∀ i, A → F i, (∀ x, Ultrafield.mk (fun i => v i x) = r x) ∧
      ∀ᶠ i in u, ∃ s : A →ₐ[ℚ] F i, (∀ x, s x = v i x) ∧ ∀ j, s (a j) = b i j := by
  let π : MvPolynomial α ℚ →ₐ[ℚ] A := aeval a
  have hπ : Function.Surjective π := by
    unfold π
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  let f : ∀ i, MvPolynomial α ℚ →ₐ[ℚ] F i := fun i => aeval (b i)
  have comm : aeval (uvec u b) = r.comp π := by
    ext j
    simp only [π,AlgHom.comp_apply,aeval_X]
    exact hb j
  have ev (p) : Ultrafield.mk (fun i => f i p) = r (π p) :=
    (PointField.mk_aeval u b p).trans (DFunLike.congr_fun comm p)
  obtain ⟨v,hv,hs⟩ := affine_transfer_of_presentation π hπ r f ev
  refine ⟨v,hv,?_⟩
  filter_upwards [hs] with i hi
  obtain ⟨s,hv,he⟩ := hi
  refine ⟨s,hv,fun j => ?_⟩
  simpa only [π,f,AlgHom.comp_apply,aeval_X] using DFunLike.congr_fun he (X j)

theorem affine_transfer (a : Fin m → A) (gen : Algebra.adjoin ℚ (Set.range a) = ⊤)
    (r : A →ₐ[ℚ] Ultrafield u F) :
    ∃ v : ∀ i, A → F i, (∀ x, Ultrafield.mk (fun i => v i x) = r x) ∧
      ∀ᶠ i in u, ∃ s : A →ₐ[ℚ] F i, ∀ x, s x = v i x := by
  obtain ⟨v,hv,he⟩ := affine_transfer_with a gen r (fun i j => Ultrafield.rep (r (a j)) i)
    (fun j => Ultrafield.mk_rep _)
  exact ⟨v,hv,he.mono fun _ ⟨s,hs,_⟩ => ⟨s,hs⟩⟩

theorem affine_transfer_finiteType [ht : Algebra.FiniteType ℚ A]
    (r : A →ₐ[ℚ] Ultrafield u F) :
    ∃ v : ∀ i, A → F i, (∀ x, Ultrafield.mk (fun i => v i x) = r x) ∧
      ∀ᶠ i in u, ∃ s : A →ₐ[ℚ] F i, ∀ x, s x = v i x := by
  obtain ⟨S,hS⟩ := ht.out
  let a := fun j : S => j.val
  have hg : Algebra.adjoin ℚ (Set.range a) = ⊤ := by
    have eq : Set.range a = (S : Set A) := by
      ext x
      exact ⟨by rintro ⟨j,rfl⟩; exact j.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    rwa [eq]
  obtain ⟨v,hv,he⟩ := affine_transfer_with a hg r (fun i j => Ultrafield.rep (r (a j)) i)
    (fun j => Ultrafield.mk_rep _)
  exact ⟨v,hv,he.mono fun _ ⟨s,hs,_⟩ => ⟨s,hs⟩⟩

end
end MSPN

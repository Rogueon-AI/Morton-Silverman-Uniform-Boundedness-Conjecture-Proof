import MSPN.ClopenCut
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Isolating a fiber using the cotangent space

The final base section need not be zero-dimensional everywhere. At one
closed point it is enough that its equations span the ambient cotangent
space. Nakayama then identifies the stalk on the section as a field.
The singleton is open and closed, as is its full inverse image.
-/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open scoped Classical
noncomputable section

theorem field_of_cotangent_span {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    (f : R →+* S) (hf : Function.Surjective f) (s : Set (maximalIdeal R))
    (hs : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' s) = ⊤)
    (hz : ∀ a ∈ s, f a.val = 0) : IsField S := by
  have span := CotangentSpace.span_image_eq_top_iff.mp hs
  have hall (x : maximalIdeal R) : f x.val = 0 := by
    have hx : x ∈ Submodule.span R s := by rw [span]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem a ha => exact hz a ha
    | zero => exact map_zero f
    | add a b _ _ ha hb =>
      change f (a.val + b.val) = 0
      rw [map_add,ha,hb,zero_add]
    | smul a b _ hb =>
      change f (a * b.val) = 0
      rw [map_mul,hb,mul_zero]
  rw [isField_iff_maximalIdeal_eq,eq_bot_iff]
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  have hx : x ∈ maximalIdeal R := fun h => hy (h.map f)
  exact hall ⟨x,hx⟩

variable {B D Z : Scheme.{0}}

/-- In a Noetherian scheme a closed point with field stalk is isolated.
No global irreducibility or reducedness assumption is used. -/
theorem clopen_of_field_stalk [AlgebraicGeometry.IsNoetherian D] (p : D)
    (hc : IsClosed ({p} : Set D)) (hf : IsField (D.presheaf.stalk p)) :
    IsClopen ({p} : Set D) := by
  have uniq : Subsingleton (PrimeSpectrum (D.presheaf.stalk p)) := by
    let _ := hf.toField
    infer_instance
  have hgen (x : D) (h : x ⤳ p) : x = p := by
    have hm : x ∈ Set.range (D.fromSpecStalk p) := by
      rw [Scheme.range_fromSpecStalk]
      exact h
    obtain ⟨y,rfl⟩ := hm
    rw [uniq.elim y (closedPoint _),Scheme.fromSpecStalk_closedPoint]
  have he : irreducibleComponent p = {p} := by
    have h := isIrreducible_irreducibleComponent (x := p)
    have g := h.isGenericPoint_genericPoint isClosed_irreducibleComponent
    have hp := hgen _ (g.specializes mem_irreducibleComponent)
    rw [← isGenericPoint_def.mp g,hp,hc.closure_eq]
  obtain ⟨U,hU,⟨x,hx⟩,hs⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    _ (irreducibleComponent_mem_irreducibleComponents p)
  rw [he] at hs
  obtain rfl : x = p := hs hx
  exact ⟨hc,(Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr hx)) ▸ hU⟩

/-- Apply the isolated-point criterion to the base intersection D in B. -/
theorem clopen_cut [IsLocallyNoetherian B] [AlgebraicGeometry.IsNoetherian D]
    (j : D ⟶ B) [IsClosedImmersion j] (p : D) (hc : IsClosed ({p} : Set D))
    (s : Set (maximalIdeal (B.presheaf.stalk (j p))))
    (hs : Submodule.span (ResidueField (B.presheaf.stalk (j p)))
      ((maximalIdeal _).toCotangent '' s) = ⊤)
    (hz : ∀ a ∈ s, j.stalkMap p a.val = 0) :
    IsClopen ({p} : Set D) :=
  clopen_of_field_stalk p hc (field_of_cotangent_span (j.stalkMap p).hom
    (j.stalkMap_surjective p) s hs hz)

variable (g : Z ⟶ D) (p : D)

/-- The entire fiber as an open subspace of the last cut. -/
def isolatedFiber (hp : IsClopen ({p} : Set D)) : Z.Opens :=
  ⟨g ⁻¹' {p},hp.2.preimage g.continuous⟩

theorem isolatedFiber_closed (hp : IsClopen ({p} : Set D)) :
    IsClosed (X := Z) (isolatedFiber g p hp) :=
  hp.1.preimage g.continuous

variable {X : Scheme.{0}} {b : ℕ} (i : Z ⟶ X) (M : Z.Modules)

theorem Flag.isolated_surjective (S : Flag X b) (hv : S.Vanishing)
    (e : S.F b 0 ≅ (Scheme.Modules.pushforward i).obj M) (hp : IsClopen ({p} : Set D)) :
    Function.Surjective (fun x : Γ(S.F 0 0,⊤) =>
      finalRestriction i M (isolatedFiber g p hp) e ((S.restriction b).app ⊤ x)) :=
  Flag.clopen_surjective i M _ S hv e (isolatedFiber_closed g p hp)

open OAI.NumberTheory.Vojta

/-- Apply the criterion to the inverse image in Z of a closed point of
the cut D, using local equations in the ambient base B. The spanning
condition is in the cotangent space over the residue field. -/
theorem Flag.isolated_basis_matrix [IsLocallyNoetherian B] [AlgebraicGeometry.IsNoetherian D]
    (j : D ⟶ B) [IsClosedImmersion j] (hc : IsClosed ({p} : Set D))
    (s : Set (maximalIdeal (B.presheaf.stalk (j p))))
    (hs : Submodule.span (ResidueField (B.presheaf.stalk (j p)))
      ((maximalIdeal _).toCotangent '' s) = ⊤)
    (hz : ∀ a ∈ s, j.stalkMap p a.val = 0)
    (S : Flag X b) (hv : S.Vanishing)
    (e : S.F b 0 ≅ (Scheme.Modules.pushforward i).obj M)
    {K α ι : Type} [Field K] [Fintype ι] (π : X ⟶ sp K) :
    let U := isolatedFiber g p (clopen_cut j p hc s hs hz)
    letI := globals π (S.F 0 0)
    letI := sectionsOver i M U π
    ∀ v : α → Γ(S.F 0 0,⊤), Submodule.span K (Set.range v) = ⊤ →
      ∀ φ : Γ(M,U) ≃ₗ[K] (ι → K),
        ∃ f : ι → α, (Matrix.of (fun k => φ (finalRestriction i M U e
          ((S.restriction b).app ⊤ (v (f k)))))).det ≠ 0 :=
  Flag.clopen_basis_matrix i M _ S hv e
    (isolatedFiber_closed g p (clopen_cut j p hc s hs hz)) π

end
end MSPN.SheafCuts

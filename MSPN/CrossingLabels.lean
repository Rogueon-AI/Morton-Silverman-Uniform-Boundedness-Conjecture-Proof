import MSPN.OpenPolarization
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.RegularParameters

/-!
# Split a geometric SNC boundary into the labels used for vertical correction

Over a field the labels admit a finite splitting into disjoint irreducible
pieces. Their product is the reduced boundary ideal, so the stalkwise
parameter equation applies to that very product.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {X B : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
  [CompactSpace X] {D : Set X}

theorem crossing_labels (h : SNC π D) :
    ∃ (c : ℕ) (I : Fin c → X.IdealSheafData) (η : Fin c → X),
      CartierLabels I η ∧ (∀ x : X, Crossing ((∏ i, I i).stalk x)) ∧
      D = ⋃ i, ((I i).support : Set X) := by
  have hp := h.parameterSNC
  obtain ⟨ι,J,hs,hsup⟩ := h
  obtain ⟨c,I,p,hi,hir,split⟩ := hs.split
  have mem (x : X) : x ∈ D ↔ ∃ i, x ∈ (I i).support := by
    rw [hsup]
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨i,_,he⟩ := (split.mem_iff j x).mp hj
      exact ⟨i,he⟩
    · rintro ⟨i,he⟩
      exact ⟨p i,(split.mem_iff _ _).mpr ⟨i,rfl,he⟩⟩
  rw [boundaryIdeal_eq_prod hi mem] at hp
  exact ⟨c,I,_,hi.cartierLabels hir,hp,Set.ext fun x =>
    (mem x).trans Set.mem_iUnion.symm⟩

/-- A simple normal crossing inverse boundary and an isomorphism over
the boundary complement suffice, with no choice of global labels required. -/
theorem OpenPolarization.of_snc {p : X ⟶ B} {Δ : B.Line} {O I : X.Line} {Q : ℕ}
    {δ : B.Raw} (reg : Δ.Reg δ) (nonzero : ∃ x, IsUnit (δ x))
    (snc : SNC π (X.unitOpen (p.rawMap δ) : Set X)ᶜ)
    (polarization : let U := X.unitOpen (p.rawMap δ)
      (U.ι.lineMap (O^Q)).Isomorphic (U.ι.lineMap I)) :
    Nonempty (OpenPolarization p Δ O I Q) := by
  obtain ⟨c,J,η,hj,hx,he⟩ := crossing_labels snc
  exact ⟨⟨c,J,η,hj,hx,δ,reg,nonzero,he,polarization⟩⟩

/-- The same construction with the boundary written on the base. -/
theorem OpenPolarization.of_preimage {p : X ⟶ B} {Δ : B.Line} {O I : X.Line} {Q : ℕ}
    {δ : B.Raw} (reg : Δ.Reg δ) (nonzero : ∃ x, IsUnit (δ x))
    (snc : SNC π (p ⁻¹' (B.unitOpen δ : Set B)ᶜ))
    (polarization : let U := p ⁻¹ᵁ B.unitOpen δ
      (U.ι.lineMap (O^Q)).Isomorphic (U.ι.lineMap I)) :
    Nonempty (OpenPolarization p Δ O I Q) := by
  have eq := reg.preimage_unitOpen p
  apply of_snc (π := π) reg nonzero
  · rw [← eq]
    exact snc
  · rw [← eq]
    exact polarization

end
end MSPN

import MSPN.FieldForms
import MSPN.GraphExtension

/-! # Descent of a polarized marked scheme to the field of its equations -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry MvPolynomial SectionGluing
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K F I : Type} [Field K] [Field F] {E : Subfield K} {q d R : ℕ}
  {X T : Scheme.{0}}

open Filter
variable {ι : Type} {U : Ultrafilter ι} {A : ι → Type} [∀ i, Field (A i)]
local notation "L" => Ultrafield U A

set_option maxHeartbeats 1300000 in
theorem field_descent [CharZero F] [IsIntegral X] (π : X ⟶ Sp L)
    (φ : X ⟶ PSpace (Fin (q+1))) (p : I → X.pt L)
    (over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id L)
    (dense : DenseRange fun i => (p i).support)
    (z : I → Pt L q) (he : ∀ i, PSpace.Rep (φ.pt (p i)) (z i).rep)
    {W : Set (Pt L q)} (hz : closure (Set.range z) = W) {g₀ : Pt L q → Pt L q}
    {S : Set L} (P : Polarization W g₀ S d)
    (G : X ⟶ X) (hg : G ≫ π = π) (step : I → I) (hs : ∀ i, G.pt (p i) = p (step i))
    (hd : ∀ i, g₀ (z i) = z (step i))

    [IsClosedImmersion (prod.lift π φ)]
    (f : F →+* L) (r : Subfield.closure S →+* F) (hr : f.comp r = (Subfield.closure S).subtype)
    (hi : Ideal.map (MvPolynomial.map (Subfield.closure S).subtype)
        (Ideal.span ((MvPolynomial.map (Subfield.closure S).subtype) ⁻¹' equationsThrough W R)) =
          Ideal.span (supportEquations W)) :
    ∃ (Y : Scheme.{0}) (b : Y ⟶ Sp F) (h : Y ⟶ PSpace (Fin (q+1))) (g : Y ⟶ Y) (u : X ⟶ Y),
      IsIntegral Y ∧ IsProjective b ∧ Mono (prod.lift b h) ∧
      IsPullback u π b (Sp.map f) ∧ u ≫ g = G ≫ u ∧
      ((h.lineMap (PSpace.O1 _))^d).Isomorphic (g.lineMap (h.lineMap (PSpace.O1 _))) ∧
      u ≫ h = φ := by
  let m := prod.lift (π ≫ Sp.map f) φ
  let b := m.imageι ≫ prod.fst
  let h := m.imageι ≫ prod.snd
  let u := m.toImage
  have hb : u ≫ b = π ≫ Sp.map f := by
    rw [show u ≫ b = m.toImage ≫ m.imageι ≫ prod.fst from rfl,← Category.assoc,
      m.toImage_imageι]
    exact prod.lift_fst ..
  have hh : u ≫ h = φ := by
    rw [show u ≫ h = m.toImage ≫ m.imageι ≫ prod.snd from rfl,← Category.assoc,
      m.toImage_imageι]
    exact prod.lift_snd ..
  obtain ⟨hint,hproj,hmono⟩ := field_image_data π (Sp.map f) φ
  have hu := dominant_image_of_integral m
  have hc : IsClosedImmersion (prod.lift b h) := by
    rw [show prod.lift b h = m.imageι from prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)]
    infer_instance
  obtain ⟨g,hg',hp⟩ := field_dynamics π φ p over dense z he hz P G hg step hs hd b h f r hr u hb hh
  refine ⟨m.image,b,h,g,u,hint,hproj,hmono,?_,hg',hp,hh⟩
  apply cartesian_of_equations u π φ b h f r hr hb hh hi
  · rintro Q ⟨⟨k,_,hk⟩,hv⟩
    exact (subst_eq_zero_iff π φ p over dense z he hz hk).mpr hv
  · intro k Q hk hQ eq
    exact ⟨⟨k,hk,hQ⟩,(subst_eq_zero_iff π φ p over dense z he hz hQ).mp eq⟩

end
end MSPN

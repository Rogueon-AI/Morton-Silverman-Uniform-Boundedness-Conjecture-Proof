import MSPN.MainClosure
import OAI.NumberTheory.Vojta.Noetherian
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-! # Criterion for descent of an embedded projective scheme -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {K F ι : Type} [Field K] [Field F] {X T : Scheme.{0}}

theorem field_image_data [IsIntegral X] [Finite ι]
    (π : X ⟶ Sp K) (j : Sp K ⟶ Sp F) (φ : X ⟶ PSpace ι) :
    let m := prod.lift (π ≫ j) φ
    let b := m.imageι ≫ prod.fst
    let h := m.imageι ≫ prod.snd
    IsIntegral m.image ∧ IsProjective b ∧ Mono (prod.lift b h) := by
  let m := prod.lift (π ≫ j) φ
  have he : prod.lift (m.imageι ≫ prod.fst) (m.imageι ≫ prod.snd) = m.imageι :=
    prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)
  refine ⟨integral_image_of_generic m,⟨ι,inferInstance,m.imageι ≫ prod.snd,?_⟩,?_⟩
  · rw [he]
    infer_instance
  · rw [he]
    infer_instance

/-- Use the smooth dense open and schematic dominance under flat base change. -/
theorem reduced_field_pullback [CharZero F] [IsIntegral T]
    (b : T ⟶ Sp F) (j : Sp K ⟶ Sp F) [IsProjective b] :
    AlgebraicGeometry.IsReduced (pullback b j) := by
  have := IsProjective.isProper b
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType b
  have hs : Smooth (b.smoothLocus.ι ≫ b) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => x.property
  have := Opens.isDominant_ι b.dense_smoothLocus_of_perfectField
  have := IsSchemeTheoreticallyDominant.of_isDominant b.smoothLocus.ι
  have sq := (IsPullback.of_hasPullback b.smoothLocus.ι (pullback.fst b j)).paste_vert
    (IsPullback.of_hasPullback b j)
  have hsm := MorphismProperty.of_isPullback (P := @Smooth) sq hs
  have := Smooth.isReduced (pullback.snd b.smoothLocus.ι (pullback.fst b j) ≫
    pullback.snd b j)
  exact IsSchemeTheoreticallyDominant.isReduced
    (pullback.snd b.smoothLocus.ι (pullback.fst b j))

theorem pullback_of_opposite_factor {Y S A : Scheme.{0}}
    (u : X ⟶ T) (π : X ⟶ Y) (b : T ⟶ S) (j : Y ⟶ S)
    (φ : X ⟶ A) (h : T ⟶ A) [Mono (prod.lift π φ)] [Mono (prod.lift b h)]
    (sq : u ≫ b = π ≫ j) (he : u ≫ h = φ)
    (ha : ∃ a : pullback b j ⟶ X, a ≫ π = pullback.snd b j ∧
      a ≫ φ = pullback.fst b j ≫ h) : IsPullback u π b j := by
  obtain ⟨a,hπ,hφ⟩ := ha
  have hau : a ≫ u = pullback.fst b j := by
    rw [← cancel_mono (prod.lift b h)]
    apply prod.hom_ext
    · simp only [Category.assoc,prod.lift_fst,sq]
      rw [← Category.assoc,hπ,pullback.condition]
    · simp only [Category.assoc,prod.lift_snd,he,hφ]
  let v := pullback.lift u π sq
  have h₁ : v ≫ pullback.fst b j = u := pullback.lift_fst ..
  have h₂ : v ≫ pullback.snd b j = π := pullback.lift_snd ..
  have e : v ≫ a = 𝟙 X := by
    rw [← cancel_mono (prod.lift π φ),Category.id_comp]
    apply prod.hom_ext
    · simp only [Category.assoc,prod.lift_fst,hπ,h₂]
    · simp only [Category.assoc,prod.lift_snd,hφ]
      rw [← Category.assoc,h₁,he]
  have e' : a ≫ v = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc,h₁,hau,Category.id_comp]
    · rw [Category.assoc,h₂,hπ,Category.id_comp]
  exact .of_iso_pullback ⟨sq⟩ ⟨v,a,e,e'⟩ h₁ h₂

theorem field_image_pullback
    (π : X ⟶ Sp K) (j : Sp K ⟶ Sp F) (φ : X ⟶ PSpace ι) [Mono (prod.lift π φ)] :
    let m := prod.lift (π ≫ j) φ
    let b := m.imageι ≫ prod.fst
    let h := m.imageι ≫ prod.snd
    (∃ a : pullback b j ⟶ X, a ≫ π = pullback.snd b j ∧
      a ≫ φ = pullback.fst b j ≫ h) → IsPullback m.toImage π b j := by
  let m := prod.lift (π ≫ j) φ
  let b := m.imageι ≫ prod.fst
  let h := m.imageι ≫ prod.snd
  have hm : Mono (prod.lift b h) := by
    rw [show prod.lift b h = m.imageι from prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)]
    infer_instance
  refine pullback_of_opposite_factor m.toImage π b j φ h ?_ ?_
  · rw [show b = m.imageι ≫ prod.fst from rfl,← Category.assoc,m.toImage_imageι]
    exact prod.lift_fst ..
  · rw [show h = m.imageι ≫ prod.snd from rfl,← Category.assoc,m.toImage_imageι]
    exact prod.lift_snd ..

end
end MSPN

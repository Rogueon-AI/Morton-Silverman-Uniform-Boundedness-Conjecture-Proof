import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! # Descending a polarized endomorphism from a dominant test scheme -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
noncomputable section

variable {X T : Scheme.{0}} {F ι : Type} [Field F] {d : ℕ}

theorem image_endomorphism [AlgebraicGeometry.IsReduced T]
    (b : T ⟶ Sp F) (h : T ⟶ PSpace ι) [IsClosedImmersion (prod.lift b h)]
    (u : X ⟶ T) [IsDominant u] (G : X ⟶ X) (hb : G ≫ u ≫ b = u ≫ b)
    {t : ι → T.Raw} (gen : ((h.lineMap (PSpace.O1 _))^d).Generates t)
    (he : u ≫ gen.hom = G ≫ u ≫ h) :
    ∃ g : T ⟶ T, u ≫ g = G ≫ u ∧
      ((h.lineMap (PSpace.O1 _))^d).Isomorphic (g.lineMap (h.lineMap (PSpace.O1 _))) := by
  let i := prod.lift b h
  let j := prod.lift b gen.hom
  have eq : u ≫ j = G ≫ u ≫ i := by
    apply prod.hom_ext
    · simp only [j,i,Category.assoc,prod.lift_fst,hb]
    · simp only [j,i,Category.assoc,prod.lift_snd,he]
  have hr : Set.range j ⊆ Set.range i := by
    rintro _ ⟨y,rfl⟩
    apply closure_minimal _ (i.isClosedEmbedding.isClosed_range.preimage j.continuous)
      (u.denseRange y)
    rintro _ ⟨x,rfl⟩
    exact ⟨u (G x),congrArg (fun a : X ⟶ Sp F ⨯ PSpace ι => a x) eq.symm⟩
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced j i hr
  refine ⟨g,?_,?_⟩
  · rw [← cancel_mono i,Category.assoc,hg,eq,Category.assoc]
  · have ht : g ≫ h = gen.hom := by
      simpa only [i,j,Category.assoc,prod.lift_snd] using congrArg (fun a => a ≫ prod.snd) hg
    rw [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,ht]
    exact gen.hom_lineMap.symm

end
end MSPN

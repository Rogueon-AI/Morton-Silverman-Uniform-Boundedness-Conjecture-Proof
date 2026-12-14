import MSPN.MainClosure
import OAI.NumberTheory.Vojta.Noetherian

/-!
# Scheme-theoretic image over a flat monomorphism

An immersion into the generic fiber which is closed there is recovered
exactly after pulling its scheme-theoretic image back to that fiber.
No separatedness assumption on the ambient morphism is necessary.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {X B T Z : Scheme.{0}}

/-- A closed subscheme of the pullback is recovered from its image. -/
theorem generic_image (m : Z ⟶ X) (r : Z ⟶ T) (p : X ⟶ B) (w : T ⟶ B)
    [Mono w] [Flat w] [QuasiCompact m] (h : m ≫ p = r ≫ w)
    (hc : IsClosedImmersion (pullback.lift m r h)) :
    IsPullback m.toImage r (m.imageι ≫ p) w := by
  have e : m.toImage ≫ m.imageι ≫ p = r ≫ w := by
    rw [← Category.assoc,m.toImage_imageι,h]
  apply IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ e
  let a := pullback.fst (m.imageι ≫ p) w
  let b := pullback.snd (m.imageι ≫ p) w
  let j : pullback (m.imageι ≫ p) w ⟶ pullback p w :=
    pullback.lift (a ≫ m.imageι) b (by rw [Category.assoc]; exact pullback.condition)
  have hj : j ≫ pullback.fst p w = a ≫ m.imageι := pullback.lift_fst ..
  have : Mono a := by unfold a; infer_instance
  have : Mono j := mono_of_mono_fac hj
  have he : pullback.lift m.toImage r e ≫ j = pullback.lift m r h := by
    apply pullback.hom_ext
    · rw [Category.assoc,hj]
      simp [a,pullback.lift_fst_assoc,pullback.lift_fst]
    · simp [j,b,pullback.lift_snd]
  have : IsClosedImmersion (pullback.lift m.toImage r e ≫ j) := he.symm ▸ hc
  exact IsClosedImmersion.of_comp _ j

variable {K ι : Type} [Field K] [Finite ι]

/-- The closure of a projective embedding over a field has precisely the
prescribed fiber at the flat monomorphism from that field. -/
theorem projective_generic_image (r : Z ⟶ Sp K) [IsIntegral Z] [IsProjective r]
    (w : Sp K ⟶ B) [Mono w] [Flat w] (s : Z ⟶ PSpace ι)
    [hs : IsClosedImmersion (prod.lift r s)] :
    let m := prod.lift (r ≫ w) s
    IsPullback m.toImage r (m.imageι ≫ prod.fst) w := by
  let m := prod.lift (r ≫ w) s
  let p : B ⨯ PSpace ι ⟶ B := prod.fst
  have := IsProjective.isProper r
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType r
  have h : m ≫ p = r ≫ w := prod.lift_fst ..
  refine generic_image m r p w h ?_
  let j := prod.lift (pullback.snd p w) (pullback.fst p w ≫ prod.snd)
  refine IsClosedImmersion.of_comp_sep _ j (pullback.snd p w) prod.fst (prod.lift_fst ..) ?_
  have he : pullback.lift m r h ≫ j = prod.lift r s := by
    apply prod.hom_ext
    · simp [j,pullback.lift_snd]
    · simp [j,pullback.lift_fst_assoc,m]
  rw [he]
  exact hs

end
end MSPN

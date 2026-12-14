import MSPN.GenericImage

/-!
# Projective closure carrying two prescribed maps

Add an auxiliary projective embedding of the generic fiber to the two
coordinates of the graph. The auxiliary projection witnesses that the
map into the ambient fiber is a closed immersion. The scheme-theoretic
image therefore preserves the whole fiber and both coordinate maps.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {B Z A : Scheme.{0}} {K ι : Type} [Field K] [Finite ι]

omit [Finite ι] in
theorem generic_image_of_embedding (r : Z ⟶ Sp K) [IsProjective r]
    (w : Sp K ⟶ B) [Mono w] [Flat w] (p : A ⟶ B) [IsSeparated p]
    (m : Z ⟶ A) (h : m ≫ p = r ≫ w) (e : A ⟶ PSpace ι)
    (he : IsClosedImmersion (prod.lift r (m ≫ e))) :
    IsPullback m.toImage r (m.imageι ≫ p) w := by
  have := IsProjective.isProper r
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType r
  refine generic_image m r p w h ?_
  let j := prod.lift (pullback.snd p w) (pullback.fst p w ≫ e)
  refine IsClosedImmersion.of_comp_sep _ j (pullback.snd p w) prod.fst (prod.lift_fst ..) ?_
  have eq : pullback.lift m r h ≫ j = prod.lift r (m ≫ e) := by
    apply prod.hom_ext
    · simp [j,pullback.lift_snd]
    · simp [j,pullback.lift_fst_assoc]
  rw [eq]
  exact he

theorem generic_closure_graph (r : Z ⟶ Sp K) [IsIntegral Z] [IsProjective r]
    (w : Sp K ⟶ B) [Mono w] [Flat w] (s t : Z ⟶ PSpace ι) :
    ∃ (X : Scheme.{0}) (p : X ⟶ B) (S T : X ⟶ PSpace ι) (i : Z ⟶ X),
      IsIntegral X ∧ IsProjective p ∧ IsPullback i r p w ∧
      i ≫ S = s ∧ i ≫ T = t := by
  obtain ⟨κ,hκ,u,hu⟩ := IsProjective.embedding (f := r)
  let A := ((B ⨯ PSpace κ) ⨯ PSpace ι) ⨯ PSpace ι
  let p : A ⟶ B := prod.fst ≫ prod.fst ≫ prod.fst
  let E : A ⟶ PSpace κ := prod.fst ≫ prod.fst ≫ prod.snd
  let S : A ⟶ PSpace ι := prod.fst ≫ prod.snd
  let T : A ⟶ PSpace ι := prod.snd
  let m := prod.lift (prod.lift (prod.lift (r ≫ w) u) s) t
  have hp : IsProjective p := by unfold p A; infer_instance
  have := IsProjective.isProper p
  have h : m ≫ p = r ≫ w := by simp [m,p]
  have he : m ≫ E = u := by simp [m,E]
  have hs : m ≫ S = s := by simp [m,S]
  have ht : m ≫ T = t := by simp [m,T]
  have fiber := generic_image_of_embedding r w p m h E (by rw [he]; exact hu)
  refine ⟨m.image,m.imageι ≫ p,m.imageι ≫ S,m.imageι ≫ T,m.toImage,
    integral_image_of_generic m,IsProjective.comp_isClosedImmersion _ _,fiber,?_,?_⟩
  · rw [← Category.assoc,m.toImage_imageι,hs]
  · rw [← Category.assoc,m.toImage_imageι,ht]

end
end MSPN

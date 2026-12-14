import MSPN.NormalModel
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image

/-!
# Resolve over the field of definition and form the adjoints after base change

On the new source, the dense chart shared with the integral target gives
irreducibility. Smoothness supplies reducedness. Thus the argument does
not need a separate descent theorem for geometric integrality.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open BirationalSystems
open scoped Classical Topology
noncomputable section

theorem integral_of_reduced_birat {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    [IsIntegral Y] {f : X ⟶ Y} (hf : Birat f) : IsIntegral X := by
  obtain ⟨U,i,_,_,_,_⟩ := hf
  have : Nonempty U := (i ≫ f).denseRange.nonempty
  have := isIntegral_of_isOpenImmersion (i ≫ f)
  have := irreducibleSpace_of_isDominant i
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable {N d D : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {F : Type} [Field F] [CharZero F] {T : Scheme.{0}} [IsIntegral T]

theorem NormalModel.base_resolution (M : NormalModel C) (b : T ⟶ Sp F) [IsProjective b]
    (j : Sp (LimitField s) ⟶ Sp F) (u : M.X ⟶ T) (sq : IsPullback u M.π b j) :
    ∃ (Z : Scheme.{0}) (f : Z ⟶ T) (R : ResolutionChart M.π M.H) (l : R.Y ⟶ Z),
      IsIntegral Z ∧ IsProjective (f ≫ b) ∧ IsPullback l (R.f ≫ M.π) (f ≫ b) j ∧
      l ≫ f = R.f ≫ u ∧ ∃ W : Z.Opens, (W : Set Z).Nonempty ∧ Mono (W.ι ≫ f) := by
  have := M.V.base
  have := M.V.proper
  have := IsProjective.isProper b
  obtain ⟨Z,f,hf⟩ := exists_resolves b isClosed_empty (Set.empty_ne_univ (α := T))
  have := hf.integral
  have := hf.projective
  have := IsProjective.isProper (f ≫ b)
  have := IsProper.of_comp f b
  have : Flat u := MorphismProperty.of_isPullback sq.flip inferInstance
  let Y := pullback f u
  let g : Y ⟶ M.X := pullback.snd f u
  let l : Y ⟶ Z := pullback.fst f u
  have cart : IsPullback l g f u := IsPullback.of_hasPullback f u
  have fiber := cart.paste_vert sq
  have bir : Birat g := hf.birat.baseChange cart
  have : IsProjective (g ≫ M.π) := MorphismProperty.of_isPullback fiber hf.projective
  have : Smooth (g ≫ M.π) := MorphismProperty.of_isPullback fiber hf.snc.smooth
  have := Smooth.isReduced (g ≫ M.π)
  have := integral_of_reduced_birat bir
  have := IsProjective.isProper (g ≫ M.π)
  have := IsProper.of_comp g M.π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (g ≫ M.π)
  obtain ⟨t,ht,hg⟩ := ((eventually_gt_atTop 0).and
    (eventually_generated (f := g) M.V.ample (canonical (g ≫ M.π)))).exists
  obtain ⟨y,hy⟩ := bir.dense_preimage_isoLocus.nonempty
  obtain ⟨v,hv,hvy⟩ := hg y hy
  obtain ⟨r,hr,hry⟩ := M.V.free (g y)
  obtain ⟨A,a,eA,ha,hya,hA⟩ := frame_at hv hvy
  obtain ⟨L,c,eL,hc,hyc,hL⟩ := frame_at hr hry
  let V := (g ⁻¹ᵁ isoLocus g) ⊓ Y.unitOpen a ⊓ (g ⁻¹ᵁ M.X.unitOpen c)
  let R : ResolutionChart M.π M.H :=
    ⟨Y,g,bir,t,ht,L,A,eL,eA,hg.transfer eA,V,fun _ hz => hz.1.1,
      ⟨y,⟨hy,ha.mem_unitOpen.mpr hya⟩,hc.mem_unitOpen.mpr hyc⟩,
      a,c,ha,hc,fun z hz => hA z (ha.mem_unitOpen.mp hz.1.2),
      fun z hz => hL (g z) (hc.mem_unitOpen.mp hz.2)⟩
  refine ⟨Z,f,R,l,hf.integral,hf.projective,fiber,cart.w,
    f ⁻¹ᵁ isoLocus f,hf.birat.dense_preimage_isoLocus.nonempty,?_⟩
  rw [← morphismRestrict_ι]
  infer_instance

end
end MSPN

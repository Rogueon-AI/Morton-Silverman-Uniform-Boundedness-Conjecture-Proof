import MSPN.MonoSpread
import MSPN.MonoFlat
import MSPN.SmoothSpread
import MSPN.RegularDescent
import MSPN.BoundaryOpen
import MSPN.GenericClosureGraph
import MSPN.OneGraph

/-! # One projective family from a pair of maps over the function field -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical Topology
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {q d₀ : ℕ} {V Z X : Scheme.{0}} {π : V ⟶ Sp (LimitField s)}
  {r : Z ⟶ Sp (LimitField s)} {P : GeoPower π r n} {φ ψ : V ⟶ PSpace (Fin (q+1))}

theorem dense_generic_fiber {Y X S : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {K : Type} [Field K] [Nonempty S] {i : S ⟶ X} {r : S ⟶ Sp K} {p : X ⟶ Y}
    {w : Sp K ⟶ Y} (hw : ∀ z, w z = genericPoint Y) (sq : IsPullback i r p w) :
    IsDominant i ∧ ∀ x, p x = genericPoint Y → x ∈ Set.range i := by
  let z : S := Classical.arbitrary S
  have cover (x) (hx : p x = genericPoint Y) : x ∈ Set.range i := by
    rw [range_fst_of_isPullback sq]
    exact ⟨r z,(hw _).trans hx.symm⟩
  have h := (genericPoint_specializes (i z)).map p.continuous
  change p (genericPoint X) ⤳ p (i z) at h
  rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,hw] at h
  have e := (Specializes.antisymm h (genericPoint_specializes _)).eq
  refine ⟨⟨fun x => ?_⟩,cover⟩
  exact (genericPoint_specializes x).mem_closed isClosed_closure (subset_closure (cover _ e))

theorem joint_mono {Y X Z T A : Scheme.{0}} (p : X ⟶ Y) (S : X ⟶ A)
    {w : T ⟶ Y} [Mono w] {i : Z ⟶ X} {r : Z ⟶ T} (sq : IsPullback i r p w)
    (W : Z.Opens) [Mono (W.ι ≫ prod.lift r (i ≫ S))] :
    Mono (W.ι ≫ i ≫ prod.lift p S) := by
  constructor
  intro C α β h
  rw [← cancel_mono (W.ι ≫ prod.lift r (i ≫ S))]
  apply prod.hom_ext
  · rw [← cancel_mono w]
    have hh := congrArg (fun t => t ≫ prod.fst) h
    simp only [Category.assoc,prod.lift_fst,sq.w] at hh ⊢
    exact hh
  · have hh := congrArg (fun t => t ≫ prod.snd) h
    simp only [Category.assoc,prod.lift_snd] at hh ⊢
    exact hh

set_option maxHeartbeats 1600000 in
theorem graph_of_generic {K : Type} [Field K] (w : Sp K ⟶ B.B) [Mono w] [Flat w]
    (hw : ∀ z, w z = genericPoint B.B) (j : Sp (LimitField s) ⟶ Sp K)
    (hj : j ≫ w = B.G.w.hom)
    [IsIntegral Z] (b : Z ⟶ Sp K) [IsProjective b] (u v : Z ⟶ PSpace (Fin (q+1)))
    (W : Z.Opens) (hne : (W : Set Z).Nonempty) [Mono (W.ι ≫ prod.lift b u)]
    {Q : ℕ} (polar : ((u.lineMap (PSpace.O1 _))^Q).Isomorphic (v.lineMap (PSpace.O1 _)))
    [Smooth π] (l : V ⟶ Z) (sq : IsPullback l π b j) (hl : l ≫ u = φ) (hr : l ≫ v = ψ) :
    Nonempty (OneGraph B π φ ψ Q) := by
  obtain ⟨X,p,S,T,i,hX,hp,hfib,hi,ht⟩ := generic_closure_graph b w u v
  have := IsProjective.isProper p
  have := B.projective
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType B.G.b
  have := hfib.mono_fst_of_mono
  have : Flat i := MorphismProperty.of_isPullback hfib.flip inferInstance
  obtain ⟨dom,cover⟩ := dense_generic_fiber hw hfib
  have h : IsPullback (l ≫ i) π p B.G.w.hom := by
    rw [← hj]
    exact sq.paste_horiz hfib
  have gen (z : Sp (LimitField s)) : B.G.w.hom z = genericPoint B.B :=
    (congrArg B.G.w.hom (Subsingleton.elim z _)).trans B.G.hw
  obtain ⟨U,hU,sm,base⟩ := smooth_spread @regular_of_flat_local B.G.b p gen h
  have he : (i.lineMap ((S.lineMap (PSpace.O1 _)) ^ Q)).Isomorphic
      (i.lineMap (T.lineMap (PSpace.O1 _))) := by
    rw [map_pow,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,hi,
      ← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,ht]
    exact polar
  obtain ⟨U',hU',e⟩ := spread_iso p i (fun z => (bijective_mapOs_of_mono_flat i z).2) cover he
  obtain ⟨Δ,δ,hδ,hn,hsub⟩ := exists_boundary_in B.ample (U ⊓ U') ⟨hU,hU'⟩
  have hm : Mono (W.ι ≫ prod.lift b (i ≫ S)) := by rw [hi]; infer_instance
  have := joint_mono p S hfib W
  have hh : IsProper (prod.lift p S ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
  have := IsProper.of_comp (prod.lift p S) prod.fst
  obtain ⟨D,hD,hmono⟩ := mono_spread_of_dominant i (prod.lift p S) W hne
  refine ⟨{
    X := X, p := p, s := S, g := T, i := l ≫ i, fiber := h
    src := by rw [Category.assoc,hi,hl]
    dst := by rw [Category.assoc,ht,hr]
    W := D, inhabited := hD, mono := hmono
    Δ := Δ, δ := δ, reg := hδ, nz := hn
    base := smooth_open_le base (le_trans hsub inf_le_left)
    smooth := smooth_restrict_le sm (le_trans hsub inf_le_left)
    polar := e _ (le_trans hsub inf_le_right) }⟩

end
end MSPN

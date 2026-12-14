import MSPN.OpenGraph
import MSPN.GraphExtension

/-! # Compactifying one open graph without changing the prescribed fiber -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {q d₀ : ℕ} {V Z X : Scheme.{0}} {π : V ⟶ Sp (LimitField s)}
  {r : Z ⟶ Sp (LimitField s)} {P : GeoPower π r n} {φ ψ : V ⟶ PSpace (Fin (q+1))}

set_option maxHeartbeats 1200000 in
theorem OpenGraph.compactify {Q : ℕ} (G : OpenGraph B π φ ψ Q) [Nonempty V] :
    Nonempty (OneGraph B π φ ψ Q) := by
  obtain ⟨Y,f,t,hy,hf,hi,ht⟩ := graph_extension G.domain G.nonempty G.g
  obtain ⟨T,hT,hmono⟩ := G.mono_open f
  have hw : Set.range B.G.w.hom ⊆ (G.U : Set B.B) := by
    rintro _ ⟨x,rfl⟩
    have he : B.G.w.hom x = genericPoint B.B :=
      (congrArg B.G.w.hom (Subsingleton.elim x _)).trans B.G.hw
    rw [he]
    exact G.reg.mem_unitOpen.mpr (G.reg.isUnit_gen G.nz)
  obtain ⟨l,hl,hfib⟩ := lift_main_fiber (p := G.p) (U := G.U) hi hw G.fiber
  obtain ⟨k,hk,hl'⟩ := (isPullback_morphismRestrict f G.domain).exists_lift G.i l hl.symm
  refine ⟨{
    X := Y, p := f ≫ G.p, s := f ≫ G.s, g := t
    i := l, fiber := hfib, src := ?_, dst := ?_
    W := T, inhabited := hT, mono := hmono
    Δ := G.Δ, δ := G.δ, reg := G.reg, nz := G.nz, base := G.base
    smooth := smooth_main_restrict hi G.smooth
    polar := ?_ }⟩
  · rw [← Category.assoc,hl,G.src]
  · rw [← hl',Category.assoc,ht,← Category.assoc,hk,G.dst]
  · change ((f ⁻¹ᵁ G.domain).ι.lineMap (((f ≫ G.s).lineMap (PSpace.O1 _)) ^ Q)).Isomorphic
      ((f ⁻¹ᵁ G.domain).ι.lineMap (t.lineMap (PSpace.O1 _)))
    rw [map_pow,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,← Category.assoc,
      ← morphismRestrict_ι,Category.assoc,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,ht]
    have h := LineBundle.Isomorphic.pull (f ∣_ G.domain) G.polar
    simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,map_pow] at h ⊢
    exact h

end
end MSPN

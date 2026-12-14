import MSPN.OneGraph
import MSPN.MainClosure

/-! # A single source family with the image map defined only over the good open -/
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

structure OpenGraph (B : CodeBase (c ∘ e)) {V : Scheme.{0}}
    (π : V ⟶ Sp (LimitField s)) {q : ℕ} (φ ψ : V ⟶ PSpace (Fin (q+1))) (Q : ℕ) where
  X : Scheme.{0}
  [integral : IsIntegral X]
  p : X ⟶ B.B
  [projective : IsProjective p]
  s : X ⟶ PSpace (Fin (q+1))
  Δ : B.B.Line
  δ : B.B.Raw
  reg : Δ.Reg δ
  nz : ∃ b, IsUnit (δ b)
  base : Smooth ((B.B.unitOpen δ).ι ≫ B.G.b)
  smooth : Smooth (p ∣_ B.B.unitOpen δ)
  W : X.Opens
  inhabited : (W : Set X).Nonempty
  [mono : Mono (W.ι ≫ prod.lift p s)]
  i : (V ⟶ (p ⁻¹ᵁ B.B.unitOpen δ).toScheme)
  fiber : IsPullback (i ≫ (p ⁻¹ᵁ B.B.unitOpen δ).ι) π p B.G.w.hom
  src : (i ≫ (p ⁻¹ᵁ B.B.unitOpen δ).ι) ≫ s = φ
  g : (p ⁻¹ᵁ B.B.unitOpen δ).toScheme ⟶ PSpace (Fin (q+1))
  dst : i ≫ g = ψ
  polar : let t := (p ⁻¹ᵁ B.B.unitOpen δ).ι
          (((t ≫ s).lineMap (PSpace.O1 _)) ^ Q).Isomorphic (g.lineMap (PSpace.O1 _))

attribute [instance] OpenGraph.integral OpenGraph.projective OpenGraph.mono

namespace OpenGraph
variable {Q : ℕ} (G : OpenGraph B π φ ψ Q)
abbrev U := B.B.unitOpen G.δ
abbrev domain := G.p ⁻¹ᵁ G.U

theorem nonempty [Nonempty V] : (G.domain : Set G.X).Nonempty := by
  let x := G.i (Classical.arbitrary V)
  exact ⟨x.val,x.property⟩

theorem mono_open {Y : Scheme.{0}} (f : Y ⟶ G.X) [IsIso (f ∣_ G.domain)] [Nonempty V] :
    ∃ T : Y.Opens, (T : Set Y).Nonempty ∧
      Mono (T.ι ≫ prod.lift (f ≫ G.p) (f ≫ G.s)) := by
  let W := G.domain ⊓ G.W
  obtain ⟨x,hd,hw⟩ := nonempty_preirreducible_inter G.domain.isOpen G.W.isOpen G.nonempty G.inhabited
  obtain ⟨y,hy⟩ := (f ∣_ G.domain).surjective (⟨x,hd⟩ : G.domain)
  have ey : f y.val = x := by
    have e := congrArg G.domain.ι hy
    change ((f ∣_ G.domain) ≫ G.domain.ι) y = x at e
    rw [morphismRestrict_ι] at e
    exact e
  let T := f ⁻¹ᵁ W
  refine ⟨T,⟨y.val,show f y.val ∈ W by rw [ey]; exact ⟨hd,hw⟩⟩,?_⟩

  have hi : IsIso (f ∣_ W) := isIso_restrict_iff.mpr
    (le_trans (inf_le_left (a := G.domain) (b := G.W)) (isIso_restrict_iff.mp inferInstance))
  have he : prod.lift (f ≫ G.p) (f ≫ G.s) = f ≫ prod.lift G.p G.s := by
    apply prod.hom_ext <;> simp
  have hm : Mono (W.ι ≫ prod.lift G.p G.s) := by
    have h : W ≤ G.W := inf_le_right
    rw [← G.X.homOfLE_ι h,Category.assoc]
    infer_instance
  unfold T
  rw [he,← Category.assoc,← morphismRestrict_ι,Category.assoc]
  infer_instance

end OpenGraph
end
end MSPN

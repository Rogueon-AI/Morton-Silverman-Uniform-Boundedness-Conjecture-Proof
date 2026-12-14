import MSPN.PowerIntegral
import MSPN.SpreadGraph

/-! # A single graph on an open of the code base -/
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

structure OneGraph (B : CodeBase (c ∘ e)) {V : Scheme.{0}}
    (π : V ⟶ Sp (LimitField s)) {q : ℕ} (φ ψ : V ⟶ PSpace (Fin (q+1))) (Q : ℕ) where
  X : Scheme.{0}
  [integral : IsIntegral X]
  p : X ⟶ B.B
  [projective : IsProjective p]
  s : X ⟶ PSpace (Fin (q+1))
  g : X ⟶ PSpace (Fin (q+1))
  i : V ⟶ X
  fiber : IsPullback i π p B.G.w.hom
  src : i ≫ s = φ
  dst : i ≫ g = ψ
  W : X.Opens
  inhabited : (W : Set X).Nonempty
  [mono : Mono (W.ι ≫ prod.lift p s)]
  Δ : B.B.Line
  δ : B.B.Raw
  reg : Δ.Reg δ
  nz : ∃ b, IsUnit (δ b)
  base : Smooth ((B.B.unitOpen δ).ι ≫ B.G.b)
  smooth : Smooth (p ∣_ B.B.unitOpen δ)
  polar : let t := (p ⁻¹ᵁ B.B.unitOpen δ).ι
          (t.lineMap ((s.lineMap (PSpace.O1 _)) ^ Q)).Isomorphic
            (t.lineMap (g.lineMap (PSpace.O1 _)))

attribute [instance] OneGraph.integral OneGraph.projective OneGraph.mono

namespace OneGraph
variable {Q : ℕ} (G : OneGraph B π φ ψ Q)
  {Y : Scheme.{0}} {b : Y ⟶ B.B} (R : RelPower G.p b n)

abbrev U := B.B.unitOpen G.δ

theorem generic : genericPoint B.B ∈ G.U :=
  G.reg.mem_unitOpen.mpr (G.reg.isUnit_gen G.nz)

theorem dominant [Nonempty V] : IsDominant G.i := by
  have he : G.p (genericPoint G.X) = genericPoint B.B := by
    let z : V := Classical.arbitrary V
    have h := (genericPoint_specializes (G.i z)).map G.p.continuous
    have hz : G.p (G.i z) = genericPoint B.B := by
      rw [← Scheme.Hom.comp_apply,G.fiber.w,Scheme.Hom.comp_apply]
      exact (congrArg B.G.w.hom (Subsingleton.elim _ _)).trans B.G.hw
    rw [hz] at h
    exact (Specializes.antisymm h (genericPoint_specializes _)).eq
  constructor
  intro y
  apply (genericPoint_specializes y).mem_closed isClosed_closure
  apply subset_closure
  rw [range_fst_of_isPullback G.fiber]
  exact ⟨_,B.G.hw.trans he.symm⟩

theorem power_polar :
    PolarizedOn b G.U (fun i => R.p i ≫ G.s) (fun i => R.p i ≫ G.g) Q := by
  unfold PolarizedOn hyperplanes
  dsimp only
  rw [← Finset.prod_pow,map_prod,map_prod]
  apply line_iso_prod
  intro i
  let u := b ⁻¹ᵁ G.U
  let t := G.p ⁻¹ᵁ G.U
  obtain ⟨l,hl⟩ : ∃ l : u.toScheme ⟶ t.toScheme, l ≫ t.ι = u.ι ≫ R.p i :=
    ⟨_,IsOpenImmersion.lift_fac t.ι _ (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y,rfl⟩
      change ((u.ι ≫ R.p i) ≫ G.p) y ∈ G.U
      rw [Category.assoc,R.over]
      exact y.property)⟩
  have h := LineBundle.Isomorphic.pull l G.polar
  change (l.lineMap (t.ι.lineMap ((G.s.lineMap (PSpace.O1 _))^Q))).Isomorphic
    (l.lineMap (t.ι.lineMap (G.g.lineMap (PSpace.O1 _)))) at h
  rw [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,← MonoidHom.comp_apply,
    ← Scheme.Hom.comp_lineMap,hl] at h
  simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,map_pow] at h ⊢
  exact h

end OneGraph
end
end MSPN

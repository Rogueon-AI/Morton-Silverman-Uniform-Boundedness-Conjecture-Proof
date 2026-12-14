import MSPN.ResolvedGraph
import MSPN.BiratImage
import MSPN.ResolveFiber

/-! # A projective graph smooth over a common open suffices -/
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

/-- The closure can be singular away from the chosen open.
The two projection families are honest morphisms on the closure. -/
structure SpreadGraph {q : ℕ} (B : CodeBase (c ∘ e)) (Δ : B.B.Line)
    {V Z : Scheme.{0}} {π : V ⟶ Sp (LimitField s)} {r : Z ⟶ Sp (LimitField s)}
    (P : GeoPower π r n) (φ ψ : V ⟶ PSpace (Fin (q+1))) (Q : ℕ) where
  X : Scheme.{0}
  [integral : IsIntegral X]
  p : X ⟶ B.B
  [projective : IsProjective (p ≫ B.G.b)]
  s : Fin n → (X ⟶ PSpace (Fin (q+1)))
  g : Fin n → (X ⟶ PSpace (Fin (q+1)))
  bir : Birat (tupleMap (p ≫ B.G.b) (p ≫ B.map) s).toImage
  i : Z ⟶ X
  fiber : IsPullback i r p B.G.w.hom
  src : ∀ h, i ≫ s h = P.p h ≫ φ
  dst : ∀ h, i ≫ g h = P.p h ≫ ψ
  δ : B.B.Raw
  reg : Δ.Reg δ
  nz : ∃ b, IsUnit (δ b)
  smooth : Smooth ((p ⁻¹ᵁ B.B.unitOpen δ).ι ≫ p ≫ B.G.b)
  polar : PolarizedOn p (B.B.unitOpen δ) s g Q

attribute [instance] SpreadGraph.integral SpreadGraph.projective

theorem tuple_proper (x : X ⟶ Sp ℚ) [IsProper x] (b : X ⟶ PSpace (Fin (a+1)))
    (s : Fin n → (X ⟶ PSpace (Fin (q+1)))) : IsProper (tupleMap x b s) := by
  have : IsProper (tupleMap x b s ≫ prod.fst) := by rw [tupleMap,prod.lift_fst]; infer_instance
  exact IsProper.of_comp _ prod.fst

set_option maxHeartbeats 1800000 in
theorem SpreadGraph.resolve (W : SpreadGraph B Δ P φ ψ (d₀^m)) [Nonempty Z]
    (hd : 0 < d₀) (hj : 0 < j) : Nonempty (PowerClosure B Δ P φ ψ m j d₀) := by
  let π' := W.p ≫ B.G.b
  have gen (t : Sp (LimitField s)) : B.G.w.hom t = genericPoint B.B :=
    (congrArg B.G.w.hom (Subsingleton.elim t _)).trans B.G.hw
  have dom : IsDominant W.p := by
    constructor
    intro b
    apply (genericPoint_specializes b).mem_closed isClosed_closure
    apply subset_closure
    let z : Z := Classical.arbitrary Z
    refine ⟨W.i z,?_⟩
    rw [← Scheme.Hom.comp_apply,W.fiber.w,Scheme.Hom.comp_apply,gen]
  obtain ⟨b,hb⟩ := W.nz
  obtain ⟨Y,f,l,hf,hl,hfib⟩ := resolve_fiber π' W.p (B.B.unitOpen W.δ)
    ⟨b,W.reg.mem_unitOpen.mpr hb⟩ W.smooth gen W.fiber
  have := hf.integral
  have := hf.projective
  have := hf.birat.isDominant
  have := IsProjective.isProper π'
  have := IsProjective.isProper (f ≫ π')
  have := IsProper.of_comp f π'
  have := tuple_proper π' (W.p ≫ B.map) W.s
  have bir : Birat (tupleMap (f ≫ π') ((f ≫ W.p) ≫ B.map) (fun h => f ≫ W.s h)).toImage := by
    rw [Category.assoc f W.p B.map,tupleMap_comp]
    exact birat_image_comp hf.birat W.bir
  refine power_of_resolved (f ≫ W.p) (f ≫ π') (Category.assoc ..)
    (fun h => f ≫ W.s h) (fun h => f ≫ W.g h) bir W.reg W.nz hf.snc
    (W.polar.pull f) l hfib ?_ ?_ hd hj
  · intro h
    rw [← Category.assoc,hl,W.src]
  · intro h
    rw [← Category.assoc,hl,W.dst]

end
end MSPN

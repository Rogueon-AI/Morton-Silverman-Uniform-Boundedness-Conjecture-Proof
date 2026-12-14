import MSPN.FixedField
import MSPN.ChartMinimum
import MSPN.FixedMinimum
import MSPN.BaseResolution

/-!
# Choose the resolution after minimizing the graph

A preliminary chart is only used to compute the equation space. The height
inequality is uniform over all subsequent choices of a resolution.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry BirationalSystems Filter
open scoped Classical
noncomputable section

variable {N d D k a : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)}
  {M : NormalModel C} {R : ResolutionChart M.π M.H}
  {A : PairLift.GeoMarks (M.lift R) L} {H : M.Coordinates R A}

namespace NormalModel

set_option maxHeartbeats 1400000 in
theorem minimize_first (M : NormalModel C) (hd : 2 ≤ d) (hb : (M.lift M.resolution).Cutoff) :
    ∃ (k : ℕ) (c : Fin k → LimitField s) (L : Normalized C c),
      c ≠ 0 ∧ (M.lift M.resolution).RecoveredOrder c L ∧
      ∀ R : ResolutionChart M.π M.H,
        ∀ D' : AdjacentPlan (M.lift R).a (M.lift R).b (M.q+1) M.r,
          (M.lift R).P.Rank D' →
          ∀ x : Fin D'.J → LimitField s, D'.pattern.Sample x (M.lift R).P.G (M.lift R).P.V →
            ∀ᶠ i in limitFilter, chartValue D'.pattern.polynomials (codeAt x i) ≠ 0 ∧
              ht (codeAt c i) ≤ ht (chartValue D'.pattern.polynomials (codeAt x i)) := by
  let E := M.lift M.resolution
  obtain ⟨k,c,L,hc,hL,cheap⟩ := E.cheap_before_adjoints hd hb
  refine ⟨k,c,L,hc,hL,fun R D' hr => ?_⟩
  let U := (M.lift R).initial D' hr hd
  let w : WordOrder (E.q+1) E.R := ⟨D'.s,D'.t,D'.word⟩
  have h : DenseDisplays U.F U.B E.L := U.display
  obtain ⟨v,hv⟩ := E.exists_valid
  have hw : E.validOrder w := by
    have he := (E.display v hv).same_kernel h w
    unfold PairLift.validOrder
    change Module.finrank (LimitField s) ((GraphPattern.direct w.word).equations (E.reference v hv).G E.P.v) = _
    rw [he]
    exact hr U.B
  exact cheap w hw U.F U.B h _ _ D' rfl hr

set_option maxHeartbeats 1300000 in
theorem flat_after_resolution (M : NormalModel C) (hd : 2 ≤ d)
    (hce : c ∘ e ≠ 0) (B : CodeBase (c ∘ e))
    (j : Sp (LimitField s) ⟶ Sp B.B.Fn) (hj : j ≫ B.B.ptFn.hom = B.G.w.hom)
    {T : Scheme.{0}} [IsIntegral T] (b : T ⟶ Sp B.B.Fn) [IsProjective b]
    (h : T ⟶ PSpace (Fin (L.q+1))) [Mono (prod.lift b h)]
    (g : T ⟶ T) (u : M.X ⟶ T) (sq : IsPullback u M.π b j)
    (dyn : u ≫ g = M.V.g ≫ u)
    (polar : ((h.lineMap (PSpace.O1 _))^(d^C.period)).Isomorphic
      (g.lineMap (h.lineMap (PSpace.O1 _))))
    (coords : ∀ R : ResolutionChart M.π M.H,
      ∃ (A : PairLift.GeoMarks (M.lift R) L) (H : M.Coordinates R A), u ≫ h = H.φ) :
    ∃ (R : ResolutionChart M.π M.H) (t : ℕ),
      ∀ m₀ : ℕ, ∃ m ≥ m₀, Nonempty (FlatFamily (M.lift R) L m t) := by
  have : CharZero B.B.Fn := charZero_of_injective_ringHom B.G.b.spFn.injective
  obtain ⟨Z,f,R,l,hZ,hproj,hfib,hcomm,W,hW,hmono⟩ := M.base_resolution b j u sq
  obtain ⟨A,H,he⟩ := coords R
  have hm : Mono (W.ι ≫ prod.lift (f ≫ b) (f ≫ h)) := by
    rw [show prod.lift (f ≫ b) (f ≫ h) = f ≫ prod.lift b h from prod.hom_ext
      (by simp) (by simp),← Category.assoc]
    infer_instance
  let J : FieldModel B H j := {
    Z := Z, b := f ≫ b, l := l, fiber := hfib
    T := T, a := f, h := h, g := g, polar := polar
    W := W, inhabited := hW, mono := hm, u := u, square := hcomm, emb := he, dyn := dyn }
  exact ⟨R,J.flat hj hd hce⟩

end NormalModel
end
end MSPN

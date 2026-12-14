import MSPN.DynamicalSpread
import MSPN.GenericGraph
import MSPN.CodeGenericPoint

/-!
# Reduction to compatible models over fields

The geometric data for each change of coordinates live over the
function field of the projective code. No model of a family on an open,
or of any product or iterate, is required as input.
-/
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

open BirationalSystems

namespace NormalModel
variable {M : NormalModel C} {R : ResolutionChart M.π M.H}
  {A : PairLift.GeoMarks (M.lift R) L} {H : M.Coordinates R A}

/-- A projective source and one polarized step over the field of the code.
The auxiliary scheme T carries the dynamical map. The square only requires
the source of the resolution to descend as a scheme. -/
structure FieldModel (B : CodeBase (c ∘ e)) (H : M.Coordinates R A)
    (j : Sp (LimitField s) ⟶ Sp B.B.Fn) where
  Z : Scheme.{0}
  [integral : IsIntegral Z]
  b : Z ⟶ Sp B.B.Fn
  [projective : IsProjective b]
  l : R.Y ⟶ Z
  fiber : IsPullback l (R.f ≫ M.π) b j
  T : Scheme.{0}
  a : Z ⟶ T
  h : T ⟶ PSpace (Fin (L.q+1))
  g : T ⟶ T
  polar : ((h.lineMap (PSpace.O1 _))^(d^C.period)).Isomorphic
    (g.lineMap (h.lineMap (PSpace.O1 _)))
  W : Z.Opens
  inhabited : (W : Set Z).Nonempty
  [mono : Mono (W.ι ≫ prod.lift b (a ≫ h))]
  u : M.X ⟶ T
  square : l ≫ a = R.f ≫ u
  emb : u ≫ h = H.φ
  dyn : u ≫ g = M.V.g ≫ u

attribute [instance] FieldModel.integral FieldModel.projective FieldModel.mono

set_option maxHeartbeats 1200000 in
theorem FieldModel.graph {j : Sp (LimitField s) ⟶ Sp B.B.Fn}
    (J : FieldModel B H j) (hj : j ≫ B.B.ptFn.hom = B.G.w.hom) (m : ℕ) :
    Nonempty (OneGraph B (R.f ≫ M.π) H.source (H.image m) ((d^C.period)^m)) := by
  have := mono_ptFn B.B
  have := flat_ptFn B.B
  have hgen (t : Sp B.B.Fn) : B.B.ptFn.hom t = genericPoint B.B :=
    (congrArg B.B.ptFn.hom (Subsingleton.elim t _)).trans B.B.support_ptFn
  refine graph_of_generic B.B.ptFn.hom hgen j hj J.b (J.a ≫ J.h)
    (J.a ≫ morIter J.g m ≫ J.h) J.W J.inhabited ?_ J.l J.fiber ?_ ?_
  · have h := (morIter_polar J.g J.polar m).pull J.a
    simp only [map_pow,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at h ⊢
    exact h
  · rw [← Category.assoc,J.square,Category.assoc,J.emb]
  · rw [← Category.assoc,J.square,Category.assoc,← Category.assoc J.u,
      morIter_comm J.dyn,morIter_eq,Category.assoc,J.emb]

def OverCode (M : NormalModel C) (R : ResolutionChart M.π M.H) : Prop :=
  ∀ {k a : ℕ} (c : Fin k → LimitField s) (e : Fin (a+1) ≃ Fin k)
    (L : Normalized C c), c ≠ 0 → (M.lift R).IdealChange c L →
    ∀ (B : CodeBase (c ∘ e)) (A : PairLift.GeoMarks (M.lift R) L)
      (j : Sp (LimitField s) ⟶ Sp B.B.Fn), j ≫ B.B.ptFn.hom = B.G.w.hom →
      Nonempty (FieldModel B (M.coordinates R A) j)

theorem spreads_of_code (h : M.OverCode R) : M.Spreads R := by
  intro k a c e L hc hL B A H₀ m₀
  obtain ⟨j,hj⟩ := B.generic_factor
  obtain ⟨J⟩ := h c e L hc hL B A j hj
  obtain ⟨G⟩ := J.graph hj m₀
  have hgeo : GeometricallyIntegral (R.f ≫ M.π) :=
    geom_of_marks (M.P R).chart.m (M.P R).rational (M.P R).chart.dense_model
  exact ⟨m₀,le_rfl,G.Δ,fun n₀ => ⟨n₀,le_rfl,fun P => G.spread P⟩⟩

end NormalModel

/-- Select the normal model and the resolution together, before graph recovery. -/
def ModelsOverCode (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s),
    ∃ (M : NormalModel C) (R : ResolutionChart M.π M.H), M.OverCode R

theorem flat_of_models_over_code (hd : 2 ≤ d) (h : ModelsOverCode N d D) :
    FlatFamilies N d D := by
  apply flat_of_normal hd
  intro s C
  obtain ⟨M,R,hM⟩ := h s C
  exact ⟨M,R,NormalModel.spreads_of_code hM⟩

theorem uniform_of_models_over_code (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (kv : KawamataViehweg) (models : 2 ≤ N → ModelsOverCode N d D) : Uniform N d D :=
  uniform_of_flat_families N d D hd hD kv fun h => flat_of_models_over_code hd (models h)

end
end MSPN

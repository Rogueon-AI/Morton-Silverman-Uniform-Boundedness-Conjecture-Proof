import MSPN.GraphCompact
import MSPN.PolarizedIterate
import MSPN.NormalSpread
import MSPN.PowerSpread

/-!
# One compatible dynamical model suffices for the entire tower

Only the source family has to be projective over the full base.
The endomorphism and its polarization can live on an auxiliary scheme
over the good open. All iterates use the same section of the same line.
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

structure DynamicalSpread (B : CodeBase (c ∘ e)) (H : M.Coordinates R A) where
  X : Scheme.{0}
  [integral : IsIntegral X]
  p : X ⟶ B.B
  [projective : IsProjective p]
  s : X ⟶ PSpace (Fin (L.q+1))
  Δ : B.B.Line
  δ : B.B.Raw
  reg : Δ.Reg δ
  nz : ∃ b, IsUnit (δ b)
  base : Smooth ((B.B.unitOpen δ).ι ≫ B.G.b)
  smooth : Smooth (p ∣_ B.B.unitOpen δ)
  W : X.Opens
  inhabited : (W : Set X).Nonempty
  [mono : Mono (W.ι ≫ prod.lift p s)]
  i : R.Y ⟶ (p ⁻¹ᵁ B.B.unitOpen δ).toScheme
  fiber : IsPullback (i ≫ (p ⁻¹ᵁ B.B.unitOpen δ).ι) (R.f ≫ M.π) p B.G.w.hom
  T : Scheme.{0}
  a : (p ⁻¹ᵁ B.B.unitOpen δ).toScheme ⟶ T
  h : T ⟶ PSpace (Fin (L.q+1))
  g : T ⟶ T
  match_s : (p ⁻¹ᵁ B.B.unitOpen δ).ι ≫ s = a ≫ h
  polar : ((h.lineMap (PSpace.O1 _))^(d^C.period)).Isomorphic
    (g.lineMap (h.lineMap (PSpace.O1 _)))
  u : M.X ⟶ T
  square : i ≫ a = R.f ≫ u
  emb : u ≫ h = H.φ
  dyn : u ≫ g = M.V.g ≫ u

theorem morIter_eq (M : NormalModel C) (m : ℕ) : morIter M.V.g m = M.iter m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [morIter,iter,ih]

def DynamicalSpread.openGraph (J : DynamicalSpread B H) (m : ℕ) :
    OpenGraph B (R.f ≫ M.π) H.source (H.image m) ((d^C.period)^m) where
  X := J.X
  integral := J.integral
  p := J.p
  projective := J.projective
  s := J.s
  Δ := J.Δ
  δ := J.δ
  reg := J.reg
  nz := J.nz
  base := J.base
  smooth := J.smooth
  W := J.W
  inhabited := J.inhabited
  mono := J.mono
  i := J.i
  fiber := J.fiber
  src := by rw [Category.assoc,J.match_s,← Category.assoc,J.square,Category.assoc,J.emb]
  g := J.a ≫ morIter J.g m ≫ J.h
  dst := by
    rw [← Category.assoc,J.square,Category.assoc,← Category.assoc J.u,
      morIter_comm J.dyn,morIter_eq,Category.assoc,J.emb]
  polar := by
    dsimp only
    rw [J.match_s]
    have h := (morIter_polar J.g J.polar m).pull J.a
    simp only [map_pow,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at h ⊢
    exact h

def Descends (M : NormalModel C) (R : ResolutionChart M.π M.H) : Prop :=
  ∀ {k a : ℕ} (c : Fin k → LimitField s) (e : Fin (a+1) ≃ Fin k)
    (L : Normalized C c), c ≠ 0 → (M.lift R).IdealChange c L →
    ∀ (B : CodeBase (c ∘ e)) (A : PairLift.GeoMarks (M.lift R) L),
      Nonempty (DynamicalSpread B (M.coordinates R A))

theorem spreads_of_descent (h : M.Descends R) : M.Spreads R := by
  intro k a c e L hc hL B A
  obtain ⟨J⟩ := h c e L hc hL B A
  intro H₀ m₀
  obtain ⟨G⟩ := (J.openGraph m₀).compactify
  have hgeo : GeometricallyIntegral (R.f ≫ M.π) :=
    geom_of_marks (M.P R).chart.m (M.P R).rational (M.P R).chart.dense_model
  exact ⟨m₀,le_rfl,G.Δ,fun n₀ => ⟨n₀,le_rfl,fun P => G.spread P⟩⟩

end NormalModel

def DynamicalModels (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s),
    ∃ (M : NormalModel C) (R : ResolutionChart M.π M.H), M.Descends R

theorem flat_of_dynamical (hd : 2 ≤ d) (h : DynamicalModels N d D) : FlatFamilies N d D := by
  apply flat_of_normal hd
  intro s C
  obtain ⟨M,R,hM⟩ := h s C
  exact ⟨M,R,NormalModel.spreads_of_descent hM⟩

theorem uniform_of_dynamical_models (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (kv : KawamataViehweg) (models : 2 ≤ N → DynamicalModels N d D) : Uniform N d D :=
  uniform_of_flat_families N d D hd hD kv fun h => flat_of_dynamical hd (models h)

end
end MSPN

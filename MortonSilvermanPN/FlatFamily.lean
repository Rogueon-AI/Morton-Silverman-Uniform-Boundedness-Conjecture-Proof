import MortonSilvermanPN.Adjoint
import MSPN.FlatProduct

/-!
# The geometric reduction over a regular point of a scalar extended base

The two products for each length share the same ample power, boundary
line and price. The selection of that power only uses the base data.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry IsLocalRing Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open SheafCuts
open scoped Classical
noncomputable section

variable {N d D k m J : ℕ} {s : ∀ i, Large N d D i}
  {C : Core s} {c : Fin k → LimitField s} {E : PairLift C} {L : Normalized C c}

structure FlatFamily (E : PairLift C) (L : Normalized C c) (m J : ℕ) where
  B : Scheme.{0}
  [integral : IsIntegral B]
  [compact : CompactSpace B]
  [separated : QuasiSeparatedSpace B]
  H : B.Line
  M : B.Line
  Δ : B.Line
  big : Big H
  ample : M.IsAmple
  T : Scheme.{0}
  [noeth : AlgebraicGeometry.IsNoetherian T]
  π : T ⟶ B
  [affine : IsAffineHom π]
  p : T ⟶ Sp (LimitField s)
  x : T.pt (LimitField s)
  rational : (p.pt x).toRingHom = RingHom.id (LimitField s)
  generic : π x.support = genericPoint B
  closed : IsClosed ({x.support} : Set T)
  [regular : IsRegularLocalRing (O x.support)]
  b : ℕ
  dim : finrank (ResidueField (O x.support)) (CotangentSpace (O x.support)) = b
  products : ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ side : Bool,
      ∃ j ≤ J, Nonempty (FlatProduct E L H M Δ π x.support n m j side)

attribute [instance] FlatFamily.integral FlatFamily.compact FlatFamily.separated
  FlatFamily.noeth FlatFamily.affine FlatFamily.regular

theorem FlatFamily.base (F : FlatFamily E L m J) : Nonempty (ProductBase E L m J) := by
  have he := prepare_base (π := F.π) F.p F.x F.rational F.closed F.dim F.ample F.big F.Δ
  have h : ∀ᶠ e : ℕ in atTop, (F.M * F.M^e).GloballyGenerated ∧
      CanCut (F.π.lineMap (F.M * F.M^e)) F.x.support F.b := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp he
    filter_upwards [eventually_ge_atTop k] with e he'
    rw [← pow_succ']
    have h' := hk (e+1) (by omega)
    exact ⟨h'.1,h'.2.1⟩
  obtain ⟨e,⟨hg,hcut⟩,hpower⟩ := (h.and F.ample.eventually_globallyGenerated).exists
  refine ⟨⟨F.B,F.H,F.M * F.M^e,F.Δ,F.b,F.big,hg,?_⟩⟩
  intro price n₀
  obtain ⟨n,hn,h⟩ := F.products n₀
  refine ⟨n,hn,fun side => ?_⟩
  obtain ⟨j,hj,⟨R⟩⟩ := h side
  exact ⟨j,hj,(R.raise _ hpower).construct price F.generic hcut⟩

def PairLift.HasFlatFamilies (E : PairLift C) : Prop :=
  ∀ {k : ℕ} (c : Fin k → LimitField s) (L : Normalized C c), c ≠ 0 → E.IdealChange c L →
    ∃ J : ℕ, ∀ m₀ : ℕ, ∃ m ≥ m₀, Nonempty (FlatFamily E L m J)

def FlatFamilies (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s), ∃ E : PairLift C, E.HasFlatFamilies

theorem models_of_flat (h : FlatFamilies N d D) : ProductModels N d D := by
  intro s C
  obtain ⟨E,hE⟩ := h s C
  refine ⟨E,?_⟩
  intro k c L hc hL
  obtain ⟨J,hJ⟩ := hE c L hc hL
  refine ⟨J,fun m₀ => ?_⟩
  obtain ⟨m,hm,⟨F⟩⟩ := hJ m₀
  exact ⟨m,hm,F.base⟩

/-- Conditional result. Constructing FlatFamilies is a separate obligation. -/
theorem uniform_of_flat_families (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (kv : KawamataViehweg) (families : 2 ≤ N → FlatFamilies N d D) :
    Uniform N d D :=
  uniform_of_adjoint_models N d D hd hD kv fun h => models_of_flat (families h)

end
end MSPN

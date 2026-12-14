import MortonSilvermanPN
import MSPN.ProductFiber

/-!
# A conditional Morton–Silverman reduction with an explicit vanishing input

The model of the parameter variety can depend on the chosen iterate.
Only the two adjoint exponents have to be bounded before that choice.
Both systems use the same product length, chosen after the base charge.
-/
namespace MSPN
open AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k : ℕ} {s : ∀ i, Large N d D i}
  {C : Core s} {c : Fin k → LimitField s}

structure ProductBase (E : PairLift C) (L : Normalized C c) (m J : ℕ) where
  B : Scheme.{0}
  [integral : IsIntegral B]
  [compact : CompactSpace B]
  [separated : QuasiSeparatedSpace B]
  H : B.Line
  A : B.Line
  Δ : B.Line
  b : ℕ
  big : Big H
  gen : A.GloballyGenerated
  products : ∀ price : BaseCharge H A Δ b, ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ side : Bool,
    ∃ j ≤ J, Nonempty (ProductFiber L price n m j (E.P.systems side))

attribute [instance] ProductBase.integral ProductBase.compact ProductBase.separated

namespace PairLift
variable (E : PairLift C)

/-- No assertion about heights, cohomology, or existence of a basis
of extended sections is part of this input. -/
def HasProductModels : Prop :=
  ∀ {k : ℕ} (c : Fin k → LimitField s) (L : Normalized C c), c ≠ 0 → E.IdealChange c L →
    ∃ J : ℕ, ∀ m₀ : ℕ, ∃ m ≥ m₀, Nonempty (ProductBase E L m J)

theorem spreads_of_models (kv : KawamataViehweg) (hd : 2 ≤ d)
    (models : E.HasProductModels) : E.HasSpreads := by
  intro k c L hc hL
  obtain ⟨J,hJ⟩ := models c L hc hL
  intro t _ht
  have he : 1 < (↑(d ^ C.period : ℕ) : ℝ) := by
    exact_mod_cast one_lt_pow₀ (show 1 < d by omega) C.positive.ne'
  obtain ⟨m₀,hm₀⟩ := pow_unbounded_of_one_lt (t * (J:ℝ)) he
  obtain ⟨m,hm,⟨P⟩⟩ := hJ (m₀+1)
  obtain ⟨price⟩ := base_charge P.big P.A P.Δ P.b
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (t * (1 + (price.r:ℝ)))
  obtain ⟨n,hn,both⟩ := P.products price (n₀+1)
  refine ⟨n,m,price.r,J,by omega,by omega,hn₀.trans_le ?_,
    hm₀.trans_le (pow_le_pow_right₀ he.le (by omega)),?_⟩
  · exact_mod_cast (show n₀ ≤ n by omega)
  · intro side
    obtain ⟨j,hj,⟨F⟩⟩ := both side
    exact F.spread kv hd P.gen (E.costs price.r J) le_rfl (Nat.cast_le.mpr hj)

end PairLift

def ProductModels (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s), ∃ E : PairLift C, E.HasProductModels

theorem uniform_of_adjoint_models (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (kv : KawamataViehweg) (models : 2 ≤ N → ProductModels N d D) :
    Uniform N d D := by
  apply uniform_of_spread_construction N d D hd hD
  intro hN s C
  obtain ⟨E,h⟩ := models hN s C
  exact ⟨E,E.spreads_of_models kv hd h⟩

end
end MSPN

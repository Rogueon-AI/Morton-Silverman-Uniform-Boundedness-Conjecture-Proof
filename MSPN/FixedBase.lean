import MSPN.AmpleFiber
import MSPN.ResolvedProduct

/-!
# A single ample exponent and price for every flat product

We choose these on the parameter variety before choosing the product
length. The eventual bound uses only the extended base and the point.
The scalar extension of the product must be flat along the chosen fiber.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open SheafCuts
open scoped Classical
noncomputable section

variable {B T Y : Scheme.{0}} {H L A Δ : B.Line} {b n a r Q j : ℕ}
  {K : Type} [Field K] {π : T ⟶ B}

/-- In particular neither the ample power nor the positive integer r
in the resulting base charge depends on the product length. -/
theorem prepare_base [IsIntegral B] [CompactSpace B] [QuasiSeparatedSpace B]
    [AlgebraicGeometry.IsNoetherian T] [IsAffineHom π] [Infinite K]
    (p : T ⟶ Sp K) (x : T.pt K) (hx : (p.pt x).toRingHom = RingHom.id K)
    [IsRegularLocalRing (O x.support)] (closed : IsClosed ({x.support} : Set T))
    (dim : finrank (ResidueField (O x.support)) (CotangentSpace (O x.support)) = b)
    (hL : L.IsAmple) (hH : Big H) (Δ : B.Line) :
    ∀ᶠ e : ℕ in atTop, (L^e).GloballyGenerated ∧
      CanCut (π.lineMap (L^e)) x.support b ∧ Nonempty (BaseCharge H (L^e) Δ b) := by
  let c : K →+* ResidueField (O x.support) :=
    (residue (T.Os x.support)).comp ((Pi.evalRingHom T.Os x.support).comp p.spCoord)
  have : Infinite (ResidueField (O x.support)) := Infinite.of_injective c c.injective
  have h := eventually_canCut x.support (hL.pull_affine π) (rationalScalars p x hx) closed dim
  filter_upwards [hL.eventually_globallyGenerated,h] with e he hcut
  refine ⟨he,?_,base_charge hH _ _ _⟩
  rw [map_pow]
  exact hcut.2

namespace ResolvedProduct
variable {price : BaseCharge H A Δ b} (R : ResolvedProduct price n a r Q j)
  {g : Y ⟶ R.Y.X} {q : Y ⟶ sp K} {f : sp K ⟶ sp ℚ}

/-- Sections extend from the actual fiber of the specified projection.
The only vanishing principle used here is the supplied KV statement. -/
theorem extend_from_fiber [AlgebraicGeometry.IsNoetherian Y]
    (kv : KawamataViehweg) (hA : A.GloballyGenerated) (hQ : 0 < Q)
    (bc : IsPullback g q R.Y.π f) (u : Y ⟶ T) (comm : u ≫ π = g ≫ R.p)
    (y : T) (cut : CanCut (π.lineMap A) y b) (flat : Through.flatOver u y) :
    ∃ C : BaseCut Y (g.lineMap R.axis) b, ∃ v : C.U.toScheme ⟶ Spec (T.residueField y),
      IsPullback (C.U.ι ≫ C.i) v u (T.fromSpecResidueField y) ∧
      Function.Surjective (C.restrict (g.lineMap (R.W.uncut R.ω))) := by
  have he : u.lineMap (π.lineMap A) = g.lineMap R.axis := by
    have h := congrArg (fun m : Y ⟶ B => m.lineMap A) comm
    simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at h
    exact h
  obtain ⟨C,v,hv⟩ := cut u flat _ he
  exact ⟨C,v,hv,C.onto _ ((R.positive hA).diagonal kv hQ bc b)⟩

end ResolvedProduct
end
end MSPN

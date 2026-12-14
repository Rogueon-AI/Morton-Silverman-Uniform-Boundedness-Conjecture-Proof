import MSPN.OpenProduct
import OAI.NumberTheory.Vojta.Comparison.Variety

/-! # Identifying the adjoint model's canonical line -/
namespace MSPN.OpenProduct
open AlgebraicGeometry OAI.NumberTheory.Vojta

variable {B : Scheme.{0}} {H A Δ : B.Line} {n a q Q j : ℕ}

/-- The differential universal property of the supplied sheaf identifies
its line with the canonical line used in the geometric comparison. -/
theorem omega_iso (R : OpenProduct H A Δ n a q Q j) :
    R.ω.Isomorphic (Geometry.canonical R.Y.π) :=
  (Geometry.lineMeaning.iso _ _).mpr
    (Comparison.canonical_unique R.canonical Comparison.canonical)

end MSPN.OpenProduct

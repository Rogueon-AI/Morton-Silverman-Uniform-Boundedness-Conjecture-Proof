import MSPN.VojtaBridge
import OAI.NumberTheory.Vojta.Comparison.Variety
import OAI.NumberTheory.Vojta.Comparison.WeilHeight

/-!
# Counting and height data for a smooth proper model

Given the scheme and a big line, use the geometric comparison theorems
to supply the empty boundary, the counting model and both Weil heights.
The arithmetic inequality itself is never used here.
-/
namespace MSPN
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
noncomputable section

variable {X : Scheme.{0}}

structure TotalConstruction (π : X ⟶ sp ℚ) (A : X.Line) where
  boundary : X.IdealSheafData
  nc : HasNormalCrossings boundary
  empty : (boundary.support : Set X) = ∅
  line : IsLine (sheaf A)
  big : Big π (sheaf A)
  model : CountingModel π
  hK : AlgPt π → ℝ
  hA : AlgPt π → ℝ
  canonical : Weil (logCanonicalBundle π boundary) hK
  ample : Weil (sheaf A) hA
  emptyK : Represents (Geometry.canonical π) (logCanonicalBundle π boundary)

namespace TotalConstruction

variable {π : X ⟶ sp ℚ} {A : X.Line} [IsIntegral X] [Smooth π] [IsProper π]

/-- Retain the original scheme, structure morphism and line sheaf definitionally. -/
def total (C : TotalConstruction π A) : TotalSpace where
  X := X
  π := π
  boundary := C.boundary
  nc := C.nc
  empty := C.empty
  A := sheaf A
  line := C.line
  big := C.big
  model := C.model
  hK := C.hK
  hA := C.hA
  canonical := C.canonical
  ample := C.ample

/-- No extra choices of models, metrics or height comparisons are assumed. -/
theorem make (hA : Geometry.Big A) : Nonempty (TotalConstruction π A) := by
  let D := vanishing (X := X) ∅
  have nc : HasNormalCrossings D := (logFacts π).snc D (logFacts π).empty
  have empty : (D.support : Set X) = ∅ := by
    simp [D,vanishing]
  have K : Represents (Geometry.canonical π) (logCanonicalBundle π D) :=
    (logFacts π).empty_log _ Comparison.canonical
  have L := represents_sheaf A
  obtain ⟨M,_,_,_⟩ := (arithmetic π).model ∅
  obtain ⟨u,hu⟩ := (K.weilFacts π).height
  obtain ⟨v,hv⟩ := (L.weilFacts π).height
  exact ⟨⟨D,nc,empty,L.line,(L.big_iff π).mpr hA,M,u,v,hu,hv,K⟩⟩

end TotalConstruction
end
end MSPN

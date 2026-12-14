import MSPN.PointReturn
import MSPN.NormalizeMarks
import MSPN.BasicLift

/-!
# The normalized polarized return map on the extracted component

The marks are all rational lifts of the original preperiodic marks.
Commutation holds as an equality of morphisms, and pulling back the
polarization through the finite normalization preserves its exponent.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
noncomputable section
attribute [local instance] projectiveZariski

variable {N d D : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

structure CorePoints (C : Core s) where
  B : PointClosure.Model C.W
  g : B.X ⟶ B.X
  base : g ≫ B.π = B.π
  polar : (g.lineMap B.H).Isomorphic (B.H ^ (d^C.period))
  action : ∀ x : C.W, g.pt (B.m x) = B.m ⟨C.g^[C.period] x.val,C.mapsTo_component x.property⟩
  X : Scheme.{0}
  ν : X ⟶ B.X
  [finite : IsFinite ν]
  birat : Birat ν
  V : BirationalSystems.Invariant (ν ≫ B.π) (ν.lineMap B.H)
  comm : V.g ≫ ν = ν ≫ g
  marks : Set.range V.p = ν.pt ⁻¹' B.marked (marksOf s)

attribute [instance] CorePoints.finite

theorem Core.exists_corePoints (C : Core s) : Nonempty (CorePoints C) := by
  obtain ⟨B⟩ := PointClosure.exists_model C.irreducible
  obtain ⟨g,he,hl,hv⟩ := B.endomorphism (C.presented.iterate C.period) C.mapsTo_component
  have := B.dominant C.mapsTo_component C.periodic g hv
  have := B.projective
  have := IsProjective.isProper B.π
  obtain ⟨X,ν,V,hν,hb,hg,hp⟩ := normalize_marks B.π g B.ample B.free (B.marked (marksOf s))
    (by rintro _ ⟨x,_,rfl⟩; exact B.over x) (B.marked_dense C.dense)
    (B.marked_stable C.mapsTo_component C.forward g hv)
  exact ⟨⟨B,g,he,hl,hv,X,ν,hb,V,hg,hp⟩⟩

namespace CorePoints
variable (P : CorePoints C)

abbrev π := P.ν ≫ P.B.π
abbrev H := P.ν.lineMap P.B.H

theorem over : P.V.g ≫ P.π = P.π := by
  rw [π,← Category.assoc,P.comm,Category.assoc,P.base]

theorem polarization : (P.V.g.lineMap P.H).Isomorphic (P.H ^ (d^C.period)) := by
  rw [H,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,P.comm,
    Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,← map_pow]
  exact P.polar.pull P.ν

theorem marked (t : P.V.T) :
    ∃ x : C.W, x.val ∈ marksOf s ∧ P.B.m x = P.ν.pt (P.V.p t) :=
  show P.V.p t ∈ P.ν.pt ⁻¹' P.B.marked (marksOf s) by
    rw [← P.marks]
    exact Set.mem_range_self t

end CorePoints
end
end MSPN

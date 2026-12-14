import MSPN.GenericClosure
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Shrinking a smooth family to the unit open of a boundary section -/
namespace MSPN
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

/-- An ample power supplies a boundary equation whose unit open lies
inside any prescribed open containing the generic point. -/
theorem exists_boundary_in {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {H : X.Line} (h : H.IsAmple) (U : X.Opens) (hu : genericPoint X ∈ U) :
    ∃ (Δ : X.Line) (δ : X.Raw), Δ.Reg δ ∧ (∃ x, IsUnit (δ x)) ∧ X.unitOpen δ ≤ U := by
  obtain ⟨d,_,δ,hδ,hg,_,hle⟩ := h.exists_unitOpen_le hu
  exact ⟨H^d,δ,hδ,⟨genericPoint X,hδ.mem_unitOpen.mp hg⟩,hle⟩

/-- Smoothness over a smaller open follows by base change. -/
theorem smooth_restrict_le {X B : Scheme.{0}} {p : X ⟶ B} {U V : B.Opens}
    (h : Smooth (p ∣_ U)) (le : V ≤ U) : Smooth (p ∣_ V) := by
  have sq : IsPullback (p ∣_ V) (X.homOfLE (p.preimage_mono le))
      (B.homOfLE le) (p ∣_ U) := by
    refine .of_bot ?_ (morphismRestrict_homOfLE p V U le) (isPullback_morphismRestrict p U)
    rw [Scheme.homOfLE_ι,Scheme.homOfLE_ι]
    exact isPullback_morphismRestrict p V
  exact MorphismProperty.of_isPullback (P := @Smooth) sq.flip h

/-- Restrict the source of a smooth map along an open immersion. -/
theorem smooth_open_le {B T : Scheme.{0}} {b : B ⟶ T} {U V : B.Opens}
    (h : Smooth (U.ι ≫ b)) (le : V ≤ U) : Smooth (V.ι ≫ b) := by
  rw [← B.homOfLE_ι le,Category.assoc]
  infer_instance

end MSPN

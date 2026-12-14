import MSPN.ProjectiveRecovery
import OAI.NumberTheory.Vojta.Comparison.GeneralType

/-!
# Full sheaf section data for morphisms to projective space

Lift the raw homogeneous sections simultaneously using the tautological
presentation. Their stalk coordinates agree exactly with the original
sections and hence give the prescribed projective point in every fiber.
-/
namespace MSPN
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
noncomputable section

variable {X Y : Scheme.{0}} {ι : Type}

/-- A generating family of raw sections determines a sheaf system
with the same values in the chosen local frames. -/
theorem exists_system_of_generates {L : X.Line} {s : ι → X.Raw}
    (h : L.Generates s) :
    ∃ S : SectionHeight.System X ι, S.Generated ∧ Represents L S.L ∧ S.coords = s := by
  let e := Iso.refl (sheaf L)
  choose t ht using fun i => lift_global e (h.reg i)
  let S : SectionHeight.System X ι := ⟨sheaf L,(represents_sheaf L).line,coord e,t⟩
  refine ⟨S,?_,represents_sheaf L,funext ht⟩
  intro x
  obtain ⟨i,hi⟩ := h.exists_isUnit x
  refine ⟨i,(raw_generates e (t i) x trivial).mpr ?_⟩
  rw [ht i]
  exact hi

/-- Coordinates of a map to projective space as global sheaf sections. -/
theorem exists_coordinate_system (f : X ⟶ PSpace ι) :
    ∃ S : SectionHeight.System X ι, S.Generated ∧
      Represents (f.lineMap (PSpace.O1 ι)) S.L ∧ PSpace.HasCoords f S.coords := by
  obtain ⟨S,hg,hr,he⟩ := exists_system_of_generates (PSpace.generates_pull_X f)
  refine ⟨S,hg,hr,?_⟩
  rw [he]
  exact PSpace.hasCoords_pull_X f

/-- The resulting sheaf values differ from any given homogeneous vector
for the same point by a single nonzero scalar. -/
theorem SectionHeight.System.realizes_of_rep {K : Type} [Field K]
    {f : X ⟶ PSpace ι} {S : SectionHeight.System X ι}
    (coords : PSpace.HasCoords f S.coords) (x : X.pt K)
    {v : ι → K} (h : PSpace.Rep (f.pt x) v) : S.Realizes x.hom v := by
  obtain ⟨u,hu⟩ := h.exists_unit_smul (coords.rep x)
  refine ⟨u.val,u.ne_zero,?_⟩
  funext i
  exact (S.coords_eval x i).symm.trans (congrFun hu.symm i)

theorem canonical_sheaf (π : X ⟶ sp ℚ) [IsIntegral X] [IsProper π] [Smooth π] :
    Canonical π (sheaf (Geometry.canonical π)) :=
  Comparison.canonical

theorem projective_of_isProjective (π : X ⟶ Y) [IsProjective π] :
    OAI.NumberTheory.Vojta.Projective π :=
  (Comparison.projective_iff π).mpr inferInstance

end
end MSPN

module

public import OAI.NumberTheory.Vojta.Comparison.Variety
import all OAI.NumberTheory.Vojta.Comparison.Variety
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Comorphism

/-! Compare the relative derivations defined using the comorphism on sections
with the Stacks derivations over the inverse image of the structure sheaf. -/

@[expose] public section
noncomputable section
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Vojta
variable {X S : Scheme.{0}} (p : X ⟶ S)

/-- Read the universal relative derivation as a derivation for the comorphism. -/
def relativeOnBase :
    PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map p.base) p.relativeDifferentials.val p.c where
  d := p.universalRelativeDerivation.d
  d_mul := p.universalRelativeDerivation.d_mul
  d_map := p.universalRelativeDerivation.d_map
  d_app {W} r := p.universalRelativeDerivation_d_app_eq_zero W.unop r

/-- The equations on sections over opens of the base suffice to check
the equations on the full inverse image sheaf. -/
def relativeOnPullback {M : X.Modules}
    (D : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map p.base) M.val p.c) :
    SheafOfModules.SheafDerivation (inverseImageStructureMap p) M := by
  let E : PresheafOfModulesOfCommRing.Derivation' M.val (SheafOfModules.constIntMap X.presheaf) :=
    { d := D.d
      d_mul := D.d_mul
      d_map := D.d_map
      d_app := fun a => SheafOfModules.constIntMap_app_eq_zero D.d (D.d_one _) a }
  exact SheafOfModules.ofComorphism p E (fun W b => D.d_app (X := op W) b)

theorem stacks_differentials :
    IsKaehlerDifferentialSheaf p p.relativeDifferentials := by
  refine ⟨relativeOnBase p, fun M => (Function.bijective_iff_existsUnique _).mpr ?_⟩
  intro D
  obtain ⟨g,hg,uniq⟩ := SheafOfModules.universalDerivation_isUniversal
    (inverseImageStructureMap p) M (relativeOnPullback p D)
  refine ⟨g, ?_, fun t ht => uniq t ?_⟩
  · exact PresheafOfModulesOfCommRing.Derivation.ext (funext fun W => AddMonoidHom.ext fun a =>
      PresheafOfModulesOfCommRing.Derivation.congr_d hg (X := W) a)
  · exact PresheafOfModulesOfCommRing.Derivation.ext (funext fun W => AddMonoidHom.ext fun a =>
      PresheafOfModulesOfCommRing.Derivation.congr_d ht (X := W) a)

/-- Uniqueness gives an isomorphism from any other model satisfying
the project's universal property to the Stacks model. -/
theorem relativeDifferentials_iso {M : X.Modules} (h : IsKaehlerDifferentialSheaf p M) :
    Nonempty (M ≅ p.relativeDifferentials) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := stacks_differentials p
  obtain ⟨f, hf⟩ := (hd _).surjective e
  obtain ⟨g, hg⟩ := (he _).surjective d
  dsimp only at hf hg
  refine ⟨⟨f, g, (hd _).injective ?_, (he _).injective ?_⟩⟩
  · exact show (d.postcomp f.val).postcomp g.val = d from hf.symm ▸ hg
  · exact show (e.postcomp g.val).postcomp f.val = e from hg.symm ▸ hf

/-- A top exterior power of Stacks' relative differentials represents the
specified canonical line over any characteristic-zero field. -/
theorem canonical_iso_of_exterior {k : Type} [Field k] [CharZero k] [IsIntegral X]
    (π : X ⟶ sp k) [IsProper π] [Smooth π] {n : ℕ} (hn : topologicalKrullDim X = n)
    {F : X.Modules} (hex : IsExteriorPower π.relativeDifferentials F n) :
    Nonempty (F ≅ Geometry.Bridge.sheaf (Geometry.canonical π)) := by
  obtain ⟨m,M,hd,hk,_,a,ha⟩ := (Geometry.logMeaning π).canonical
  have e : m = n := by exact_mod_cast hd.symm.trans hn
  subst m
  have kM : IsKaehlerDifferentialSheaf π M := hk
  obtain ⟨i⟩ := relativeDifferentials_iso π kM
  exact Comparison.exterior_unique hex
    ⟨⟨a.app,a.natural⟩,fun N b => ha N ⟨b.app,b.natural⟩⟩ i.symm

end MSPN.KV

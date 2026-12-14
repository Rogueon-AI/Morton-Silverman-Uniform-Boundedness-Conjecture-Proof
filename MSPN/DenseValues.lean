import MSPN.FiberValues
import MSPN.FiberSquare
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! # Evaluation of sections on a dense family in a reduced open -/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf eval)
open scoped Classical Topology
noncomputable section

variable {X Y : Scheme.{0}} {K ι : Type} [Field K] {U : X.Opens} {L : X.Line}

theorem raw_dense_zero [AlgebraicGeometry.IsNoetherian X]
    (red : ∀ x ∈ U, IsReduced (X.Os x))
    {s : X.Raw} (hs : L.RegOn U s) (w : ι → X.pt K)
    (dense : (U : Set X) ⊆ closure (Set.range fun j => (w j).support))
    (h : ∀ j, (w j).eval s = 0) (x : X) (hx : x ∈ U) : s x = 0 := by
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨V,hv,hVU,a,ha⟩ := (hu.frame_iff'.mp (hs hx)).exists_mem
    (P := fun t => t ∈ U) (U.isOpen.mem_nhds hx)
  have hb : X.basicOpen a = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have hz' : z ∈ V := X.basicOpen_le a hz
    have hzU : z ∈ U := hVU z hz'
    obtain ⟨_,hf,⟨j,rfl⟩⟩ := mem_closure_iff.mp (dense hzU) _ (X.basicOpen a).isOpen hz
    have hj : (w j).support ∈ V := X.basicOpen_le a hf
    have hunit : IsUnit (X.germOs V (w j).support hj a) := (X.mem_basicOpen a _ hj).mp hf
    rw [← ha _ hj,Pi.mul_apply] at hunit
    have hr := isUnit_of_mul_isUnit_right hunit
    exact False.elim ((isUnit_iff_ne_zero.mp (hr.map (w j).evalOs)) (h j))
  have hn := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact
    (TopologicalSpace.NoetherianSpace.isCompact _) a).mpr hb
  have := red x hx
  have e : X.germOs V x hv a = 0 := (hn.map (X.germOs V x hv)).eq_zero
  rw [← ha _ hv,Pi.mul_apply] at e
  exact ((u⁻¹).isUnit.map (Pi.evalRingHom X.Os x)).mul_left_cancel
    (e.trans (mul_zero _).symm)

theorem section_dense_zero [AlgebraicGeometry.IsNoetherian X]
    (red : ∀ x ∈ U, IsReduced (X.Os x)) (w : ι → X.pt K)
    (hw : ∀ j, (w j).support ∈ U)
    (dense : (U : Set X) ⊆ closure (Set.range fun j => (w j).support))
    (s : Γ(sheaf L,U)) (h : ∀ j, value (frames L) s (w j).hom (hw j) = 0) : s = 0 := by
  let r := Comparison.raw (Iso.refl (sheaf L)) s
  have he (x : X) (hx : x ∈ U) : r x = eval L s x hx := by
    exact Comparison.raw_eval (Iso.refl (sheaf L)) s x hx
  have hz : ∀ j, (w j).eval r = 0 := by
    intro j
    rw [Scheme.pt.eval_def,he _ (hw j)]
    exact h j
  refine TopCat.Presheaf.section_ext ⟨(sheaf L).presheaf, Scheme.Modules.isSheaf _⟩ _ s 0
    fun x hx => ?_
  change germ _ s x hx = (sheaf L).presheaf.germ _ x hx 0
  rw [map_zero,← (frames L x).injective.eq_iff,map_zero]
  exact (he x hx).symm.trans (raw_dense_zero red
    (Comparison.raw_regOn (Iso.refl (sheaf L)) s) w dense hz x hx)

end
end MSPN.SheafCuts

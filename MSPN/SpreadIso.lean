import MSPN.TupleBiratMono
import MSPN.OpenProduct
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

/-! # Spreading a generic isomorphism of two lines -/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Filter Topology
noncomputable section
variable {Z X B : Scheme.{0}} [IsIntegral Z] [IsIntegral X]

theorem surjective_mapFn_of_mono (i : Z ⟶ X) [Mono i] [IsDominant i] :
    Function.Surjective i.mapFn := by
  apply TupleBirat.field_surj
  intro A inst a b h
  apply Z.ptFn_map_injective
  apply Scheme.pt.ext
  rw [← cancel_mono i]
  change (i.pt (Z.ptFn.map a)).hom = (i.pt (Z.ptFn.map b)).hom
  rw [Scheme.pt.pt_map, Scheme.pt.pt_map, i.pt_ptFn, Scheme.pt.map_map,
    Scheme.pt.map_map,h]

theorem generic_frame (i : Z ⟶ X) [Mono i] [IsDominant i]
    (hs : ∀ z, Function.Surjective (i.mapOs z)) {L : X.Line}
    {v : Z.Rawˣ} (hv : (i.lineMap L).Reg v.val) :
    ∃ u : X.Raw, ∀ z : Z, L.RegAt (i z) u ∧ IsUnit (u (i z)) := by
  obtain ⟨f,hf⟩ := surjective_mapFn_of_mono i (Z.atGen v.val)
  refine ⟨L.extendFn f, fun z => ?_⟩
  obtain ⟨a,ha⟩ := hs z (v.val z)
  have eq : X.toFn (i z) a = L.coeff (i z) * f := by
    apply i.mapFn.injective
    rw [i.mapFn_toFn,ha,(hv z).toFn,LineBundle.coeff_lineMap,map_mul,hf]
  have H : L.Regular (i z) f := ⟨a,eq⟩
  refine ⟨H.regAt_extendFn,?_⟩
  rw [show L.extendFn f (i z) = a from X.toFn_injective _ (H.toFn_extendFn.trans eq.symm)]
  apply (isUnit_map_iff (i.mapOs z) a).mp
  rw [ha]
  exact Pi.isUnit_iff.mp v.isUnit z

theorem spread_iso [IsIntegral B] (p : X ⟶ B) [IsProper p]
    (i : Z ⟶ X) [Mono i] [IsDominant i] (hs : ∀ z, Function.Surjective (i.mapOs z))
    (cover : ∀ x, p x = genericPoint B → x ∈ Set.range i) {L M : X.Line}
    (he : (i.lineMap L).Isomorphic (i.lineMap M)) :
    ∃ U : B.Opens, genericPoint B ∈ U ∧ ∀ V : B.Opens, V ≤ U →
      ((p ⁻¹ᵁ V).ι.lineMap L).Isomorphic ((p ⁻¹ᵁ V).ι.lineMap M) := by
  obtain ⟨v,hv⟩ := he
  have hv' : (i.lineMap (M/L)).Reg v.val := by
    rw [map_div]
    exact LineBundle.principal_mul_eq_iff.mp hv
  obtain ⟨u,hu⟩ := generic_frame i hs hv'
  let W : X.Opens := ⟨{x | (M/L).RegAt x u ∧ IsUnit (u x)},isOpen_iff_mem_nhds.mpr
    (fun _ h => h.1.eventually.and (h.1.eventually_isUnit h.2))⟩
  let U : B.Opens := ⟨(p '' (W : Set X)ᶜ)ᶜ,(p.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U,?_,fun V hV => ?_⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,rfl⟩ := cover x h
    exact hx (hu z)
  · let j := (p ⁻¹ᵁ V).ι
    have good (y : (p ⁻¹ᵁ V).toScheme) : j y ∈ W := by
      by_contra h
      exact (hV y.property) ⟨j y,h,rfl⟩
    have h : (j.lineMap (M/L)).Reg (j.rawMap u) := fun y =>
      LineBundle.RegAt.pull j y (good y).1
    have h' := unit_isomorphism h fun y => (j.isUnit_rawMap _ y).mpr (good y).2
    rw [map_div] at h'
    have h'' := (LineBundle.Isomorphic.refl (j.lineMap L)).mul h'
    rw [mul_one,mul_div_cancel] at h''
    exact h''

end
end MSPN

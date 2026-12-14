import MSPN.FiberRestriction

/-! # The selected part of the cut is the scheme-theoretic fiber -/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section

variable {B X : Scheme.{0}}

theorem residue_iso_of_closed (i : X ⟶ B) [IsClosedImmersion i] (x : X) :
    IsIso (i.residueFieldMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(i.residueFieldMap x).hom.injective,?_⟩
  intro t
  obtain ⟨a,rfl⟩ := X.residue_surjective x t
  obtain ⟨b,rfl⟩ := i.stalkMap_surjective x a
  exact ⟨B.residue (i x) b,ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap i x) b⟩

theorem open_of_field (x : X) (hc : IsClopen ({x} : Set X)) (hf : IsField (O x)) :
    IsOpenImmersion (X.fromSpecResidueField x) := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc.1
  refine IsOpenImmersion.iff_isIso_stalkMap.mpr ⟨⟨
    (X.fromSpecResidueField x).isClosedEmbedding.toIsEmbedding,?_⟩,?_⟩
  · rw [X.range_fromSpecResidueField]
    exact hc.2
  intro t
  let f := X.fromSpecResidueField x
  have h : IsField (X.presheaf.stalk (f t)) := by
    rw [show f t = x from X.fromSpecResidueField_apply x t]
    exact hf
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_,f.stalkMap_surjective t⟩
  let _ := h.toField
  exact (f.stalkMap t).hom.injective

theorem point_in_cut [AlgebraicGeometry.IsNoetherian B]
    (D : B.IdealSheafData) (y : B) (hy : IsClosed ({y} : Set B))
    (he : idealAt D y = maximalIdeal (O y)) :
    ∃ i : Spec (B.residueField y) ⟶ D.subscheme, IsOpenImmersion i ∧
      i ≫ D.subschemeι = B.fromSpecResidueField y := by
  have hyD : y ∈ Set.range D.subschemeι := by
    by_contra hn
    rw [D.range_subschemeι] at hn
    exact (inferInstance : (maximalIdeal (O y)).IsMaximal).ne_top
      (he.symm.trans ((idealAt_top_iff D y).mpr hn))
  obtain ⟨z,rfl⟩ := hyD
  have hc := clopen_preimage D _ hy he
  rw [show D.subschemeι ⁻¹' {D.subschemeι z} = ({z} : Set D.subscheme) by
    ext a; exact D.subschemeι.isClosedEmbedding.injective.eq_iff] at hc
  have hf := isField_of_maximal (D.subschemeι.stalkMap z).hom
    (D.subschemeι.stalkMap_surjective z) ((idealAt_image D z).symm.trans he)
  have := open_of_field z hc hf
  have := residue_iso_of_closed D.subschemeι z
  let f := Spec.map (D.subschemeι.residueFieldMap z)
  have : IsIso f := by unfold f; infer_instance
  refine ⟨inv f ≫ D.subscheme.fromSpecResidueField z, inferInstance, ?_⟩
  rw [Category.assoc,← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  exact IsIso.inv_hom_id_assoc f _

namespace BaseCut
variable {A : X.Line} {b : ℕ} (C : BaseCut X A b)

theorem cartesian :
    ∃ u : C.U.toScheme ⟶ Spec (C.B.residueField C.y),
      IsPullback (C.U.ι ≫ C.i) u C.p (C.B.fromSpecResidueField C.y) := by
  let D := C.baseIdeal
  obtain ⟨i,hi,he⟩ := point_in_cut D C.y C.closed
    ((intersection_stalk C.sections b C.y).trans C.full)
  let r : C.Z ⟶ D.subscheme := (D.comapIso C.p).hom ≫ pullback.snd _ _
  have hpb : IsPullback C.i r C.p D.subschemeι := by
    refine (IsPullback.of_hasPullback C.p D.subschemeι).of_iso
      (D.comapIso C.p).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp only [Iso.refl_hom, Category.comp_id]
      exact (D.comapIso_inv_subschemeι C.p).symm
    · simp only [Iso.refl_hom, Category.comp_id]
      exact (Iso.inv_hom_id_assoc (D.comapIso C.p) (pullback.snd _ _)).symm
  have eq : r ⁻¹ᵁ i.opensRange = C.U := by
    ext x
    change r x ∈ Set.range i ↔ C.p (C.i x) = C.y
    have hx : D.subschemeι (r x) = C.p (C.i x) := congrArg (fun a : C.Z ⟶ C.B => a x) hpb.w.symm
    rw [← hx,← Set.mem_singleton_iff,← C.B.range_fromSpecResidueField,← he]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,congrArg D.subschemeι ht⟩
    · rintro ⟨t,ht⟩
      exact ⟨t,D.subschemeι.isClosedEmbedding.injective ht⟩
  have range : Set.range (C.U.ι ≫ r) ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    exact eq.ge (show C.U.ι x ∈ C.U from x.property)
  let u := IsOpenImmersion.lift i (C.U.ι ≫ r) range
  have top : IsPullback u C.U.ι i r := IsOpenImmersion.isPullback _ _ _ _
    (IsOpenImmersion.lift_fac _ _ range).symm
    (eq.trans (SetLike.coe_injective C.U.range_ι.symm))
  have h := top.paste_vert hpb.flip
  rw [he] at h
  exact ⟨u,h.flip⟩

end BaseCut
end
end MSPN.SheafCuts

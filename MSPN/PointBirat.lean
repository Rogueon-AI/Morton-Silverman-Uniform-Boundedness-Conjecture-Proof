import MSPN.PointSegre
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Finite birational maps on the projective point sets -/
namespace MSPN.PointClosure
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Projectivization MvPolynomial
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K : Type} [Field K] {q n : ℕ} {Y : Scheme.{0}}

variable {A : Set (Pt K n)} (B : Model A)

theorem Model.point_φ (x : A) : point (B.φ.pt (B.m x)) = x.val := by
  rw [(B.represents x).unique (rep x.val),point_proj]

theorem Model.closed_lift : IsClosedImmersion (prod.lift B.π B.φ) := by
  have e : prod.lift B.π B.φ = B.i := prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)
  rw [e]
  infer_instance

theorem Model.rational_lift (hc : IsClosed A) (y : B.X.pt K) (hy : rational B.π y) :
    ∃ x, B.m x = y := by
  have := B.closed_lift
  have he := dense_imagePoints B.π B.φ B.m B.over B.dense
  simp only [B.point_φ,Subtype.range_val,hc.closure_eq] at he
  have h := mem_imagePoints B.π B.φ y hy
  rw [← he] at h
  refine ⟨⟨_,h⟩,point_inj B.π B.φ (B.over _) hy ?_⟩
  exact B.point_φ _

variable (ν : Y ⟶ B.X) (φ : Y ⟶ PSpace (Fin (q+1)))
  [IsClosedImmersion (prod.lift (ν ≫ B.π) φ)]

theorem Model.finite_fiber [IsFinite ν] (w : Pt K n) :
    {x ∈ imagePoints (ν ≫ B.π) φ |
      induced (ν ≫ B.π) φ (point ∘ (ν ≫ B.φ).pt) x = w}.Finite := by
  have hf := ((ν ≫ B.i).finite_preimage_singleton (pt w).support).image
    (prod.lift (ν ≫ B.π) φ)
  apply (hf.preimage support_inj.injOn).subset
  rintro x ⟨hx,he⟩
  obtain ⟨y,hy,rfl⟩ := all_image (ν ≫ B.π) φ hx
  rw [induced_eq _ _ _ _ hy,Function.comp_apply,Scheme.pt.pt_comp] at he
  refine ⟨y.support,?_,congrArg Scheme.pt.support (lift_point _ _ _ hy)⟩
  change (ν ≫ B.i) y.support = (pt w).support
  have hb : rational B.π (ν.pt y) := by
    unfold rational
    rw [← Scheme.pt.pt_comp]
    exact hy
  have e : prod.lift B.π B.φ = B.i := prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)
  have h := lift_point B.π B.φ (ν.pt y) hb
  rw [e,he] at h
  exact congrArg Scheme.pt.support h

theorem Model.open_lift [IsIntegral Y] [IsSeparated ν] (hν : Birat ν) :
    ProjectiveOpenLift (imagePoints (ν ≫ B.π) φ) A
      (induced (ν ≫ B.π) φ (point ∘ (ν ≫ B.φ).pt)) := by
  let U := ν ⁻¹ᵁ isoLocus ν
  let j := U.ι ≫ ν
  have : IsOpenImmersion j := by
    unfold j U
    rw [← morphismRestrict_ι]
    infer_instance
  obtain ⟨V,hV,e⟩ := isOpen_induced_iff.mp (j.isOpenEmbedding.isOpen_range.preimage B.cont)
  have inside (x : A) : x.val ∈ V ↔ (B.m x).support ∈ Set.range j := by
    exact Set.ext_iff.mp e x
  let D := A ∩ V
  let w (x : D) : A := ⟨x.val,x.property.1⟩
  let u (x : D) := (B.m (w x)).lift j ((inside _).mp x.property.2)
  have hu (x : D) : j.pt (u x) = B.m (w x) := Scheme.pt.pt_lift ..
  let b (x : D) := U.ι.pt (u x)
  have hb (x : D) : ν.pt (b x) = B.m (w x) := hu x
  have hr (x : D) : rational (ν ≫ B.π) (b x) := by
    unfold rational
    rw [Scheme.pt.pt_comp,hb]
    exact B.over _
  have hd : DenseRange fun i => (b i).support := by
    apply dense_iff_inter_open.mpr
    intro O ho hn
    obtain ⟨x,hx,hU⟩ := dense_iff_inter_open.mp hν.dense_preimage_isoLocus O ho hn
    have hp : (U.ι ⁻¹' O).Nonempty := ⟨⟨x,hU⟩,hx⟩
    obtain ⟨t,ht⟩ := B.dense.exists_mem_open (j.isOpenMap _ (ho.preimage U.ι.continuous))
      (hp.image j)
    let r : D := ⟨t.val,t.property,(inside t).mpr (Set.image_subset_range _ _ ht)⟩
    obtain ⟨z,hz,he⟩ := ht
    have eq : z = (u r).support := j.injective (he.trans (congrArg Scheme.pt.support (hu r)).symm)
    exact ⟨U.ι (u r).support,eq ▸ hz,r,rfl⟩
  obtain ⟨x,_⟩ := hd.exists_mem_open isOpen_univ Set.univ_nonempty
  refine ⟨V,hV,⟨x.val,x.property⟩,fun i => point (φ.pt (b i)),?_,
    dense_imagePoints _ _ _ hr hd,?_⟩
  · apply cont_imagePoints _ _ _ hr
    apply U.ι.continuous.comp
    apply j.isOpenEmbedding.isInducing.continuous_iff.mpr
    have hw : Continuous w := continuous_subtype_val.subtype_mk _
    exact (B.cont.comp hw).congr fun i => (congrArg Scheme.pt.support (hu i)).symm
  · intro i
    rw [induced_eq _ _ _ _ (hr i),Function.comp_apply,Scheme.pt.pt_comp,hb,B.point_φ]

end
end MSPN.PointClosure

import MSPN.CorePoints

/-! # Projective rational points of a closed immersion -/
namespace MSPN.PointClosure
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Projectivization MvPolynomial
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K : Type} [Field K] {q : ℕ} {Y : Scheme.{0}}

theorem proj_bijective : Function.Bijective (proj (K := K) (N := q)) := by
  constructor
  · intro x y h
    obtain ⟨u,hu⟩ := ((rep x).eq_iff (rep y)).mp h
    exact x.mk_rep.symm.trans (((mk_eq_mk_iff K _ _ _ _).mpr ⟨u⁻¹,by
      rw [← hu,inv_smul_smul]⟩).trans y.mk_rep)
  · intro x
    obtain ⟨v,hv⟩ := PSpace.exists_rep x
    obtain ⟨i,hi⟩ := hv.unimod.exists_isUnit
    have hn : v ≠ 0 := Function.ne_iff.mpr ⟨i,hi.ne_zero⟩
    exact ⟨mk K v hn,(rep_mk hn).unique hv⟩

def point : (PSpace (Fin (q+1))).pt K → Pt K q :=
  (Equiv.ofBijective proj proj_bijective).symm

@[simp] theorem proj_point (x : (PSpace (Fin (q+1))).pt K) :
    proj (point x) = x := (Equiv.ofBijective proj proj_bijective).apply_symm_apply x

@[simp] theorem point_proj (x : Pt K q) : point (proj x) = x :=
  (Equiv.ofBijective proj proj_bijective).symm_apply_apply x

theorem point_eq_mk {x : (PSpace (Fin (q+1))).pt K} {v : Fin (q+1) → K} (hv : v ≠ 0)
    (h : PSpace.Rep x v) : point x = mk K v hv := by
  rw [h.unique (rep_mk hv),point_proj]

def rational (π : Y ⟶ Sp K) (y : Y.pt K) := (π.pt y).toRingHom = RingHom.id K

theorem rational_eq {π : Y ⟶ Sp K} {y : Y.pt K} (h : rational π y) :
    π.pt y = Sp.pt (RingHom.id K) := by
  apply Scheme.pt.ext
  rw [← Sp.map_pre (π.pt y).hom]
  exact congrArg Sp.map h

theorem lift_point (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace (Fin (q+1))) (y : Y.pt K)
    (h : rational π y) : (prod.lift π φ).pt y = pt (point (φ.pt y)) := by
  apply Scheme.pt.ext
  change y.hom ≫ prod.lift π φ = prod.lift (𝟙 _) (proj (point (φ.pt y))).hom
  rw [proj_point]
  apply prod.hom_ext
  · rw [Category.assoc,prod.lift_fst,prod.lift_fst,← Scheme.pt.hom_pt π,rational_eq h,Sp.hom_pt,Sp.map_id]
  · rw [Category.assoc,prod.lift_snd,prod.lift_snd,Scheme.pt.hom_pt]

theorem point_snd (x : Pt K q) :
    (prod.snd : ambient K q ⟶ _).pt (pt x) = proj x :=
  Scheme.pt.ext (prod.lift_snd ..)

theorem point_fst (x : Pt K q) : rational (prod.fst : ambient K q ⟶ _) (pt x) := by
  change Sp.pre (prod.lift (𝟙 _) _ ≫ prod.fst) = _
  rw [prod.lift_fst,← Sp.map_id,Sp.pre_map]

theorem closed_test {S : Set (Pt K q)} (h : IsClosed S) :
    ∃ Z : Set (ambient K q), IsClosed Z ∧ (fun x => (pt x).support) ⁻¹' Z = S := by
  obtain ⟨n,d,P,_,hp,he⟩ := projective_closed_iff.mp h
  let π : ambient K q ⟶ Sp K := prod.fst
  let φ : ambient K q ⟶ PSpace (Fin (q+1)) := prod.snd
  let t := fun i => φ.rawMap (PSpace.X i)
  let s := fun j => π.polyRaw t (P j)
  refine ⟨⋂ j, ((ambient K q).unitOpen (s j) : Set _)ᶜ,
    isClosed_iInter fun j => (Scheme.unitOpen _ (s j)).isOpen.isClosed_compl, ?_⟩
  ext x
  have hx := he x.rep x.rep_nonzero
  rw [x.mk_rep] at hx
  rw [Set.mem_preimage, Set.mem_iInter,hx]
  apply forall_congr'
  intro j
  have hr := π.reg_polyRaw (hp j) (PSpace.generates_pull_X φ).reg
  have rep' : PSpace.Rep (φ.pt (pt x)) x.rep := by rw [point_snd]; exact rep x
  obtain ⟨u,hu⟩ := rep'.exists_unit_smul ((PSpace.hasCoords_pull_X φ).rep (pt x))
  have hv : (pt x).eval (s j) = u.val ^ d * eval x.rep (P j) := by
    rw [show s j = π.polyRaw t (P j) from rfl, Scheme.pt.eval_polyRaw,
      show (π.pt (pt x)).toRingHom = RingHom.id K from point_fst x]
    change eval (fun i => (pt x).eval (t i)) (P j) = _
    change u • x.rep = (fun i => (pt x).eval (t i)) at hu
    rw [← hu]
    exact eval_homogeneous_smul (hp j) x.rep u.val
  change (pt x).support ∉ (ambient K q).unitOpen (π.polyRaw t (P j)) ↔ _
  rw [hr.mem_unitOpen,← isUnit_map_iff (pt x).evalOs, isUnit_iff_ne_zero, not_not]
  change (pt x).eval (s j) = 0 ↔ _
  rw [hv, mul_eq_zero, or_iff_right (pow_ne_zero _ u.ne_zero)]

theorem inducing_support : Topology.IsInducing (fun x : Pt K q => (pt x).support) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp continuous_support) ?_⟩
  intro U hU
  obtain ⟨Z,hZ,e⟩ := closed_test (isClosed_compl_iff.mpr hU)
  exact ⟨Zᶜ,hZ.isOpen_compl,by rw [Set.preimage_compl,e,compl_compl]⟩

theorem support_inj : Function.Injective (fun x : Pt K q => (pt x).support) := by
  intro x y e
  have h := Scheme.pt.rational_ext _ (rational_eq (point_fst x)) (rational_eq (point_fst y)) e
  apply proj_bijective.injective
  rw [← point_snd,← point_snd,h]

variable (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace (Fin (q+1)))

def imagePoints : Set (Pt K q) :=
  (fun x => (pt x).support) ⁻¹' Set.range (prod.lift π φ)

theorem mem_imagePoints (y : Y.pt K) (h : rational π y) :
    point (φ.pt y) ∈ imagePoints π φ :=
  ⟨y.support,congrArg Scheme.pt.support (lift_point π φ y h)⟩

variable [IsClosedImmersion (prod.lift π φ)]

theorem isClosed_imagePoints : IsClosed (imagePoints π φ) :=
  (prod.lift π φ).isClosedEmbedding.isClosed_range.preimage continuous_support

theorem lift_exists {x : Pt K q} (hx : x ∈ imagePoints π φ) :
    ∃ y : Y.pt K, rational π y ∧ φ.pt y = proj x := by
  obtain ⟨m,hm⟩ := IsClosedImmersion.exists_lift_of_reduced (pt x).hom (prod.lift π φ) (by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact hx)
  let y : Y.pt K := ⟨m⟩
  have e : (prod.lift π φ).pt y = pt x := Scheme.pt.ext hm
  refine ⟨y,?_,?_⟩
  · have hr := point_fst x
    rw [← e] at hr
    unfold rational at *
    rwa [← Scheme.pt.pt_comp,prod.lift_fst] at hr
  · rw [← point_snd,← e,← Scheme.pt.pt_comp,prod.lift_snd]

end
end MSPN.PointClosure

import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import MSPN.ProjectiveTopology
import OAI.NumberTheory.Vojta.Geometry.NoetherianInduction
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # The integral projective closure of rational projective points -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Projectivization MvPolynomial
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski coneZariski
variable {K : Type} [Field K] {N : ℕ}

namespace PointClosure

abbrev ambient (K : Type) [Field K] (N : ℕ) := Sp K ⨯ PSpace (Fin (N+1))

def proj (x : Pt K N) : (PSpace (Fin (N+1))).pt K :=
  PSpace.ofVec x.rep (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp x.rep_nonzero
    exact PSpace.unimod_of_isUnit (isUnit_iff_ne_zero.mpr hi))

theorem rep (x : Pt K N) : PSpace.Rep (proj x) x.rep := PSpace.rep_ofVec _ _

theorem rep_mk {x : Fin (N+1) → K} (hx : x ≠ 0) :
    PSpace.Rep (proj (mk K x hx)) x := by
  let y := mk K x hx
  obtain ⟨a,ha⟩ := (mk_eq_mk_iff K x y.rep hx y.rep_nonzero).mp y.mk_rep.symm
  have h := (rep y).unit_smul a
  rw [ha] at h
  exact h

def pt (x : Pt K N) : (ambient K N).pt K := ⟨prod.lift (𝟙 _) (proj x).hom⟩

theorem continuous_support : Continuous (fun x : Pt K N => (pt x).support) := by
  let R := MvPolynomial (Fin (N+1)) K
  let U : (Sp R).Opens := ⨆ i : Fin (N+1), (Sp R).unitOpen (Sp.raw (X i))
  let t := fun i : Fin (N+1) => U.ι.spCoord (X i)
  have ht : (1 : U.toScheme.Line).Generates t := by
    refine ⟨fun i x => (U.ι.regAt_spCoord (X i) x).line,fun x => ?_⟩
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
    exact ⟨i,(U.ι.isUnit_rawMap _ x).mpr (Scheme.isUnit_of_mem_unitOpen hi)⟩
  let u := prod.lift (U.ι ≫ Sp.map (C : K →+* R)) ht.hom
  have mem (x : NonzeroCone K N) : (Sp.pt (eval x.val)).support ∈ U := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp x.property
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i,?_⟩
    have h : (1 : (Sp R).Line).Reg (Sp.raw (X i)) := fun z => (Sp.regAt_raw _ z).line
    apply h.mem_unitOpen.mpr
    apply (isUnit_map_iff (Sp.pt (eval x.val)).evalOs _).mp
    change IsUnit ((Sp.pt (eval x.val)).eval (Sp.raw (X i)))
    rw [Sp.eval_raw,Sp.toRingHom_pt,eval_X]
    exact isUnit_iff_ne_zero.mpr hi
  have lift (x : NonzeroCone K N) : ∃ y : U.toScheme.pt K, U.ι.pt y = Sp.pt (eval x.val) := by
    refine ⟨⟨_⟩,Scheme.pt.ext (IsOpenImmersion.lift_fac U.ι _ ?_)⟩
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact mem x
  choose y hy using lift
  have hc : Continuous (fun x => (y x).support) := by
    apply U.ι.isOpenEmbedding.isInducing.continuous_iff.mpr
    have e : U.ι ∘ (fun x => (y x).support) = evaluationPoint := by
      funext x
      rw [Function.comp_apply,← Scheme.pt.support_pt,hy]
      change PrimeSpectrum.comap (eval x.val) (IsLocalRing.closedPoint K) = _
      exact congrArg (PrimeSpectrum.comap (eval x.val)) (Subsingleton.elim _ _)
    rw [e]
    exact continuous_induced_dom
  have he (x : NonzeroCone K N) : u.pt (y x) = pt (mk' K x) := by
    have hv := ht.hasCoords.rep (y x)
    have eq : (fun i => (y x).eval (t i)) = x.val := by
      funext i
      rw [show t i = U.ι.spCoord (X i) from rfl,Scheme.Hom.eval_spCoord,hy,Sp.toRingHom_pt,eval_X]
    rw [eq] at hv
    have hφ : ht.hom.pt (y x) = proj (mk' K x) := hv.unique (rep_mk x.property)
    have hbase : (eval x.val).comp C = RingHom.id K := RingHom.ext fun _ => eval_C ..
    apply Scheme.pt.ext
    apply prod.hom_ext
    · change ((y x).hom ≫ prod.lift _ _) ≫ prod.fst = prod.lift (𝟙 _) _ ≫ prod.fst
      rw [Category.assoc,prod.lift_fst,prod.lift_fst,← Category.assoc,
        ← Scheme.pt.hom_pt U.ι,hy,Sp.hom_pt,← Sp.map_comp,hbase,Sp.map_id]
    · change ((y x).hom ≫ prod.lift _ _) ≫ prod.snd = prod.lift (𝟙 _) _ ≫ prod.snd
      rw [Category.assoc,prod.lift_snd,prod.lift_snd,← Scheme.pt.hom_pt,hφ]
  apply continuous_coinduced_dom.mpr
  exact (u.continuous.comp hc).congr fun x => congrArg Scheme.pt.support (he x)

variable {A : Set (Pt K N)}

structure Model (A : Set (Pt K N)) where
  X : Scheme.{0}
  [integral : IsIntegral X]
  i : X ⟶ ambient K N
  [closed : IsClosedImmersion i]
  m : A → X.pt K
  lift : ∀ x, i.pt (m x) = pt x.val
  cont : Continuous fun x => (m x).support
  dense : DenseRange fun x => (m x).support

attribute [instance] Model.integral Model.closed

theorem exists_model (hA : IsIrreducible A) : Nonempty (Model A) := by
  let p := fun x : Pt K N => (pt x).support
  obtain ⟨X,i,hX,hi,hr⟩ := exists_closed_subvar isClosed_closure
    ((hA.image p continuous_support.continuousOn).closure)
  have lifts (x : A) : ∃ y : X.pt K, i.pt y = pt x.val := by
    obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced (pt x.val).hom i (by
      rw [hr]
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
      exact subset_closure (Set.mem_image_of_mem p x.property))
    exact ⟨⟨g⟩, Scheme.pt.ext hg⟩
  choose m hm using lifts
  have e : i ∘ (fun x => (m x).support) = p ∘ Subtype.val :=
    funext fun x => congrArg Scheme.pt.support (hm x)
  refine ⟨⟨X,i,m,hm,?_,?_⟩⟩
  · apply i.isClosedEmbedding.isInducing.continuous_iff.mpr
    rw [e]
    exact continuous_support.comp continuous_subtype_val
  · intro x
    rw [i.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
      ← Set.range_comp,e,Set.range_comp,Subtype.range_val,← hr]
    exact Set.mem_range_self x

namespace Model
variable (V : Model A)

abbrev π := V.i ≫ prod.fst
abbrev φ := V.i ≫ prod.snd
abbrev H := V.φ.lineMap (PSpace.O1 _)

theorem projective : IsProjective V.π := by
  refine ⟨Fin (N+1),inferInstance,V.φ,?_⟩
  have e : prod.lift V.π V.φ = V.i := prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)
  rw [e]
  infer_instance

theorem ample : V.H.IsAmple := by
  have : IsAffineHom (prod.snd : Sp K ⨯ PSpace (Fin (N+1)) ⟶ PSpace (Fin (N+1))) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  exact (PSpace.isAmple_O1 _).pull_affine V.φ

theorem over (x : A) : (V.π.pt (V.m x)).toRingHom = RingHom.id K := by
  rw [π,Scheme.pt.pt_comp,V.lift]
  change Sp.pre (prod.lift (𝟙 _) _ ≫ prod.fst) = _
  rw [prod.lift_fst,← Sp.map_id,Sp.pre_map]

theorem represents (x : A) : PSpace.Rep (V.φ.pt (V.m x)) x.val.rep := by
  rw [φ,Scheme.pt.pt_comp,V.lift]
  have e : (prod.snd : ambient K N ⟶ PSpace _).pt (pt x.val) = proj x.val :=
    Scheme.pt.ext (prod.lift_snd ..)
  rw [e]
  exact rep _

end Model

end PointClosure
end
end MSPN

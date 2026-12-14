import MSPN.PointClosure
import MSPN.HomogeneousScale
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! # Realizing a presented endomorphism on the integral closure of the point set -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Projectivization MvPolynomial
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski coneZariski
variable {K : Type} [Field K] {N : ℕ}

variable {d : ℕ} {f : Pt K N → Pt K N} {A : Set (Pt K N)}

theorem Presented.realize (hf : Presented d f) {Y : Scheme.{0}} (π : Y ⟶ Sp K)
    (φ : Y ⟶ PSpace (Fin (N+1))) :
    ∃ t : Y ⟶ PSpace (Fin (N+1)),
      (t.lineMap (PSpace.O1 _)).Isomorphic ((φ.lineMap (PSpace.O1 _))^d) ∧
      ∀ (y : Y.pt K), (π.pt y).toRingHom = RingHom.id K →
      ∀ x : Pt K N, PSpace.Rep (φ.pt y) x.rep → t.pt y = PointClosure.proj (f x) := by
  obtain ⟨p,hp,hn,hf⟩ := hf
  let s := fun i => φ.rawMap (PSpace.X i)
  let t := fun i => π.polyRaw s (p i)
  have gen : ((φ.lineMap (PSpace.O1 _))^d).Generates t := by
    refine ⟨fun i => π.reg_polyRaw (hp i) (PSpace.generates_pull_X φ).reg, fun y => ?_⟩
    let z := Y.ptRes y
    let := (π.pt z).toRingHom.toAlgebra
    have hx : (fun i => z.eval (s i)) ≠ 0 := by
      obtain ⟨i,hi⟩ := ((PSpace.hasCoords_pull_X φ).rep z).unimod.exists_isUnit
      exact Function.ne_iff.mpr ⟨i,hi.ne_zero⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn _ _ hx)
    refine ⟨i,(Y.res_ne_zero_iff _ _).mp ?_⟩
    rw [← Scheme.pt.eval_ptRes]
    change z.eval (π.polyRaw s (p i)) ≠ 0
    rw [Scheme.pt.eval_polyRaw]
    exact hi
  refine ⟨gen.hom,gen.hom_lineMap,fun y hy x hx => ?_⟩
  obtain ⟨u,hu⟩ := hx.exists_unit_smul ((PSpace.hasCoords_pull_X φ).rep y)
  have ev : (fun i => y.eval (t i)) = (u^d : Kˣ) • (fun i => eval x.rep (p i)) := by
    funext i
    change y.eval (π.polyRaw s (p i)) = _
    rw [Scheme.pt.eval_polyRaw,hy]
    change eval (fun i => y.eval (s i)) (p i) = _
    change u • x.rep = (fun i => y.eval (s i)) at hu
    rw [← hu]
    exact eval_homogeneous_smul (hp i) x.rep u.val
  obtain ⟨h0,hg⟩ := hf x.rep x.rep_nonzero
  rw [x.mk_rep] at hg
  have h := gen.hasCoords.rep y
  rw [ev] at h
  rw [hg]
  exact h.unique ((PointClosure.rep_mk h0).unit_smul _)

namespace PointClosure.Model
variable (V : Model A)

theorem free : V.H.GloballyGenerated := (PSpace.generates_pull_X V.φ).globallyGenerated

theorem endomorphism (hf : Presented d f) (hs : Set.MapsTo f A A) :
    ∃ g : V.X ⟶ V.X, g ≫ V.π = V.π ∧
      (g.lineMap V.H).Isomorphic (V.H^d) ∧
      ∀ x : A, g.pt (V.m x) = V.m ⟨f x.val,hs x.property⟩ := by
  obtain ⟨t,ht,he⟩ := hf.realize V.π V.φ
  let j := prod.lift V.π t
  have eq (x : A) : j.pt (V.m x) = V.i.pt (V.m ⟨f x.val,hs x.property⟩) := by
    rw [V.lift]
    apply Scheme.pt.ext
    apply prod.hom_ext
    · change ((V.m x).hom ≫ prod.lift _ _) ≫ prod.fst = prod.lift (𝟙 _) _ ≫ prod.fst
      rw [Category.assoc,prod.lift_fst,prod.lift_fst]
      rw [← Scheme.pt.hom_pt V.π,← Sp.map_pre (V.π.pt (V.m x)).hom]
      change Sp.map (V.π.pt (V.m x)).toRingHom = 𝟙 _
      rw [V.over,Sp.map_id]
    · change ((V.m x).hom ≫ prod.lift _ _) ≫ prod.snd = prod.lift (𝟙 _) _ ≫ prod.snd
      rw [Category.assoc,prod.lift_snd,prod.lift_snd,← Scheme.pt.hom_pt t,
        he _ (V.over x) _ (V.represents x)]
  have hr : Set.range j ⊆ Set.range V.i := by
    rintro _ ⟨x,rfl⟩
    apply closure_minimal _ (V.i.isClosedEmbedding.isClosed_range.preimage j.continuous)
      (V.dense x)
    rintro _ ⟨y,rfl⟩
    exact ⟨_,(congrArg Scheme.pt.support (eq y)).symm⟩
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced j V.i hr
  refine ⟨g,?_,?_,?_⟩
  · rw [π,← Category.assoc,hg,prod.lift_fst]
  · change (g.lineMap (V.φ.lineMap (PSpace.O1 _))).Isomorphic _
    rw [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,φ,← Category.assoc,hg,prod.lift_snd]
    exact ht
  · intro x
    apply Scheme.pt.ext
    rw [← cancel_mono V.i,Scheme.pt.hom_pt,Category.assoc,hg]
    exact congrArg Scheme.pt.hom (eq x)

theorem dominant (hs : Set.MapsTo f A A) (hd : closure (f '' A) = A)
    (g : V.X ⟶ V.X) (he : ∀ x : A, g.pt (V.m x) = V.m ⟨f x.val,hs x.property⟩) :
    IsDominant g := by
  let u (x : A) : A := ⟨f x.val,hs x.property⟩
  have hu : DenseRange u := by
    intro y
    rw [closure_subtype]
    apply closure_mono (s := f '' A) _ (hd.symm ▸ y.property)
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨⟨z,hz⟩,rfl⟩,rfl⟩
  refine ⟨(V.dense.comp hu V.cont).mono ?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,congrArg Scheme.pt.support (he x)⟩

def marked (S : Set (Pt K N)) := V.m '' {x : A | x.val ∈ S}

theorem marked_dense {S : Set (Pt K N)} (hd : closure (S ∩ A) = A) :
    DenseRange fun t : V.marked S => t.val.support := by
  let Q := {x : A | x.val ∈ S}
  have hq : DenseRange (Subtype.val : Q → A) := by
    rw [DenseRange,Subtype.range_val]
    intro y
    rw [closure_subtype]
    apply closure_mono (s := S ∩ A) _ (hd.symm ▸ y.property)
    intro z hz
    exact ⟨⟨z,hz.2⟩,hz.1,rfl⟩
  refine (V.dense.comp hq V.cont).mono ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨_,⟨x.val,x.property,rfl⟩⟩,rfl⟩

theorem marked_stable {S : Set (Pt K N)} (hs : Set.MapsTo f A A)
    (hs' : Set.MapsTo f (S ∩ A) (S ∩ A))
    (g : V.X ⟶ V.X) (he : ∀ x : A, g.pt (V.m x) = V.m ⟨f x.val,hs x.property⟩) :
    Set.MapsTo g.pt (V.marked S) (V.marked S) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,(hs' ⟨hx,x.property⟩).1,(he x).symm⟩

end PointClosure.Model
end
end MSPN

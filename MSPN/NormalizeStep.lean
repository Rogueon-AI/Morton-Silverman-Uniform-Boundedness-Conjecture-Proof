import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
import MSPN.SpreadIso

/-! # Finite normalization of a return map in characteristic zero -/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {K : Type} [Field K] [CharZero K] {W : Scheme.{0}} [IsIntegral W]

theorem finite_normalization (π : W ⟶ Sp K) [LocallyOfFiniteType π] :
    IsFinite W.ptFn.hom.fromNormalization := by
  apply W.ptFn.hom.finite_fromNormalization π
  rw [π.ptFn_comp_sp, Sp.pre_map]
  exact π.essFiniteType_spFn

theorem birat_normalization (π : W ⟶ Sp K) [LocallyOfFiniteType π] :
    Birat W.ptFn.hom.fromNormalization := by
  let η := W.ptFn.hom
  have := finite_normalization π
  have h : IsDominant (η.toNormalization ≫ η.fromNormalization) := by
    rw [η.toNormalization_fromNormalization]
    exact inferInstanceAs (IsDominant W.ptFn.hom)
  have := IsDominant.of_comp η.toNormalization η.fromNormalization
  have : Mono (η.toNormalization ≫ η.fromNormalization) := by
    rw [η.toNormalization_fromNormalization]
    exact inferInstanceAs (Mono (W.fromSpecStalk (genericPoint W)))
  apply birat_iff_bijective_mapFn.mpr
  refine ⟨η.fromNormalization.mapFn.injective,fun x => ?_⟩
  obtain ⟨a,ha⟩ := surjective_mapFn_of_mono (η.toNormalization ≫ η.fromNormalization)
    (η.toNormalization.mapFn x)
  rw [Scheme.Hom.mapFn_comp,RingHom.comp_apply] at ha
  exact ⟨a,η.toNormalization.mapFn.injective ha⟩

theorem lift_normalization (g : W ⟶ W) [IsDominant g] :
    ∃ G : W.ptFn.hom.normalization ⟶ W.ptFn.hom.normalization, IsDominant G ∧
      G ≫ W.ptFn.hom.fromNormalization = W.ptFn.hom.fromNormalization ≫ g := by
  let η := W.ptFn.hom
  have h : (Sp.map g.mapFn ≫ η.toNormalization) ≫ η.fromNormalization =
      η.toNormalization ≫ η.fromNormalization ≫ g := by
    rw [Category.assoc,η.toNormalization_fromNormalization,← Category.assoc,
      η.toNormalization_fromNormalization,g.ptFn_comp]
  obtain ⟨G,hG,hν⟩ := (IntegralLLP.toNormalization η).lift h
  have := dominant_Sp g.mapFn g.mapFn.injective
  have : IsDominant (η.toNormalization ≫ G) := by rw [hG]; infer_instance
  exact ⟨G,IsDominant.of_comp η.toNormalization G,hν⟩

theorem normalize_step (π : W ⟶ Sp K) [IsProper π] (g : W ⟶ W) [IsDominant g]
    {H : W.Line} (ha : H.IsAmple) (hf : H.GloballyGenerated) :
    ∃ (X : Scheme.{0}) (ν : X ⟶ W) (G : X ⟶ X),
      IsIntegral X ∧ (∀ x : X, IsIntegrallyClosed (X.Os x)) ∧
      IsFinite ν ∧ Birat ν ∧ IsProper (ν ≫ π) ∧
      IsDominant G ∧ G ≫ ν = ν ≫ g ∧
      (ν.lineMap H).IsAmple ∧ (ν.lineMap H).GloballyGenerated := by
  have h := finite_normalization π
  obtain ⟨G,hG,hν⟩ := lift_normalization g
  exact ⟨_,_,G,inferInstance,fun x => (W.ptFn.hom.normal_normalization x).2,
    h,birat_normalization π,inferInstance,hG,hν,ha.pull_affine _,hf.pull _⟩

end
end MSPN

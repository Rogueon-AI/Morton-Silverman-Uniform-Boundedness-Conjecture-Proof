import MSPN.TransformedBasis
import MSPN.OrbitMaps
import MSPN.WedgeTransport
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre

/-! # The complete system of a very ample bundle gives a closed embedding

A transformed basis spans every very ample subsystem. Two test maps agreeing
in the transformed coordinates agree in the subsystem, even over nonreduced
test schemes. Properness then turns this monomorphism into a closed immersion.
-/
namespace MSPN
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Projectivization
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open SectionGluing
open scoped Classical
noncomputable section

namespace BirationalSystems.Invariant
variable {K : Type} [Field K] {X : Scheme.{0}} {q r : ℕ}
  {π : X ⟶ Sp K} {H : X.Line} (V : Invariant π H)
  (v : Basis (Fin (q+1)) K (restriction V.p π V.over H))
  (T : (Fin (q+1) → K) ≃ₗ[K] (Fin (r+1) → K))

theorem transformed_spans {a : Fin (r+1) → X.Raw} (ha : H.Generates a)
    (ev : ∀ t, (fun i => (V.p t).eval (a i)) = T (fun i => (v i).val t))
    (u : X.Raw) (hu : H.Reg u) :
    ∃ c : Fin (r+1) → K, u = ∑ j, π.spCoord (c j) * a j := by
  have := V.base
  let w : restriction V.p π V.over H := ⟨restrict V.p u,u,hu,rfl⟩
  let F : (Fin (r+1) → K) →ₗ[K] K :=
    (∑ i, v.repr w i • (LinearMap.proj i : (Fin (q+1) → K) →ₗ[K] K)).comp T.symm.toLinearMap
  let c (j : Fin (r+1)) := F (Pi.single j 1)
  refine ⟨c,SectionGluing.ext V.p V.dense hu
    (LineBundle.reg_sum fun j _ => (ha.reg j).left_mul' (π.regAt_spCoord _)) ?_⟩
  funext t
  let b := fun j => (V.p t).eval (a j)
  have h : F b = w.val t := by
    unfold F b
    rw [ev,LinearMap.comp_apply,LinearEquiv.coe_coe,T.symm_apply_apply]
    have he := congrArg (fun z : restriction V.p π V.over H => z.val t) (v.sum_repr w)
    simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at he
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul] using he
  have e : ∑ j, b j • (Pi.single j 1 : Fin (r+1) → K) = b := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  simp only [restrict,map_sum,map_mul,Scheme.Hom.eval_spCoord,V.over,RingHom.id_apply]
  change w.val t = ∑ j, c j * b j
  rw [← h,← congrArg F e,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

private theorem embedding_of_spans {a : Fin (r+1) → X.Raw} (ha : H.Generates a)
    [IsProper π] (h : H.IsVeryAmple π)
    (spans : ∀ u, H.Reg u → ∃ c : Fin (r+1) → K, u = ∑ j, π.spCoord (c j) * a j) :
    IsClosedImmersion (prod.lift π ha.hom) := by
  obtain ⟨σ,_,u,hu,_⟩ := LineBundle.isVeryAmple_iff.mp h
  choose c hc using fun i => spans (u i) (hu.reg i)
  rw [IsClosedImmersion.iff_isProper_and_mono,← IsProper.comp_iff (g := prod.fst),prod.lift_fst]
  refine ⟨inferInstance,⟨?_⟩⟩
  intro Z f g e
  have ep := congrArg (· ≫ prod.fst) e
  have ea := congrArg (· ≫ prod.snd) e
  simp only [Category.assoc,prod.lift_fst,prod.lift_snd] at ep ea
  rw [← cancel_mono (prod.lift π hu.hom)]
  apply prod.hom_ext
  · simpa only [Category.assoc,prod.lift_fst] using ep
  · simp only [Category.assoc,prod.lift_snd]
    obtain ⟨z,hz⟩ := ((ha.hasCoords.comp f).eq_iff (ha.hasCoords.comp g)).mp ea
    apply ((hu.hasCoords.comp f).eq_iff (hu.hasCoords.comp g)).mpr
    refine ⟨z,fun i => ?_⟩
    rw [hc]
    simp only [map_sum,map_mul,Finset.mul_sum,← Scheme.Hom.comp_spCoord,ep]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm,hz]

theorem complete_embedding (φ : X ⟶ PSpace (Fin (r+1))) (h : H.IsVeryAmple π)
    (he : ∀ t, PSpace.Rep (φ.pt (V.p t))
      (Projectivization.map T.toLinearMap T.injective (V.imagePoint v t)).rep) :
    IsClosedImmersion (prod.lift π φ) := by
  have := V.base
  have := V.proper
  obtain ⟨a,ha,ev⟩ := V.transformed_generates v T
  have eq (t) : ha.hom.pt (V.p t) = φ.pt (V.p t) := by
    have hr := ha.hasCoords.rep (V.p t)
    rw [ev] at hr
    let w := T (fun i => (v i).val t)
    have hw : w ≠ 0 := (map_ne_zero_iff _ T.injective).mpr (V.at_nonzero v t)
    have e : Projectivization.mk K w hw =
        Projectivization.map T.toLinearMap T.injective (V.imagePoint v t) := rfl
    obtain ⟨c,hc,hc'⟩ := WedgeDescent.rep_rescales hw e
    have hp := he t
    rw [hc'] at hp
    exact (hr.unit_smul (Units.mk0 c hc)).unique hp
  have e : ha.hom = φ := by
    apply (ha.hasCoords.eq_iff_cross (PSpace.hasCoords_pull_X φ)).mpr
    intro i j
    have hb := PSpace.generates_pull_X φ
    apply SectionGluing.ext V.p V.dense ((ha.reg i).mul (hb.reg j)) ((ha.reg j).mul (hb.reg i))
    funext t
    have hr := ha.hasCoords.rep (V.p t)
    rw [eq] at hr
    simp only [restrict,map_mul]
    exact hr.cross ((PSpace.hasCoords_pull_X φ).rep (V.p t)) i j
  rw [← e]
  exact embedding_of_spans ha h (V.transformed_spans v T ha ev)

end BirationalSystems.Invariant

namespace NormalModel
open BirationalSystems
variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c}

theorem complete_embedding (M : NormalModel C) (T : CoordinateChange s M.q)
    (φ : M.X ⟶ PSpace (Fin (M.q+1))) (h : M.H.IsVeryAmple M.π)
    (he : ∀ t, PSpace.Rep (φ.pt (M.V.p t)) (projectivity T (M.V.imagePoint M.v t)).rep) :
    IsClosedImmersion (prod.lift M.π φ) :=
  M.V.complete_embedding M.v T φ h he

theorem Coordinates.closedImmersion {M : NormalModel C} {R : ResolutionChart M.π M.H}
    {A : PairLift.GeoMarks (M.lift R) L} (H : M.Coordinates R A) (h : M.H.IsVeryAmple M.π) :
    IsClosedImmersion (prod.lift M.π H.φ) := by
  refine M.V.complete_embedding M.v A.T H.φ h fun t => ?_
  have he := H.values t
  rw [A.linear] at he
  exact he

end NormalModel
end
end MSPN

import MSPN.BasisClosure
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
# The projective morphism for a transformed basis

A basis specified only by its evaluations on a dense marking is lifted to
global sections. Equality of those evaluations detects every linear relation,
so the sections still generate after an invertible change of coordinates.
-/
namespace MSPN.BirationalSystems.Invariant
open AlgebraicGeometry CategoryTheory Module Projectivization
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open MSPN.SectionGluing
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {X : Scheme.{0}} {q r : ℕ}
  {π : X ⟶ Sp K} {H : X.Line} (V : Invariant π H)
  (v : Basis (Fin (q+1)) K (restriction V.p π V.over H))
  (T : (Fin (q+1) → K) ≃ₗ[K] (Fin (r+1) → K))

private theorem lin {I J : Type} [Fintype I] [DecidableEq I]
    (F : (I → K) ≃ₗ[K] (J → K)) (a : I → K) (j : J) :
    F a j = ∑ i, F (Pi.single i 1) j * a i := by
  have e : ∑ i, a i • (Pi.single i 1 : I → K) = a := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg (fun z => F z j) e
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private theorem combination {I : Type} [Fintype I] {a : I → X.Raw}
    (ha : ∀ i, H.Reg (a i)) (c : I → K) :
    H.Reg (∑ i, π.spCoord (c i) * a i) :=
  LineBundle.reg_sum fun i _ => (ha i).left_mul' (π.regAt_spCoord _)

private theorem combination_eval {I : Type} [Fintype I]
    (a : I → X.Raw) (c : I → K) (t : V.T) :
    (V.p t).eval (∑ i, π.spCoord (c i) * a i) = ∑ i, c i * (V.p t).eval (a i) := by
  simp only [map_sum,map_mul,Scheme.Hom.eval_spCoord,V.over,RingHom.id_apply]

private theorem unit_of_combination {I : Type} [Fintype I] {a : I → X.Raw}
    (ha : ∀ i, H.Reg (a i)) {s : X.Raw} (hs : H.Reg s) (x : X) (hx : IsUnit (s x))
    (c : I → K) (h : ∀ t, (V.p t).eval s = ∑ i, c i * (V.p t).eval (a i)) :
    ∃ i, IsUnit (a i x) := by
  have := V.base
  have he : s = ∑ i, π.spCoord (c i) * a i := by
    apply SectionGluing.ext V.p V.dense hs (combination ha c)
    exact funext fun t => (h t).trans (V.combination_eval a c t).symm
  rw [he,Finset.sum_apply] at hx
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum hx
  exact ⟨i,isUnit_of_mul_isUnit_right hi⟩

theorem basis_generates :
    ∃ a : Fin (q+1) → X.Raw, H.Generates a ∧
      ∀ t i, (V.p t).eval (a i) = (v i).val t := by
  choose a ha he using fun i => (show ∃ a, H.Reg a ∧ restrict V.p a = (v i).val
    from (v i).property)
  have ev (t : V.T) (i) : (V.p t).eval (a i) = (v i).val t := congrFun (he i) t
  refine ⟨a,⟨ha,?_⟩,ev⟩
  intro x
  obtain ⟨s,hs,hx⟩ := V.free x
  let w : restriction V.p π V.over H := ⟨restrict V.p s,s,hs,rfl⟩
  apply V.unit_of_combination ha hs x hx (fun i => v.repr w i)
  intro t
  have h := congrArg (fun z : restriction V.p π V.over H => z.val t) (v.sum_repr w)
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at h
  simp only [ev]
  exact h.symm

theorem transformed_generates :
    ∃ a : Fin (r+1) → X.Raw, H.Generates a ∧
      ∀ t, (fun i => (V.p t).eval (a i)) = T (fun i => (v i).val t) := by
  obtain ⟨s,hs,he⟩ := V.basis_generates v
  let a (j : Fin (r+1)) := ∑ i, π.spCoord (T (Pi.single i 1) j) * s i
  have ha (j) : H.Reg (a j) := combination hs.reg (fun i => T (Pi.single i 1) j)
  have ev (t : V.T) : (fun i => (V.p t).eval (a i)) = T (fun i => (v i).val t) := by
    funext j
    rw [lin T]
    simp only [a,V.combination_eval,he]
  refine ⟨a,⟨ha,?_⟩,ev⟩
  intro x
  obtain ⟨i,hi⟩ := hs.exists_isUnit x
  apply V.unit_of_combination ha (hs.reg i) x hi (fun j => T.symm (Pi.single j 1) i)
  intro t
  have e := lin T.symm (fun j => (V.p t).eval (a j)) i
  rw [ev,T.symm_apply_apply] at e
  rw [he]
  exact e

theorem transformed_basis :
    ∃ φ : X ⟶ PSpace (Fin (r+1)),
      (φ.lineMap (PSpace.O1 _)).Isomorphic H ∧ ∀ t,
        PSpace.Rep (φ.pt (V.p t))
          (Projectivization.map T.toLinearMap T.injective (V.imagePoint v t)).rep := by
  obtain ⟨a,ha,he⟩ := V.transformed_generates v T
  refine ⟨ha.hom,ha.hom_lineMap,fun t => ?_⟩
  have hr := ha.hasCoords.rep (V.p t)
  rw [he] at hr
  let y := Projectivization.map T.toLinearMap T.injective (V.imagePoint v t)
  let w := T (fun i => (v i).val t)
  have hw : w ≠ 0 := (map_ne_zero_iff _ T.injective).mpr (V.at_nonzero v t)
  have e : Projectivization.mk K w hw = y := rfl
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' K _ _ y.rep_nonzero hw).mp (y.mk_rep.trans e.symm)
  have hn : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact y.rep_nonzero hc.symm
  rw [← hc]
  exact hr.unit_smul (Units.mk0 c hn)

end
end MSPN.BirationalSystems.Invariant

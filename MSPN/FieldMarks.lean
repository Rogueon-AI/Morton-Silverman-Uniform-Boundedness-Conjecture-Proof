import MSPN.FieldEquations
import MSPN.ScalarRigidity
import MSPN.MultiplierGluing
import MSPN.PointReturn

/-! # Testing the equations of the embedded image on marked points -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry MvPolynomial SectionGluing
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K F I : Type} [Field K] [Field F] {E : Subfield K} {q d R : ℕ}
  {X T : Scheme.{0}}

theorem subst_eval_smul (π : X ⟶ Sp K) (φ : X ⟶ PSpace (Fin (q+1)))
    (y : X.pt K) (hy : (π.pt y).toRingHom = RingHom.id K)
    (x : Pt K q) (he : PSpace.Rep (φ.pt y) x.rep) :
    ∃ u : Kˣ, ∀ (d : ℕ) (p : MvPolynomial (Fin (q+1)) K), p.IsHomogeneous d →
      y.eval (substCoords π φ p) = u.val ^ d * eval x.rep p := by
  obtain ⟨u,hu⟩ := he.exists_unit_smul ((PSpace.hasCoords_pull_X φ).rep y)
  refine ⟨u,fun d p hp => ?_⟩
  change u • x.rep = (fun i => y.eval (φ.rawMap (PSpace.X i))) at hu
  rw [substCoords,Scheme.pt.eval_polyRaw,hy]
  change eval (fun i => y.eval (φ.rawMap (PSpace.X i))) p = _
  rw [← hu]
  exact eval_homogeneous_smul hp x.rep u.val

theorem subst_eq_zero_iff [IsIntegral X] (π : X ⟶ Sp K) (φ : X ⟶ PSpace (Fin (q+1)))
    (p : I → X.pt K) (over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id K)
    (dense : DenseRange fun i => (p i).support) (z : I → Pt K q)
    (he : ∀ i, PSpace.Rep (φ.pt (p i)) (z i).rep) {W : Set (Pt K q)}
    (hz : closure (Set.range z) = W) {P : MvPolynomial (Fin (q+1)) K}
    (hp : P.IsHomogeneous d) :
    substCoords π φ P = 0 ↔ ∀ x (hx : x ≠ 0), Projectivization.mk K x hx ∈ W → eval x P = 0 := by
  constructor
  · intro h
    apply equation_on_dense (fun i => (z i).rep) (fun i => (z i).rep_nonzero) _ hp
    · intro i
      obtain ⟨u,hu⟩ := subst_eval_smul π φ (p i) (over i) (z i) (he i)
      have e := hu d P hp
      rw [h,map_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ u.ne_zero)
    · simp only [Projectivization.mk_rep,hz,Set.Subset.rfl]
  · intro h
    apply SectionGluing.ext p dense (π.reg_polyRaw hp (PSpace.generates_pull_X φ).reg)
      (LineBundle.reg_zero _)
    funext i
    obtain ⟨u,hu⟩ := subst_eval_smul π φ (p i) (over i) (z i) (he i)
    have hi := h _ (z i).rep_nonzero (by rw [(z i).mk_rep,← hz]; exact subset_closure ⟨i,rfl⟩)
    change (p i).eval (substCoords π φ P) = (p i).eval 0
    rw [hu d P hp,hi,mul_zero,map_zero]

theorem eq_at_marks [IsIntegral X] (p : I → X.pt K)
    (dense : DenseRange fun i => (p i).support)
    (a b : X ⟶ PSpace (Fin (q+1))) (h : ∀ i, a.pt (p i) = b.pt (p i)) : a = b := by
  apply ((PSpace.hasCoords_pull_X a).eq_iff_cross (PSpace.hasCoords_pull_X b)).mpr
  intro i j
  have ha := PSpace.generates_pull_X a
  have hb := PSpace.generates_pull_X b
  apply SectionGluing.ext p dense ((ha.reg i).mul (hb.reg j)) ((ha.reg j).mul (hb.reg i))
  funext t
  have hr := (PSpace.hasCoords_pull_X a).rep (p t)
  rw [h] at hr
  simp only [restrict,map_mul]
  exact hr.cross ((PSpace.hasCoords_pull_X b).rep (p t)) i j

end
end MSPN

import MSPN.GeometricSupport

/-!
# Equations cutting out the same geometric closure over all extensions

Choose generators of the ideal spanned by the positive-degree homogeneous
equations of a set of rational points. Over any extension, the common
zero set of the chosen equations equals the closure of those points.
-/

namespace MSPN
open MvPolynomial Projectivization Set
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {N : ℕ}

theorem eval_of_projected_zero {σ : Type} (p : MvPolynomial σ L) (x : σ → L)
    (h : ∀ u : L →ₗ[K] K, eval₂ (algebraMap K L) x (projectCoefficients p u) = 0) :
    eval x p = 0 := by
  classical
  let b := Module.Free.chooseBasis K L
  let A := p.support.biUnion fun m => (b.repr (p.coeff m)).support
  let φ := algebraMap K L
  have coord (m : σ →₀ ℕ) (hm : m ∈ p.support) :
      (∑ i ∈ A, b i * φ (b.coord i (p.coeff m))) = p.coeff m := by
    have sub : (b.repr (p.coeff m)).support ⊆ A := fun i hi =>
      Finset.mem_biUnion.mpr ⟨m,hm,hi⟩
    have he := b.linearCombination_repr (p.coeff m)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
    rw [← Finset.sum_subset sub (f := fun i => b i * φ (b.coord i (p.coeff m)))]
    · refine Eq.trans (Finset.sum_congr rfl ?_) he
      intro i _
      rw [Module.Basis.coord_apply, Algebra.smul_def, mul_comm]
    · intro i _ hi
      rw [Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp hi, map_zero,mul_zero]
  have he : eval x p = ∑ i ∈ A, b i * eval₂ φ x (projectCoefficients p (b.coord i)) := by
    simp only [eval_eq x p,projectCoefficients,eval₂_sum,eval₂_monomial,Finsupp.prod,
      Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm (s := A)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_mul, coord m hm]
  rw [he]
  exact Finset.sum_eq_zero fun i _ => by rw [h, mul_zero]

theorem homogeneous_projectCoefficients {σ : Type} {p : MvPolynomial σ L} {d : ℕ}
    (hp : p.IsHomogeneous d) (u : L →ₗ[K] K) :
    (projectCoefficients p u).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  exact (hp.degree_eq_sum_deg_support hm).symm

theorem homogeneous_zero_mk {p : MvPolynomial (Fin (N+1)) K} {d : ℕ}
    (hp : p.IsHomogeneous d) (x : Fin (N+1) → K) (hx : x ≠ 0) :
    eval (mk K x hx).rep p = 0 ↔ eval x p = 0 := by
  let y := mk K x hx
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' K _ _ y.rep_nonzero hx).mp y.mk_rep
  have hn : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact y.rep_nonzero hc.symm
  change eval y.rep p = 0 ↔ _
  rw [← hc,eval_homogeneous_smul hp]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero d hn))

theorem homogeneous_zero_closed {p : MvPolynomial (Fin (N+1)) K} {d : ℕ}
    (hd : 0 < d) (hp : p.IsHomogeneous d) :
    @IsClosed _ (projectiveZariski K N) {x : Pt K N | eval x.rep p = 0} := by
  apply projective_closed_iff.mpr
  refine ⟨1,d,fun _ => p,hd,fun _ => hp,fun x hx => ?_⟩
  exact (homogeneous_zero_mk hp x hx).trans
    ⟨fun h _ => h,fun h => h (0 : Fin 1)⟩

def supportEquations (W : Set (Pt K N)) : Set (MvPolynomial (Fin (N+1)) K) :=
  {p | (∃ d > 0, p.IsHomogeneous d) ∧
    ∀ x (hx : x ≠ 0), mk K x hx ∈ W → eval x p = 0}

theorem geometric_closure_iff (W : Set (Pt K N))
    (x : Fin (N+1) → L) (hx : x ≠ 0) :
    mk L x hx ∈ @closure _ (projectiveZariski L N) (baseChangePt L '' W) ↔
      ∀ p ∈ supportEquations W, eval₂ (algebraMap K L) x p = 0 := by
  let _ := projectiveZariski L N
  let φ := algebraMap K L
  constructor
  · rintro h p ⟨⟨d,hd,hp⟩,he⟩
    have hc := homogeneous_zero_closed hd (hp.map φ)
    have sub : baseChangePt L '' W ⊆ {z : Pt L N | eval z.rep (MvPolynomial.map φ p) = 0} := by
      rintro _ ⟨z,hz,rfl⟩
      induction z using Projectivization.ind with | h y hy =>
      rw [baseChangePt_mk,mem_ofPred_eq,homogeneous_zero_mk (hp.map φ),
        ← eval₂_eq_eval_map,← eval₂_comp,he y hy hz,map_zero]
    rw [eval₂_eq_eval_map,← homogeneous_zero_mk (hp.map φ) x hx]
    exact closure_minimal sub hc h
  · intro he
    obtain ⟨n,d,P,hd,hP,eq⟩ := projective_closed_iff.mp
      (isClosed_closure (s := baseChangePt L '' W))
    apply (eq x hx).mpr
    intro i
    apply eval_of_projected_zero (K := K)
    intro u
    apply he
    refine ⟨⟨d,hd,homogeneous_projectCoefficients (hP i) u⟩,?_⟩
    intro y hy hyW
    have hm := subset_closure (mem_image_of_mem (baseChangePt L) hyW)
    rw [baseChangePt_mk] at hm
    rw [eval_projectCoefficients, (eq _ _).mp hm i, map_zero]

/-- The same finite equations work on all field extensions, including the
base field and an algebraic closure. -/
theorem finite_geometric_equations (W : Set (Pt K N)) :
    ∃ A : Finset (MvPolynomial (Fin (N+1)) K), (↑A : Set _) ⊆ supportEquations W ∧
      ∀ (L : Type) [Field L] [Algebra K L] (x : Fin (N+1) → L) (hx : x ≠ 0),
        mk L x hx ∈ @closure _ (projectiveZariski L N) (baseChangePt L '' W) ↔
          ∀ p ∈ A, eval₂ (algebraMap K L) x p = 0 := by
  have h := IsNoetherian.noetherian (Ideal.span (supportEquations W))
  obtain ⟨A,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial (Fin (N+1)) K) (supportEquations W)).mp h
  refine ⟨A,hs,?_⟩
  intro L _ _ x hx
  let I := RingHom.ker (eval₂Hom (algebraMap K L) x)
  rw [geometric_closure_iff]
  refine ⟨fun hv p hp => hv p (hs hp), ?_⟩
  intro hv p hp
  have ha : Ideal.span (A : Set (MvPolynomial (Fin (N+1)) K)) ≤ I :=
    Ideal.span_le.mpr fun q hq => hv q hq
  have hi : Ideal.span (supportEquations W) ≤ I := le_trans he.le ha
  exact hi (Ideal.subset_span hp)

end
end MSPN

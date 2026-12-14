import MSPN.ProjectFamily
import MSPN.ScalarRigidity
import MSPN.BasicLift

namespace MSPN
open MvPolynomial Projectivization
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {q d : ℕ} {τ : Type} [Fintype τ]

/-- Pick a projection nonzero at one point. Scalar rigidity extends this choice
to the entire irreducible support. -/
theorem projected_scalar (E : Subfield K) {W : Set (Pt K q)}
    (hW : @IsIrreducible _ (projectiveZariski K q) W)
    (P : Fin (q+1) → MvPolynomial (Fin (q+1)) K)
    (J : τ → MvPolynomial (Fin (q+1)) K) (b : τ → ℕ)
    (hp : ∀ i, (P i).IsHomogeneous d)
    (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : Fin (q+1) → AlgebraicClosure K, x ≠ 0 →
      (∀ t, aeval x (J t) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (hw : ∀ x (hx : x ≠ 0), mk K x hx ∈ W → ∀ t, eval x (J t) = 0)
    (hv : ∀ x (hx : x ≠ 0), mk K x hx ∈ W → (fun i => eval x (P i)) ≠ 0)
    (ha : ∀ l : K →ₗ[E] E, ∀ x (hx : x ≠ 0), mk K x hx ∈ W →
      ∃ c : K, ∀ i, eval x (projForm l (P i)) = c * eval x (P i)) :
    ∃ (l : K →ₗ[E] E) (c : K), c ≠ 0 ∧ ∀ x (hx : x ≠ 0), mk K x hx ∈ W →
      ∀ i, eval x (projForm l (P i)) = c * eval x (P i) := by
  let _ := projectiveZariski K q
  obtain ⟨z,hz⟩ := hW.nonempty
  have hm : mk K z.rep z.rep_nonzero ∈ W := by rwa [z.mk_rep]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hv z.rep z.rep_nonzero hm)
  have hex : ∃ l : K →ₗ[E] E, eval z.rep (projForm l (P i)) ≠ 0 := by
    by_contra! h
    apply hi
    apply eval_of_projected_zero (K := E)
    intro l
    rw [eval₂_eq_eval_map]
    exact h l
  obtain ⟨l,hl⟩ := hex
  obtain ⟨c,hc⟩ := scalar_rigidity hW P (fun j => projForm l (P j)) J b hp
    (fun j => projForm_homogeneous l (hp j)) hj hn hw (ha l)
  refine ⟨l,c,?_,hc⟩
  intro he
  apply hl
  rw [hc _ z.rep_nonzero hm i,he,zero_mul]

/-- A finite system of projections suffices on every extension. -/
theorem projected_system (E : Subfield K)
    (J : τ → MvPolynomial (Fin (q+1)) K) (b : τ → ℕ)
    (hj : ∀ t, (J t).IsHomogeneous (b t)) :
    ∃ (n : ℕ) (R : Fin n → MvPolynomial (Fin (q+1)) K) (a : Fin n → ℕ),
      (∀ i, (R i).IsHomogeneous (a i)) ∧
      (∀ i, ((R i).coeffs : Set K) ⊆ E) ∧
      (∀ i, ∃ (t : τ) (l : K →ₗ[E] E), R i = projForm l (J t)) ∧
      ∀ (L : Type) [CommSemiring L] [Algebra K L] (x : Fin (q+1) → L),
        (∀ i, aeval x (R i) = 0) → ∀ t, aeval x (J t) = 0 := by
  choose T hT using fun t => projection_family_all E (J t)
  let A := Σ t : τ, ↥(T t)
  let e := (Fintype.equivFin A).symm
  refine ⟨_,fun i => projForm (e i).2.val (J (e i).1),fun i => b (e i).1,
    fun i => projForm_homogeneous _ (hj _), fun i => projForm_coeffs _ _,
    fun i => ⟨_,_,rfl⟩,?_⟩
  intro L _ _ x h t
  apply hT t L x
  intro l hl
  have h' : (fun a : A => aeval x (projForm a.2.val (J a.1)) = 0) (e (e.symm ⟨t,l,hl⟩)) :=
    h (e.symm ⟨t,l,hl⟩)
  rw [e.apply_symm_apply] at h'
  exact h'

end
end MSPN

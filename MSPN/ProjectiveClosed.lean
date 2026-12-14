import MSPN.HomogeneousScale
import MSPN.ProjectiveTopology

/-!
# Finite homogeneous equations for the projective support

First express a closed set on the cone by a finite family of polynomials.
Homogenize each one at every coordinate to a common degree strictly larger
than its total degree. The extra power forces zero on the complement of the
chart. Thus these equations work also over finite fields.
-/
namespace MSPN
open MvPolynomial Set Projectivization
noncomputable section
variable {K : Type} [Field K] {N : ℕ}

def chartEquation {σ : Type} (p : MvPolynomial σ K) (j : σ) (D : ℕ) :
    MvPolynomial σ K :=
  ∑ n ∈ Finset.range (p.totalDegree + 1), homogeneousComponent n p * X j ^ (D - n)

theorem chartEquation_homogeneous {σ : Type} (p : MvPolynomial σ K) (j : σ) {D : ℕ}
    (hp : p.totalDegree < D) : (chartEquation p j D).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro n hn
  have h := (homogeneousComponent_isHomogeneous n p).mul (isHomogeneous_X_pow j (D - n))
  rw [Nat.add_sub_of_le (by have := Finset.mem_range.mp hn; omega)] at h
  exact h

theorem eval_chartEquation {σ : Type} (p : MvPolynomial σ K) (j : σ) {D : ℕ}
    (hp : p.totalDegree < D) (x : σ → K) :
    eval x (chartEquation p j D) = x j ^ D * eval ((x j)⁻¹ • x) p := by
  unfold chartEquation
  conv_rhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : n < D := by have := Finset.mem_range.mp hn; omega
  rw [map_mul, map_pow, eval_X, eval_homogeneous_smul (homogeneousComponent_isHomogeneous n p)]
  by_cases hz : x j = 0
  · rw [hz,zero_pow (by omega : D - n ≠ 0), zero_pow (by omega : D ≠ 0), mul_zero, zero_mul]
  · rw [inv_pow, ← mul_assoc, ← pow_sub₀ _ hz h.le, mul_comm]

theorem projective_closed_affine {W : Set (Pt K N)}
    (hW : @IsClosed (Pt K N) (projectiveZariski K N) W) :
    ∃ A : Finset (MvPolynomial (Fin (N+1)) K),
      ∀ x (hx : x ≠ 0), mk K x hx ∈ W ↔ ∀ p ∈ A, eval x p = 0 := by
  classical
  obtain ⟨Z,hz,h⟩ := isClosed_induced_iff.mp (isClosed_coinduced.mp hW)
  obtain ⟨I,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hz
  obtain ⟨A,hA⟩ := IsNoetherian.noetherian I
  change Ideal.span (A : Set (MvPolynomial (Fin (N+1)) K)) = I at hA
  rw [← hA, PrimeSpectrum.zeroLocus_span] at h
  refine ⟨A,fun x hx => ?_⟩
  change (⟨x,hx⟩ : NonzeroCone K N) ∈ (mk' K ⁻¹' W) ↔ _
  rw [← h, mem_preimage, PrimeSpectrum.mem_zeroLocus]
  exact ⟨fun ha p hp => ha hp, fun ha p hp => ha p hp⟩

/-- A fixed finite list of equations with one positive common degree. -/
theorem projective_closed_iff {W : Set (Pt K N)} :
    @IsClosed (Pt K N) (projectiveZariski K N) W ↔
    ∃ (n D : ℕ) (P : Fin n → MvPolynomial (Fin (N+1)) K), 0 < D ∧
      (∀ i, (P i).IsHomogeneous D) ∧
      ∀ x (hx : x ≠ 0), mk K x hx ∈ W ↔ ∀ i, eval x (P i) = 0 := by
  classical
  constructor
  · intro hW
    obtain ⟨A,hA⟩ := projective_closed_affine hW
    let D := A.sup totalDegree + 1
    have hD (p : A) : p.val.totalDegree < D :=
      Nat.lt_succ_of_le (Finset.le_sup (f := totalDegree) p.property)
    let I := A × Fin (N+1)
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    refine ⟨_, D, fun i => chartEquation (e i).1.val (e i).2 D, Nat.succ_pos _,
      fun i => chartEquation_homogeneous _ _ (hD (e i).1), ?_⟩
    intro x hx
    have mem (j : Fin (N+1)) (hj : x j ≠ 0) :
        mk K x hx ∈ W ↔ ∀ p ∈ A, eval ((x j)⁻¹ • x) p = 0 := by
      have hne := smul_ne_zero (inv_ne_zero hj) hx
      have eq := (mk_eq_mk_iff' K _ _ hne hx).mpr ⟨(x j)⁻¹,rfl⟩
      rw [← eq, hA]
    constructor
    · intro hw i
      rw [eval_chartEquation _ _ (hD (e i).1)]
      by_cases hz : x (e i).2 = 0
      · rw [hz,zero_pow (Nat.succ_ne_zero _),zero_mul]
      rw [(mem _ hz).mp hw _ (e i).1.property,mul_zero]
    · intro h
      obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
      apply (mem _ hj).mpr
      intro p hp
      have hh := h (e.symm (⟨p,hp⟩, j))
      simp only [e.apply_symm_apply] at hh
      rw [eval_chartEquation _ _ (hD ⟨p,hp⟩)] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hj)
  · rintro ⟨n,D,P,_,_,he⟩
    apply isClosed_coinduced.mpr
    apply isClosed_induced_iff.mpr
    refine ⟨_,PrimeSpectrum.isClosed_zeroLocus (range P), ?_⟩
    ext x
    rw [mem_preimage, PrimeSpectrum.mem_zeroLocus, range_subset_iff, mem_preimage, mk'_eq_mk, he]
    rfl

end
end MSPN

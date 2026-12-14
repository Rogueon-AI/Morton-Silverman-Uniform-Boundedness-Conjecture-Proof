import MSPN.DiagonalMaps
import MSPN.Target

/-!
# Split polynomial maps on projective space

Homogenize independent degree-d polynomials in the N affine coordinates.
The finite chart is a product of polynomial systems. The restriction to
infinity is the diagonal power map given by the leading coefficients.
-/

namespace MSPN

noncomputable section

open Function MortBasis Morton.Interpolation
open scoped Classical

variable {K : Type} [Field K] {N d : ℕ} (p : Fin N → Polynomial K)

/-- The N+1 homogeneous coordinate forms of the split polynomial map. -/
def splitForms (d : ℕ) : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K :=
  Fin.cons (MvPolynomial.X 0 ^ d) fun i =>
    ∑ k ∈ Finset.range (d + 1), MvPolynomial.C ((p i).coeff k) *
      (MvPolynomial.X i.succ ^ k * MvPolynomial.X 0 ^ (d - k))

theorem splitForms_homogeneous (d : ℕ) (j : Fin (N + 1)) :
    (splitForms p d j).IsHomogeneous d := by
  cases j using Fin.cases with
  | zero => simp only [splitForms, Fin.cons_zero, MvPolynomial.isHomogeneous_X_pow]
  | succ i =>
    rw [splitForms, Fin.cons_succ]
    apply MvPolynomial.IsHomogeneous.sum
    intro k hk
    have h := (MvPolynomial.isHomogeneous_X_pow (R := K) i.succ k).mul
      (MvPolynomial.isHomogeneous_X_pow 0 (d - k))
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))] at h
    exact h.C_mul _

/-- Evaluate the homogenizations by binary forms in each coordinate pair. -/
def splitVec (d : ℕ) (x : Fin (N + 1) → K) : Fin (N + 1) → K :=
  Fin.cons (x 0 ^ d) fun i => comb d (p i).coeff (x i.succ, x 0)

theorem splitForms_eval₂ {L : Type} [Field L] (φ : K →+* L) (d : ℕ)
    (x : Fin (N + 1) → L) :
    (fun j => MvPolynomial.eval₂ φ x (splitForms p d j)) =
      splitVec (fun i => (p i).map φ) d x := by
  funext j
  cases j using Fin.cases with
  | zero => simp [splitForms, splitVec]
  | succ i => simp [splitForms, splitVec, comb, mono, Polynomial.coeff_map]

/-- At infinity the degree-d coefficients are the only surviving terms. -/
def splitCoeffs (d : ℕ) : Fin (N + 1) → K :=
  Fin.cons 1 fun i => (p i).coeff d

theorem splitVec_infinity (d : ℕ) (x : Fin (N + 1) → K) (hx : x 0 = 0) :
    splitVec p d x = fun j => splitCoeffs p d j * x j ^ d := by
  funext j
  cases j using Fin.cases with
  | zero => simp [splitVec, splitCoeffs]
  | succ i =>
    rw [splitVec, Fin.cons_succ, splitCoeffs, Fin.cons_succ,
      form_homogeneous (comb_form _ _) (x i.succ) _ (1, 0) (by simp) (by simp [hx]),
      Morton.Morphism.infinity_value, mul_comm]

variable (hd : d ≠ 0) (hp : ∀ i, (p i).natDegree = d)

include hd hp in
theorem splitCoeffs_ne_zero (j : Fin (N + 1)) : splitCoeffs p d j ≠ 0 := by
  cases j using Fin.cases with
  | zero => simp [splitCoeffs]
  | succ i =>
    rw [splitCoeffs, Fin.cons_succ, ← hp i, Polynomial.coeff_natDegree]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro hz
    exact hd ((hp i).symm.trans (by rw [hz, Polynomial.natDegree_zero]))

include hd hp in
theorem splitVec_nonzero (x : Fin (N + 1) → K) (hx : x ≠ 0) : splitVec p d x ≠ 0 := by
  by_cases h : x 0 = 0
  · rw [splitVec_infinity p d x h]
    exact diagonal_nonzero d _ (splitCoeffs_ne_zero p hd hp) x hx
  · exact Function.ne_iff.mpr ⟨0, by simpa [splitVec] using pow_ne_zero d h⟩

theorem splitVec_scale (d : ℕ) (x : Fin (N + 1) → K) (t : K) :
    splitVec p d (t • x) = t ^ d • splitVec p d x := by
  funext j
  cases j using Fin.cases with
  | zero => simp [splitVec, mul_pow]
  | succ i =>
    simp only [splitVec, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    exact form_homogeneous (comb_form _ _) _ _ _ rfl rfl

/-- The morphism defined on homogeneous coordinates by the split forms. -/
def splitMap (hd : d ≠ 0) (hp : ∀ i, (p i).natDegree = d) : Pt K N → Pt K N :=
  Projectivization.lift (fun x => Projectivization.mk K _ (splitVec_nonzero p hd hp x.val x.property))
    (by
      intro x y t h
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      exact ⟨t ^ d, by rw [h, splitVec_scale]⟩)

theorem splitMap_mk (x : Fin (N + 1) → K) (hx : x ≠ 0) :
    splitMap p hd hp (Projectivization.mk K x hx) =
      Projectivization.mk K _ (splitVec_nonzero p hd hp x hx) := rfl

/-- The presentation has no common projective zero over any field extension. -/
theorem splitMap_presented : Presented d (splitMap p hd hp) := by
  refine ⟨splitForms p d, splitForms_homogeneous p d, ?_, ?_⟩
  · intro L _ _ x hx
    rw [splitForms_eval₂]
    apply splitVec_nonzero _ hd _ x hx
    intro i
    rw [Polynomial.natDegree_map, hp]
  · intro x hx
    have he : (fun j => MvPolynomial.eval x (splitForms p d j)) = splitVec p d x := by
      change (fun j => MvPolynomial.eval₂ (RingHom.id K) x (splitForms p d j)) = _
      rw [splitForms_eval₂]
      simp only [Polynomial.map_id]
    rw [he]
    exact ⟨splitVec_nonzero p hd hp x hx, rfl⟩

theorem splitMap_semiconj (i : Fin N) :
    Semiconj (chartRatio i.succ 0) (splitMap p hd hp)
      (Morton.rationalMap d (p i) 1) := by
  intro P
  induction P using Projectivization.ind with | h x hx =>
  rw [splitMap_mk, chartRatio_mk, chartRatio_mk]
  simp only [splitVec, Fin.cons_zero, Fin.cons_succ]
  by_cases h : x 0 = 0
  · simp [h, zero_pow hd, Morton.rationalMap, Polynomial.coeff_one, hd]
  · rw [ite_eq_right (pow_ne_zero d h), ite_eq_right h,
      form_homogeneous (comb_form _ _) (x 0) _ (x i.succ / x 0, 1)
        (mul_div_cancel₀ _ h).symm (by simp),
      Morton.Morphism.affine_value _ (hp i).le, mul_div_cancel_left₀ _ (pow_ne_zero d h)]
    simp [Morton.rationalMap]

/-- Infinity is invariant. Every iterate on it agrees with the corresponding
iterate of the diagonal map with coefficients 1 and the leading coefficients. -/
theorem splitMap_iterate_infinity (P : Pt K N) (h : chartRatio 0 0 P = none) (n : ℕ) :
    (splitMap p hd hp)^[n] P =
      (diagonalMap d _ (splitCoeffs_ne_zero p hd hp))^[n] P ∧
    chartRatio 0 0 ((splitMap p hd hp)^[n] P) = none := by
  have step (Q : Pt K N) (hq : chartRatio 0 0 Q = none) :
      splitMap p hd hp Q = diagonalMap d _ (splitCoeffs_ne_zero p hd hp) Q ∧
      chartRatio 0 0 (splitMap p hd hp Q) = none := by
    induction Q using Projectivization.ind with | h x hx =>
    have hz : x 0 = 0 := by
      by_contra hne
      simp [chartRatio_mk, hne] at hq
    rw [splitMap_mk, diagonalMap_mk, chartRatio_mk]
    constructor
    · apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      exact ⟨1, by rw [one_smul, splitVec_infinity p d x hz]⟩
    · simp [splitVec, hz, zero_pow hd]
  induction n with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    obtain ⟨he, hi⟩ := step _ ih.2
    exact ⟨he.trans (congrArg _ ih.1), hi⟩

/-- The N affine coordinates distinguish all points on chart zero. -/
theorem affineRatios_injOn :
    Set.InjOn (fun (P : Pt K N) (i : Fin N) => chartRatio i.succ 0 P)
      {P | chartRatio 0 0 P ≠ none} := by
  intro P hp' Q hq h
  induction P using Projectivization.ind with | h x hx =>
  induction Q using Projectivization.ind with | h y hy =>
  have hx0 : x 0 ≠ 0 := by
    intro he
    exact hp' (by simp [chartRatio_mk, he])
  have hy0 : y 0 ≠ 0 := by
    intro he
    exact hq (by simp [chartRatio_mk, he])
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨x 0 / y 0, ?_⟩
  funext j
  change x 0 / y 0 * y j = x j
  cases j using Fin.cases with
  | zero => exact div_mul_cancel₀ _ hy0
  | succ i =>
    have he := congrFun h i
    simp only [chartRatio_mk, ite_eq_right hx0, ite_eq_right hy0, Option.some.injEq] at he
    rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div, ← he, div_mul_cancel₀ _ hx0]

/-- Uniform boundedness for independent degree-d polynomials, including
all points on the hyperplane at infinity and all preperiodic tails. -/
theorem split_morton_silverman (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ (p : Fin N → Polynomial K) (hp : ∀ i, (p i).natDegree = d),
        ∃ S : Finset (Pt K N), S.card ≤ B ∧
          ∀ P, P ∈ S ↔ MortOrbit.Preperiodic (splitMap p (by omega) hp) P := by
  obtain ⟨L, hL⟩ := Morton.morton_silverman d D hd hD
  obtain ⟨B, hB⟩ := diagonal_morton_silverman N d D hd hD
  refine ⟨B + L ^ N, ?_⟩
  intro K _ _ hK p hp
  have hd0 : d ≠ 0 := by omega
  obtain ⟨H, hH, hmem⟩ := hB K hK _ (splitCoeffs_ne_zero p hd0 hp)
  choose T hT hTmem using fun i => hL K hK (p i) 1 isCoprime_one_right
    (by rw [hp, Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)])
  apply MortOrbit.enumerate
  intro S hS
  let infPt (P : Pt K N) := chartRatio 0 0 P = none
  rw [← Finset.card_filter_add_card_filter_not infPt]
  apply Nat.add_le_add
  · refine le_trans (Finset.card_le_card ?_) hH
    intro P hP
    obtain ⟨hP', hI⟩ := Finset.mem_filter.mp hP
    obtain ⟨m, n, hmn, he⟩ := hS P hP'
    refine (hmem P).mpr ⟨m, n, hmn, ?_⟩
    exact (splitMap_iterate_infinity p hd0 hp P hI m).1.symm.trans
      (he.trans (splitMap_iterate_infinity p hd0 hp P hI n).1)
  · let code (P : Pt K N) (i : Fin N) := chartRatio i.succ 0 P
    have inj : Set.InjOn code ↑(S.filter fun P => ¬ infPt P) :=
      affineRatios_injOn.mono (fun _ h => (Finset.mem_filter.mp h).2)
    have hm : Set.MapsTo code ↑(S.filter fun P => ¬ infPt P) ↑(Fintype.piFinset T) := by
      intro P hP
      obtain ⟨m, n, hmn, he⟩ := hS P (Finset.mem_filter.mp hP).1
      apply Fintype.mem_piFinset.mpr
      intro i
      refine (hTmem i _).mpr ⟨m, n, hmn, ?_⟩
      have hc := splitMap_semiconj p hd0 hp i
      exact (hc.iterate_right m P).symm.trans
        ((congrArg (chartRatio i.succ 0) he).trans (hc.iterate_right n P))
    refine (Finset.card_le_card_of_injOn code hm inj).trans ?_
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : Fin N, L := Finset.prod_le_prod fun i _ => hT i
      _ = L ^ N := by simp

end
end MSPN

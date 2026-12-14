import MSPN.ProjectForms

/-!
# Finite reconstruction by coefficient projections

The union of basis supports of all coefficients is finite even when
the field extension is infinite. Reconstructing the polynomial itself
makes the same finite collection valid over every extension.
-/
namespace MSPN
open MvPolynomial

theorem projection_family_all {K σ : Type} [Field K] (E : Subfield K)
    (p : MvPolynomial σ K) :
    ∃ t : Finset (K →ₗ[E] E), ∀ (L : Type) [CommSemiring L] [Algebra K L] (x : σ → L),
      (∀ l ∈ t, aeval x (projForm l p) = 0) → aeval x p = 0 := by
  classical
  let b := Module.Free.chooseBasis E K
  let A := p.support.biUnion fun m => (b.repr (p.coeff m)).support
  have hp : (∑ i ∈ A, C (b i) * projForm (b.coord i) p) = p := by
    ext m
    simp only [coeff_sum, coeff_C_mul, coeff_projForm]
    have sub : (b.repr (p.coeff m)).support ⊆ A := by
      by_cases hm : m ∈ p.support
      · exact fun i hi => Finset.mem_biUnion.mpr ⟨m,hm,hi⟩
      · simp [notMem_support_iff.mp hm]
    have he := b.linearCombination_repr (p.coeff m)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
    rw [← Finset.sum_subset sub (f := fun i => b i * E.subtype (b.coord i (p.coeff m)))]
    · refine Eq.trans (Finset.sum_congr rfl ?_) he
      intro i _
      rw [Module.Basis.coord_apply, Algebra.smul_def, mul_comm]
      rfl
    · intro i _ hi
      rw [Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp hi, map_zero, mul_zero]
  refine ⟨A.image b.coord, ?_⟩
  intro L _ _ x hx
  rw [← hp, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_mul, hx (b.coord i) (Finset.mem_image_of_mem _ hi), mul_zero]

theorem projection_family {K σ : Type} [Field K] (E : Subfield K) (p : MvPolynomial σ K) :
    ∃ t : Finset (K →ₗ[E] E), ∀ x : σ → AlgebraicClosure K,
      (∀ l ∈ t, aeval x (projForm l p) = 0) → aeval x p = 0 := by
  obtain ⟨t,ht⟩ := projection_family_all E p
  exact ⟨t,ht (AlgebraicClosure K)⟩

end MSPN

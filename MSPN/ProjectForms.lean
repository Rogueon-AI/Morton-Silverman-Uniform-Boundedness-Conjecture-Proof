import MSPN.GeometricEquations
import MSPN.Polarization

namespace MSPN
open MvPolynomial
open scoped Classical
noncomputable section
variable {K σ : Type} [Field K] {E : Subfield K} {d : ℕ}

def projForm (l : K →ₗ[E] E) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  MvPolynomial.map E.subtype (projectCoefficients p l)

@[simp] theorem coeff_projForm (l : K →ₗ[E] E) (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (projForm l p).coeff m = E.subtype (l (p.coeff m)) := by
  classical
  rw [projForm,coeff_map]
  by_cases h : m ∈ p.support
  · simp [projectCoefficients, coeff_monomial, h]
  · simp [projectCoefficients, coeff_monomial, h,notMem_support_iff.mp h]

theorem projForm_homogeneous (l : K →ₗ[E] E) {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) :
    (projForm l p).IsHomogeneous d :=
  (homogeneous_projectCoefficients hp l).map E.subtype

theorem projForm_coeffs (l : K →ₗ[E] E) (p : MvPolynomial σ K) :
    ((projForm l p).coeffs : Set K) ⊆ E := by
  intro a ha
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp ha
  rw [coeff_projForm]
  exact Subtype.property _
end
end MSPN

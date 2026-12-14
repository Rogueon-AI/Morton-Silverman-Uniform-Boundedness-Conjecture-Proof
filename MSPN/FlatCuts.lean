import MSPN.AssociatedCuts
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Avoidance follows from a regular element at the stalk -/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry IsLocalRing OAI.NumberTheory.Transcendence
open Scheme.IdealSheafData
open scoped Classical
noncomputable section

section
variable {R S : Type} [CommRing R] [CommRing S]

theorem flat_prime_regular (f : R →+* S) (hf : f.Flat) (I : Ideal R)
    (hp : I.IsPrime) (a : R) (ha : a ∉ I) :
    LocalQuotient.RegularMod (I.map f) (f a) := by
  let _ := f.toAlgebra
  have : Module.Flat R S := hf
  have reg : IsSMulRegular (R ⧸ I) a := by
    have h := mt Ideal.Quotient.eq_zero_iff_mem.mp ha
    intro x y e
    exact mul_left_cancel₀ h e
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
  have hr : IsSMulRegular (S ⧸ I.map f) a :=
    (reg.lTensor S).of_injective (e.toLinearMap.restrictScalars R) e.injective
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hr
  change a • Ideal.Quotient.mk (I.map f) x = a • (0 : S ⧸ I.map f)
  rw [smul_zero]
  change Ideal.Quotient.mk (I.map f) (f a * x) = 0
  rw [mul_comm]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem assoc_colon [IsNoetherianRing R] {P I : Ideal R}
    (hp : P ∈ associatedPrimes R (R ⧸ I)) :
    ∃ a, P = I.quotBy (Ideal.span {a}) := by
  rw [AssociatedPrimes.mem_iff,isAssociatedPrime_iff] at hp
  obtain ⟨_,v,rfl⟩ := hp
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨a,?_⟩
  ext x
  rw [Submodule.mem_colon_singleton,Ideal.mem_quotBy_span_singleton]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem no_associated [IsNoetherianRing R] [IsLocalRing S] (f : R →+* S)
    (P I : Ideal R) (hp : P ∈ associatedPrimes R (R ⧸ I))
    [Algebra R S] [P.IsPrime] [IsLocalization P.primeCompl S]
    (he : algebraMap R S = f) (hm : P.map f = maximalIdeal S)
    (r : S) (hmr : r ∈ maximalIdeal S)
    (hr : LocalQuotient.RegularMod (I.map f) r) : False := by
  obtain ⟨a,ha⟩ := assoc_colon hp
  have h := IsLocalization.map_quotBy P.primeCompl S I (show (Ideal.span {a}).FG from IsNoetherian.noetherian _)
  rw [he,← ha,hm,Ideal.map_span,Set.image_singleton] at h
  have hx := Ideal.mem_quotBy_span_singleton.mp (h.le hmr)
  rw [mul_comm] at hx
  have hy := hr _ hx
  apply (maximalIdeal.isMaximal S).ne_top
  apply (Ideal.eq_top_iff_one _).mpr
  rw [h,Ideal.mem_quotBy_span_singleton,one_mul]
  exact hy
end

variable {X : Scheme.{0}} [IsLocallyNoetherian X]

theorem not_assocOn (I : X.IdealSheafData) (U : X.affineOpens)
    (x : X) (r : X.Os x) (hm : r ∈ maximalIdeal (X.Os x))
    (hr : LocalQuotient.RegularMod (I.stalk x) r) : x ∉ assocOn I U := by
  rintro ⟨hx,hp⟩
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian U
  let f := X.germOs U x hx
  let P := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  let _ := f.toAlgebra
  have : IsLocalization P.primeCompl (X.Os x) := U.2.isLocalization_stalk ⟨x,hx⟩
  have hc : (maximalIdeal (X.Os x)).comap f = P := by
    unfold P
    rw [U.2.primeIdealOf_eq_map_closedPoint]
    rfl
  have he : P.map f = maximalIdeal (X.Os x) := by
    have h := IsLocalization.map_under P.primeCompl (X.Os x) (maximalIdeal (X.Os x))
    change ((maximalIdeal (X.Os x)).comap f).map f = _ at h
    rwa [hc] at h
  rw [← I.map_germOs_ideal U x hx] at hr
  exact no_associated f P (I.ideal U) hp rfl he _ hm hr

end
end MSPN.SheafCuts

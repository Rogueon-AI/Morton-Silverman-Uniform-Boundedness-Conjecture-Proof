import MSPN.SectionIntersection
import OAI.NumberTheory.Transcendence.Geo.Ideal.Colon
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Finite avoidance controls regularity on the whole intersection

Use associated primes of the actual quotient, including any embedded
primes, on a finite affine cover. A section nonvanishing at those points
acts injectively modulo the current ideal on every stalk.
-/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Scheme.IdealSheafData
open scoped Classical
noncomputable section

theorem colon_of_avoidance {R : Type} [CommRing R] [IsNoetherianRing R] (I J : Ideal R)
    (h : ∀ P ∈ associatedPrimes R (R ⧸ I), ¬ J ≤ P) : I.quotBy J = I := by
  have ex : ∃ s ∈ J, IsSMulRegular (R ⧸ I) s := by
    by_contra! hn
    have sub : (J : Set R) ⊆ ⋃ P ∈ associatedPrimes R (R ⧸ I), (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]
      exact fun s hs => hn s hs
    obtain ⟨P,hP,hJ⟩ := (J.subset_union_prime_finite
      (associatedPrimes.finite ..) (f := id) 0 0 fun _ hp _ _ => hp.1).mp sub
    exact h P hP hJ
  obtain ⟨s,hs,hr⟩ := ex
  refine le_antisymm ?_ Ideal.le_quotBy
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hr
  change s • (Ideal.Quotient.mk I a) = s • (0 : R ⧸ I)
  rw [smul_zero]
  change Ideal.Quotient.mk I (s * a) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [mul_comm]
    exact Ideal.mem_quotBy.mp ha s hs)

variable {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens)

def assocOn : Set X :=
  {x | ∃ h : x ∈ U.1,
    (U.2.primeIdealOf ⟨x,h⟩).asIdeal ∈ associatedPrimes Γ(X,U) (Γ(X,U) ⧸ I.ideal U)}

theorem finite_assocOn [IsLocallyNoetherian X] : (assocOn I U).Finite := by
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian U
  let P := associatedPrimes Γ(X,U) (Γ(X,U) ⧸ I.ideal U)
  have h : P.Finite := associatedPrimes.finite _ _
  have : Finite P := h.to_subtype
  let t : P → X := fun a => U.2.fromSpec ⟨a.val,a.property.1⟩
  apply (Set.finite_range t).subset
  rintro x ⟨hx,ha⟩
  exact ⟨⟨_,ha⟩,U.2.fromSpec_primeIdealOf ⟨x,hx⟩⟩

theorem regular_affine [IsLocallyNoetherian X] {A : X.Line} {s : X.Raw} (hs : A.Reg s)
    (hu : ∀ x ∈ assocOn I U, IsUnit (s x)) :
    ∀ x ∈ U.1, LocalQuotient.RegularMod (I.stalk x) (s x) := by
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨J,hJ⟩ := exists_ideal_line hs
  have fg := fg_line hs hJ
  have h : (I.quotBy J).ideal U = I.ideal U := by
    rw [ideal_quotBy I fg]
    apply colon_of_avoidance
    intro P hp hle
    let z : PrimeSpectrum Γ(X,U) := ⟨P,hp.1⟩
    let y : U.1 := U.2.isoSpec.inv z
    have eq : U.2.primeIdealOf y = z := by
      change U.2.isoSpec.hom (U.2.isoSpec.inv z) = z
      exact congrArg (fun f : Spec Γ(X,U) ⟶ Spec Γ(X,U) => f z)
        U.2.isoSpec.inv_hom_id
    have hy : y.val ∈ assocOn I U := ⟨y.property, by
      change (U.2.primeIdealOf y).asIdeal ∈ _
      rw [eq]; exact hp⟩
    have hk : J.stalk y ≤ IsLocalRing.maximalIdeal _ := by
      rw [← J.map_germOs_ideal U _ y.property,Ideal.map_le_iff_le_comap]
      have e : J.ideal U ≤ (U.2.primeIdealOf y).asIdeal := by rw [eq]; exact hle
      rw [U.2.primeIdealOf_eq_map_closedPoint] at e
      exact e
    rw [hJ,Ideal.span_singleton_eq_top.mpr (hu _ hy)] at hk
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique hk)
  intro x hx r hr
  have e := (ideal_eq_iff _ _).mp h x hx
  rw [stalk_quotBy I fg,hJ] at e
  exact e.le (Ideal.mem_quotBy_span_singleton.mpr hr)

/-- Every associated point of the current intersection must miss
the distinguished fiber. This condition keeps track of embedded primes. -/
def Away {B : Scheme.{0}} (p : X ⟶ B) (y : B) : Prop :=
  ∀ (V : X.affineOpens) x, x ∈ assocOn I V → p x ≠ y

theorem finite_test [AlgebraicGeometry.IsNoetherian X] {B : Scheme.{0}} (p : X ⟶ B)
    (y : B) (away : Away I p y) :
    ∃ T : Set X, T.Finite ∧ (∀ x ∈ T, p x ≠ y) ∧
      ∀ (A : X.Line) (s : X.Raw), A.Reg s → (∀ x ∈ T, IsUnit (s x)) →
        ∀ x, LocalQuotient.RegularMod (I.stalk x) (s x) := by
  choose V hV using fun x : X => exists_mem_affine x
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ((V x).1 : Set X))
    (fun x => (V x).1.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hV x⟩)
  refine ⟨⋃ x ∈ t, assocOn I (V x), t.finite_toSet.biUnion (fun x _ => finite_assocOn I _),?_,?_⟩
  · intro x hx
    obtain ⟨z,_,hz⟩ := Set.mem_iUnion₂.mp hx
    exact away (V z) x hz
  · intro A s hs hu x
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact regular_affine I (V z) hs
      (fun w hw => hu w (Set.mem_iUnion₂.mpr ⟨z,hz,hw⟩)) x hx

end
end MSPN.SheafCuts

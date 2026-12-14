import MortonSilverman
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The diagonal family in every projective dimension

Use the projective-line theorem for the maps z ↦ (aᵢ / aⱼ) zᵈ. The ratios
on all charts distinguish projective points, including points on coordinate
hyperplanes. The proof counts points whose orbits have a repeated iterate.
-/

namespace MSPN

noncomputable section

open Function Polynomial
open scoped Classical

variable {I K : Type} [Field K]

theorem diagonal_nonzero (d : ℕ) (a : I → K) (ha : ∀ i, a i ≠ 0)
    (x : I → K) (hx : x ≠ 0) : (fun i => a i * x i ^ d) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨i, mul_ne_zero (ha i) (pow_ne_zero _ hi)⟩

/-- The projective self-map with homogeneous coordinates aᵢ xᵢᵈ. -/
def diagonalMap (d : ℕ) (a : I → K) (ha : ∀ i, a i ≠ 0) :
    Projectivization K (I → K) → Projectivization K (I → K) :=
  Projectivization.lift
    (fun x => Projectivization.mk K _ (diagonal_nonzero d a ha x.val x.property))
    (by
      intro x y t h
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨t ^ d, ?_⟩
      funext i
      change t ^ d * (a i * y.val i ^ d) = a i * x.val i ^ d
      rw [h, Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm])

theorem diagonalMap_mk (d : ℕ) (a : I → K) (ha : ∀ i, a i ≠ 0)
    (x : I → K) (hx : x ≠ 0) :
    diagonalMap d a ha (Projectivization.mk K x hx) =
      Projectivization.mk K _ (diagonal_nonzero d a ha x hx) := rfl

/-- A value outside chart j is encoded as infinity, even when both
coordinates vanish. This is a set map defined on all projective points. -/
def chartRatio (i j : I) : Projectivization K (I → K) → Option K :=
  Projectivization.lift
    (fun x => if x.val j = 0 then none else some (x.val i / x.val j))
    (by
      intro x y t h
      have ht : t ≠ 0 := by
        intro ht
        exact x.property (by rw [h, ht, zero_smul])
      simp only [h, Pi.smul_apply, smul_eq_mul, mul_eq_zero, ht, false_or,
        mul_div_mul_left _ _ ht])

theorem chartRatio_mk (i j : I) (x : I → K) (hx : x ≠ 0) :
    chartRatio i j (Projectivization.mk K x hx) =
      if x j = 0 then none else some (x i / x j) := rfl

theorem chartRatios_injective :
    Injective (fun (P : Projectivization K (I → K)) (p : I × I) => chartRatio p.1 p.2 P) := by
  intro P Q h
  induction P using Projectivization.ind with | h x hx =>
  induction Q using Projectivization.ind with | h y hy =>
  have hp (i j : I) : (if x j = 0 then none else some (x i / x j)) =
      (if y j = 0 then none else some (y i / y j)) := congrFun h (i, j)
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hyj : y j ≠ 0 := by
    intro he
    have hbad := hp j j
    simp [hj, he] at hbad
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨x j / y j, ?_⟩
  funext i
  have hh := hp i j
  simp only [ite_eq_right hj, ite_eq_right hyj, Option.some.injEq] at hh
  change x j / y j * y i = x i
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div, ← hh, div_mul_cancel₀ _ hj]

/-- Each ratio follows the corresponding one-variable polynomial map,
including the invariant complement of the chart. -/
theorem chartRatio_semiconj {d : ℕ} (hd : d ≠ 0) (a : I → K) (ha : ∀ i, a i ≠ 0)
    (i j : I) :
    Semiconj (chartRatio i j) (diagonalMap d a ha)
      (Morton.rationalMap d (C (a i / a j) * X ^ d) 1) := by
  intro P
  induction P using Projectivization.ind with | h x hx =>
  rw [diagonalMap_mk, chartRatio_mk, chartRatio_mk]
  by_cases hj : x j = 0
  · simp [hj, zero_pow hd, Morton.rationalMap, coeff_one, hd]
  · simp [hj, pow_ne_zero d hj, ha j, Morton.rationalMap, mul_div_mul_comm, div_pow]

/-- A uniform bound on the entire set of preperiodic points for every
diagonal map in dimension N, over all number fields of degree at most D.
If L is the bound in dimension one, the proof gives L ^ ((N+1) * (N+1)). -/
theorem diagonal_morton_silverman (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ (a : Fin (N + 1) → K) (ha : ∀ i, a i ≠ 0),
        ∃ S : Finset (Projectivization K (Fin (N + 1) → K)), S.card ≤ B ∧
          ∀ P, P ∈ S ↔ ∃ m n : ℕ, m < n ∧
            (diagonalMap d a ha)^[m] P = (diagonalMap d a ha)^[n] P := by
  obtain ⟨L, hL⟩ := Morton.morton_silverman d D hd hD
  refine ⟨L ^ ((N + 1) * (N + 1)), ?_⟩
  intro K _ _ hK a ha
  let J := Fin (N + 1)
  let p (ij : J × J) := C (a ij.1 / a ij.2) * X ^ d
  have hdeg (ij : J × J) : max (p ij).natDegree (1 : K[X]).natDegree = d := by
    unfold p
    rw [natDegree_C_mul_X_pow _ _ (div_ne_zero (ha _) (ha _)),
      natDegree_one, max_eq_left (Nat.zero_le _)]
  choose T hT hmem using fun ij => hL K hK (p ij) 1 isCoprime_one_right (hdeg ij)
  let code (P : Projectivization K (J → K)) (ij : J × J) := chartRatio ij.1 ij.2 P
  let A := {P | ∃ m n : ℕ, m < n ∧ (diagonalMap d a ha)^[m] P = (diagonalMap d a ha)^[n] P}
  have hm : Set.MapsTo code A (Fintype.piFinset T) := by
    rintro P ⟨m, n, hmn, he⟩
    apply Fintype.mem_piFinset.mpr
    intro ij
    refine (hmem ij _).mpr ⟨m, n, hmn, ?_⟩
    have h := chartRatio_semiconj (show d ≠ 0 by omega) a ha ij.1 ij.2
    exact (h.iterate_right m P).symm.trans
      ((congrArg (chartRatio ij.1 ij.2) he).trans (h.iterate_right n P))
  have hinj : Injective code := chartRatios_injective
  have hf := Set.Finite.of_injOn hm hinj.injOn (Fintype.piFinset T).finite_toSet
  refine ⟨hf.toFinset, ?_, fun P => hf.mem_toFinset⟩
  calc
    hf.toFinset.card ≤ (Fintype.piFinset T).card :=
      Finset.card_le_card_of_injOn code (by simpa only [Set.Finite.coe_toFinset] using hm)
        hinj.injOn
    _ = ∏ ij, (T ij).card := Fintype.card_piFinset T
    _ ≤ ∏ _ij : J × J, L := Finset.prod_le_prod fun ij _ => hT ij
    _ = L ^ ((N + 1) * (N + 1)) := by simp [J]

/-- The finite-orbit formulation for every finite set of marked points.
The same bound applies after an injective change of coordinates intertwining
the given dynamics with the diagonal map, in particular to every conjugate.
For the diagonal map itself take the identity as the embedding. -/
theorem diagonal_finite_orbit_bound (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ (a : Fin (N + 1) → K) (ha : ∀ i, a i ≠ 0) (A : Type) (f : A → A)
        (c : A ↪ Projectivization K (Fin (N + 1) → K)),
        Semiconj c f (diagonalMap d a ha) →
        ∀ S : Finset A, (∀ P ∈ S, (Set.range fun n : ℕ => f^[n] P).Finite) → S.card ≤ B := by
  obtain ⟨B, hB⟩ := diagonal_morton_silverman N d D hd hD
  refine ⟨B, ?_⟩
  intro K _ _ hK a ha A f c hc S hS
  obtain ⟨T, hT, hmem⟩ := hB K hK a ha
  refine (Finset.card_le_card_of_injOn c ?_ c.injective.injOn).trans hT
  intro P hP
  let O := Set.range fun n : ℕ => f^[n] P
  have : Finite O := hS P hP
  let u : ℕ → O := fun n => ⟨f^[n] P, n, rfl⟩
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite u
  have heq : (diagonalMap d a ha)^[m] (c P) = (diagonalMap d a ha)^[n] (c P) := by
    rw [← hc.iterate_right m P, ← hc.iterate_right n P]
    exact congrArg c (congrArg Subtype.val he)
  apply (hmem (c P)).mpr
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨m, n, h, heq⟩
  · exact ⟨n, m, h, heq.symm⟩

end

end MSPN

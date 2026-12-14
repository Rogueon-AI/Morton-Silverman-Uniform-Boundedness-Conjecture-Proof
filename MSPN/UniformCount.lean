import MS.Northcott
import MSPN.Orbit
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform Northcott for projective points of bounded field degree

Mathlib's number-field height is divided by the field degree. For any list
of points, collect the coordinates of their normalized representatives in one
finite set in the same field. Morton's scalar estimate bounds the size of this
set uniformly, and the number of possible tuples bounds the list length.
-/

namespace MSPN

open Function

variable {K : Type} [Field K] [NumberField K] {J : Type*} [Finite J]

/-- Absolute logarithmic height of a projective point over a number field. -/
noncomputable def normalizedProjectiveHeight (x : Projectivization K (J → K)) : ℝ :=
  x.logHeight / Module.finrank ℚ K

/-- Normalize by one nonzero coordinate per point. The choice of coordinate
may vary with the point. Every scalar height is at most the point height. -/
theorem exists_normalized_coordinates (K : Type) [Field K] [NumberField K]
    (J : Type*) [Finite J] :
    ∃ c : Projectivization K (J → K) ↪ (J → K),
      ∀ x j, Morton.ordinary (some (c x j)) ≤ normalizedProjectiveHeight x := by
  have aux (x : Projectivization K (J → K)) :
      ∃ v : J → K, ∃ hv : v ≠ 0, Projectivization.mk K v hv = x ∧
        ∀ j, Morton.ordinary (some (v j)) ≤ normalizedProjectiveHeight x := by
    induction x using Projectivization.ind with
    | h w hw =>
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hw
      change w a ≠ 0 at ha
      refine ⟨(w a)⁻¹ • w, smul_ne_zero (inv_ne_zero ha) hw, ?_, ?_⟩
      · exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨(w a)⁻¹, rfl⟩
      intro j
      rw [Morton.ordinary, normalizedProjectiveHeight, Projectivization.logHeight_mk]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
        Height.logHeight₁_div_eq_logHeight]
      have hp : w ∘ ![j, a] = ![w j, w a] := by
        funext k
        fin_cases k <;> rfl
      rw [← hp]
      exact Height.logHeight_comp_le _ _
  choose c hc hmk hbound using aux
  have hinj : Injective c := by
    intro x y hxy
    rw [← hmk x, ← hmk y, Projectivization.mk_eq_mk_iff']
    exact ⟨1, (one_smul K _).trans hxy.symm⟩
  exact ⟨⟨c, hinj⟩, hbound⟩

/-- A bound N for finite sets of scalars gives a bound N to the power of the
number of homogeneous coordinates for distinct projective points. -/
theorem projective_count_of_scalar_count {I : Type*} [Fintype I]
    {N m : ℕ} {B : ℝ}
    (scalar : ∀ S : Finset (Option K), (∀ p ∈ S, Morton.ordinary p ≤ B) → S.card ≤ N)
    (u : Fin m → Projectivization K (I → K)) (hu : Injective u)
    (hb : ∀ j, normalizedProjectiveHeight (u j) ≤ B) :
    m ≤ N ^ Fintype.card I := by
  classical
  obtain ⟨c, hc⟩ := exists_normalized_coordinates K I
  let entry (p : Fin m × I) := some (c (u p.1) p.2)
  let S := Finset.univ.image entry
  have hcard : S.card ≤ N := by
    apply scalar S
    intro p hp
    obtain ⟨⟨j, k⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hc (u j) k).trans (hb j)
  let w : Fin m → I → ↥S := fun j k =>
    ⟨entry (j, k), Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩⟩
  have hw : Injective w := by
    intro a b heq
    apply hu
    apply c.injective
    funext k
    exact Option.some.inj (congrArg Subtype.val (congrFun heq k))
  calc
    m ≤ S.card ^ Fintype.card I := by
      simpa only [Fintype.card_fin, Fintype.card_fun, Fintype.card_coe] using
        Fintype.card_le_of_injective w hw
    _ ≤ N ^ Fintype.card I := Nat.pow_le_pow_left hcard _

/-- Section 6's uniform count, with arbitrary varying number fields of
degree at most D and a fixed finite set of homogeneous coordinates. -/
theorem uniformNorthcott_projective {ι : Type*} (J : Type*) [Finite J]
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {D : ℕ} (hD : ∀ i, Module.finrank ℚ (F i) ≤ D) :
    UniformNorthcott (A := fun i => Projectivization (F i) (J → F i))
      (fun _ x => normalizedProjectiveHeight x) := by
  let _ := Fintype.ofFinite J
  intro B
  obtain ⟨N, hN⟩ := Morton.uniform_northcott D B
  exact ⟨N ^ Fintype.card J, fun i _ u hu hb =>
    projective_count_of_scalar_count (hN (F i) (hD i)) u hu hb⟩

end MSPN

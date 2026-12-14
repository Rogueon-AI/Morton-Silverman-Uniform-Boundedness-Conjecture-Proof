import MSPN.ValPrice
import MSPN.CoordinatePool

/-! # A function-field criterion for tensor-height bounds -/
namespace MSPN.Valuative
open Filter Module OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D k n Q r : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {X : Type} [TopologicalSpace X]

def Tested (L : Normalized C c) (S : LinearSystem X (LimitField s)) (n Q r : ℕ) : Prop :=
  ∃ B : Matrix (S.Axis n) (S.Axis n) (LimitField s), B.det ≠ 0 ∧
    ∀ l : Ultrafilter (Fin n → X),
      (∀ O : Set (Fin n → X), @IsOpen _ (slices (Fin n) X) O → O.Nonempty → O ∈ l) →
      Certificate (L.pool l) (fun j =>
        Ultrafield.mk (u := along l limitFilter) (F := fun t : (Fin n → X) × ℕ => (s t.2).K)
          (fun t => Ultrafield.rep (S.tensor B t.1 j) t.2)) Q r

def charge (D r Q : ℕ) (R : ℝ) := ((r:ℝ)/Q + 10 * (D:ℝ)^5 + 1) * R + 1

set_option maxHeartbeats 350000 in
theorem Tested.bound [IrreducibleSpace X] {L : Normalized C c} {S : LinearSystem X (LimitField s)}
    (h : Tested L S n Q r) (hQ : 0 < Q)
    (hH : Tendsto (scaleOf c) limitFilter atTop)
    {R : ℝ} (hR : 1 ≤ R) (hb : L.Bounded R) :
    ∃ B : Matrix (S.Axis n) (S.Axis n) (LimitField s), B.det ≠ 0 ∧
      @Generically _ (slices (Fin n) X) (Copies n Set.univ) (fun z =>
        ∀ᶠ i in limitFilter, ht (fun j => Ultrafield.rep (S.tensor B z j) i)
          ≤ charge D r Q R * scaleOf c i) := by
  obtain ⟨B,hd,hb'⟩ := h
  refine ⟨B,hd,?_⟩
  let _ := slices (Fin n) X
  have : IrreducibleSpace (Fin n → X) := slice_irreducible
  have hz : Copies n (Set.univ : Set X) = Set.univ := Set.eq_univ_of_forall fun _ _ => trivial
  rw [hz]
  let g := fun z i => ht (fun j => Ultrafield.rep (S.tensor B z j) i)
  unfold charge
  refine generic_price limitFilter g (scaleOf c) hH (((r:ℝ)/Q + 10 * (D:ℝ)^5 + 1) * R) ?_ 1 one_pos
  intro l hl
  let Z := Fin n → X
  have ht : Tendsto (fun t : Z × ℕ => R * scaleOf c t.2) (along l limitFilter) atTop := by
    apply tendsto_atTop_mono (f := fun t : Z × ℕ => scaleOf c t.2)
    · exact fun t => le_mul_of_one_le_left (zero_le_one.trans (scaleOf_ge c _)) hR
    · exact hH.comp (show Tendsto (@Prod.snd Z ℕ) (along l limitFilter)
        (limitFilter : Filter ℕ) from fun _ h => along_iff.mpr (Eventually.of_forall fun _ => h))
  obtain ⟨E,hE⟩ := Certificate.price (u := along l limitFilter) (pool := L.pool l)
    (F := fun t : Z × ℕ => (s t.2).K) (W := S.Axis n) (Q := Q) (r := r) (D := D)
    (X := fun t : Z × ℕ => R * scaleOf c t.2)
    (fun t j => Ultrafield.rep (S.tensor B t.1 j) t.2) (hb' l hl) hQ (fun t => (s t.2).degree)
    ht (L.pool_bound l hR hb)
  refine ⟨E,?_⟩
  filter_upwards [hE] with i hi
  rw [mul_assoc]
  exact hi

end
end MSPN.Valuative

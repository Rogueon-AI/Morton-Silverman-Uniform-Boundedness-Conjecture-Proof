import MSPN.Polarization
import MSPN.UltraControl
import MSPN.LiftMarks

/-!
# Specialization of a generic finite polarized lift
The geometric input is entirely over one field. Specializations, height
inequalities and fiber finiteness over the varying fields are derived here.
-/
namespace MSPN
open Filter Function OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D k : ℕ} {s : ∀ i, Large N d D i}

def codeAt (c : Fin k → LimitField s) (i : ℕ) : Fin k → (s i).K :=
  fun j => Ultrafield.rep (c j) i

def scaleOf (c : Fin k → LimitField s) (i : ℕ) := 1 + ht (codeAt c i)

theorem scaleOf_ge (c : Fin k → LimitField s) (i : ℕ) : 1 ≤ scaleOf c i :=
  le_add_of_nonneg_right (ht_nonneg _)

/-- The presentation descends to the field of ratios of c. The map to
the old component can still use the full ambient field. -/
structure Normalized (C : Core s) (c : Fin k → LimitField s) where
  q : ℕ
  X : Set (Pt (LimitField s) q)
  g : Pt (LimitField s) q → Pt (LimitField s) q
  ν : Pt (LimitField s) q → Pt (LimitField s) N
  closed : @IsClosed _ (projectiveZariski (LimitField s) q) X
  irreducible : @IsIrreducible _ (projectiveZariski (LimitField s) q) X
  lift : ProjectiveOpenLift X C.W ν
  graph : SegreGraph X ν
  finite : ∀ y, {x ∈ X | ν x = y}.Finite
  comm : ∀ x ∈ X, ν (g x) = C.g^[C.period] (ν x)
  presentation : Polarization X g (codeRatios limitFilter (codeAt c)) (d^C.period)

namespace Normalized
variable {C : Core s} {c : Fin k → LimitField s} (L : Normalized C c)

def T := L.X ∩ L.ν ⁻¹' marksOf s

theorem marks : @closure _ (projectiveZariski (LimitField s) L.q) L.T = L.X ∧
    L.T.Infinite ∧ Set.MapsTo L.g L.T L.T :=
  C.lift_marks L.lift L.presentation.stable L.comm

def Bounded (R : ℝ) : Prop :=
  ∀ a : ∀ i, Pt (s i).K L.q, upoint limitFilter a ∈ L.T →
    ∀ᶠ i in limitFilter, normalizedProjectiveHeight (a i) ≤ R * scaleOf c i

theorem specialize (hd : 2 ≤ d) :
    Tendsto (scaleOf c) limitFilter atTop ∧ ∃ R : ℝ, 1 ≤ R ∧ L.Bounded R := by
  let U := limitFilter
  have hH : ∀ᶠ i in U, 1 ≤ scaleOf c i := .of_forall (scaleOf_ge c)
  have hs : ∀ z ∈ codeRatios U (codeAt c), UltraHeight (scaleOf c) z :=
    codeRatio_height _ (.of_forall fun _ => le_add_of_nonneg_left zero_le_one)
  obtain ⟨Y,hY⟩ := exists_set_specialization L.closed
  obtain ⟨v,hv⟩ := L.graph.specialize
  obtain ⟨B,g,hm,hg,hcert⟩ := L.presentation.specialize hY hH hs
  let f := fun i => (s i).f
  let g' := fun i => Set.MapsTo.restrict _ _ _ (hm i)
  let π := fun i (y : Y i) => v i y.val
  have hfin : ∀ᶠ i in U, ∀ y, (π i ⁻¹' {y}).Finite := by
    filter_upwards [transfer_finiteness hY hv L.finite] with i hi
    intro y
    have hsub : π i ⁻¹' {y} ⊆ Subtype.val ⁻¹' {x ∈ Y i | v i x = y} :=
      fun z hz => ⟨z.property,hz⟩
    exact ((hi y).preimage Subtype.val_injective.injOn).subset hsub
  let _ : ∀ i, Nonempty (Pt (s i).K L.q) := fun i =>
    ⟨Projectivization.mk _ (fun _ : Fin (L.q+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)⟩
  have hcomm : ∀ᶠ i in U, Semiconj (π i) (g' i) (f i)^[C.period] := by
    have h : ∀ᶠ i in U, ∀ x ∈ Y i, v i (g i x) = (f i)^[C.period] (v i x) := by
      apply eventually_forall_family
      intro a
      apply ultra_imp
      intro ha
      have hax := (hY a).mpr ha
      have hgz := L.presentation.stable hax
      rw [hg a hax] at hgz
      apply (upoint_eq U _ _).mp
      rw [← hv _ hgz, ← hg a hax, L.comm _ hax, hv _ hax, C.iterate]
    filter_upwards [h] with i hi
    exact fun x => hi x x.property
  have hrep (t : L.T) : ∃ a : ∀ i, Pt (s i).K L.q, upoint U a = t.val :=
    upoint_surjective _ _
  choose a ha using hrep
  let rep := fun i t => a t i
  have hmark : ∀ t, ∀ᶠ i in U, ∃ y : Y i, y.val = rep i t ∧ MortOrbit.Preperiodic (f i) (π i y) := by
    intro t
    have hx : upoint U (a t) ∈ L.X := by rw [ha]; exact t.property.1
    have hpre : upoint U (fun i => v i (a t i)) ∈ marksOf s := by
      rw [← hv _ hx, ha]
      exact t.property.2
    filter_upwards [(hY _).mp hx, (marksOf_iff s _).mp hpre] with i hy hp
    exact ⟨⟨_,hy⟩,rfl,hp⟩
  have hsep : ∀ x y, x ≠ y → ∀ᶠ i in U, rep i x ≠ rep i y := by
    intro x y hne
    by_contra hb
    rw [not_eventually,Ultrafilter.frequently_iff_eventually] at hb
    simp only [not_not] at hb
    exact hne (Subtype.ext ((ha x).symm.trans (((upoint_eq U _ _).mpr hb).trans (ha y))))
  let _ : Infinite L.T := L.marks.2.1.to_subtype
  have he : 1 < d^C.period := one_lt_pow₀ (show 1 < d by omega) C.positive.ne'
  obtain ⟨big,hb⟩ := ultra_control Y g' π f rep he (fun i => (s i).degree) hH hcomm
    hfin hcert hmark hsep
  refine ⟨big,_,le_max_left 1 (B / ((d^C.period : ℕ) - (1:ℝ))),?_⟩
  intro z hz
  let t : L.T := ⟨upoint U z,hz⟩
  have heq := (upoint_eq U (a t) z).mp (ha t)
  filter_upwards [hb t,heq] with i hi hie
  obtain ⟨y,hy,hy'⟩ := hi
  have e : y.val = z i := hy.trans hie
  rw [← e]
  exact hy' 0

end Normalized
end
end MSPN

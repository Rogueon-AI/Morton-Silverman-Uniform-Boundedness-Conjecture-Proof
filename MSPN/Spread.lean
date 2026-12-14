import MSPN.RestrictionData
import MSPN.RatioChart
import MSPN.IncidentFamily

/-!
# From a flag on the generic fiber and line-bundle identities to the product estimate

This interface has no input height inequalities. The list of rational
sections is indexed before selecting any square matrix. The same
incidences are used for all specializations and every exceptional set.
-/
namespace MSPN
open Set CategoryTheory OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section
variable {N d D k n m b Q j : ℕ} {s : ∀ i, Large N d D i}
  {C : Core s} {c : Fin k → LimitField s} {L : Normalized C c} {a : Costs}
  {X α : Type} [TopologicalSpace X] {M : Set X}
  {S : LinearSystem X (LimitField s)} {Y : TotalSpace}

def Incidence (L : Normalized C c) (m : ℕ) (e : Fin (b+1) ≃ Fin k) (hc : c ∘ e ≠ 0)
    (B : SectionHeight.Decomposition Y n b L.q Q j α)
    (y : Y.X) (w : α → LimitField s) : Prop :=
  ∃ (z : Fin n → L.T) (H : AffineModel limitFilter (fun i => (s i).K) y),
    PointField.Birational (joined (Projectivization.mk _ (c ∘ e) hc)
      (fun i => (z i).val)) (fun j => H.r (H.a j)) ∧
    B.Realizes (spMap H.r.toRingHom ≫ H.j) (Projectivization.mk _ _ hc)
      (fun i => (z i).val) (fun i => L.g^[m] (z i).val) w

structure Spread (L : Normalized C c) (a : Costs) (n m : ℕ) (M : Set X)
    (S : LinearSystem X (LimitField s)) where
  Y : TotalSpace
  b : ℕ
  e : Fin (b+1) ≃ Fin k
  hc : c ∘ e ≠ 0
  α : Type
  r : α → S.Axis n → LimitField s
  restrict : RestrictionData r
  j : ℕ
  B : SectionHeight.Decomposition Y n b L.q ((d^C.period)^m) j α
  rA : (B.rA : ℝ) ≤ a.base
  rK : (B.rK : ℝ) ≤ (↑((d^C.period)^m : ℕ) : ℝ) * a.base
  adj : (j : ℝ) ≤ a.adj
  O : Set (Fin n → X)
  good : @IsOpen _ (slices (Fin n) X) O
  φ : (Fin n → X) → Y.X
  continuous : @ContinuousOn _ _ (slices (Fin n) X) _ φ O
  dominant : Dense (φ '' O)
  values : ∀ z ∈ Copies n M, z ∈ O → Incidence L m e hc B (φ z) (S.expanded r z)

namespace Spread
variable (P : Spread L a n m M S)

theorem onFamily (hd : 2 ≤ d) (f : S.Axis n → P.α)
    (hdet : (Matrix.of (fun i => P.r (f i))).det ≠ 0)
    {z : Fin n → X} (hz : z ∈ Copies n M) (ho : z ∈ P.O) :
    OnFamily L a n m P.Y (P.φ z)
      (S.tensor (Matrix.of fun i => P.r (f i)) z) := by
  obtain ⟨v,H,hbir,hr⟩ := P.values z hz ho
  choose orig horig using fun i => upoint_surjective limitFilter (v i).val
  choose img himg using fun i => upoint_surjective limitFilter (L.g^[m] (v i).val)
  let t : MarkedTuple L n m := ⟨orig,img,fun i => by rw [horig]; exact (v i).property,
    fun i => by rw [horig,himg]⟩
  have he : (fun i => upoint limitFilter (t.original i)) = fun i => (v i).val := funext horig
  have hg : (fun i => upoint limitFilter (t.image i)) = fun i => L.g^[m] (v i).val := funext himg
  apply IncidentFamily.onFamily
  refine ⟨t,P.b,P.e,P.hc,H,?_,(d^C.period)^m,P.j,P.B.select f,?_,?_,P.rA,P.rK,P.adj,?_⟩
  · rw [he]
    exact hbir
  · rw [Nat.cast_pow]
  · exact pow_pos (pow_pos (show 0 < d by omega) _) _
  · rw [he,hg]
    exact P.B.select_realizes f hr (S.select_ne_zero f hdet hr.nonzero)

set_option maxHeartbeats 400000 in
include P in
theorem tensor (hd : 2 ≤ d) : Nonempty (TensorEvaluation L a n m M S) := by
  obtain ⟨f,hf⟩ := P.restrict.select
  rw [Subsingleton.elim (fun i j : S.Axis n => Classical.propDecidable (i = j))
    (inferInstance : DecidableEq (S.Axis n))] at hf
  refine ⟨⟨P.Y,Matrix.of (fun i => P.r (f i)),hf,?_⟩⟩
  intro Z hz hproper
  let _ := slices (Fin n) X
  obtain ⟨y,⟨z,hzo,rfl⟩,hy⟩ := P.dominant.exists_mem_open hz.isOpen_compl
    (nonempty_compl.mpr hproper)
  refine ⟨P.O ∩ P.φ ⁻¹' Zᶜ,P.continuous.isOpen_inter_preimage P.good hz.isOpen_compl,
    ⟨z,hzo,hy⟩,?_⟩
  intro t ht ho
  exact ⟨P.φ t,ho.2,P.onFamily hd f hf ht ho.1⟩

end Spread
end
end MSPN

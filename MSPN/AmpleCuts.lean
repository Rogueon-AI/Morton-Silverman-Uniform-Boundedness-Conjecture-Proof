import MSPN.PointSeries
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# Obtaining cuts from an ample bundle

A local germ in the maximal ideal extends up to a unit in every
sufficiently large degree. Finite generation gives a common degree
for all tangent directions. Compactness of the punctured scheme gives
one bound for separation from all other points.
-/
namespace MSPN.SheafCuts
open AlgebraicGeometry CategoryTheory IsLocalRing Module Filter
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence
open scoped Classical Topology
noncomputable section

variable {B X : Scheme.{0}} {L : B.Line} (y : B)

theorem eventually_separates [AlgebraicGeometry.IsNoetherian B]
    (hL : L.IsAmple) (hc : IsClosed ({y} : Set B)) :
    ∀ᶠ n : ℕ in atTop, Separates (L ^ n) y := by
  let U : B.Opens := ⟨{y}ᶜ,hc.isOpen_compl⟩
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ z : U, ∃ s : B.Raw, (L^n).Reg s ∧
      s y ∈ maximalIdeal (B.Os y) ∧ IsUnit (s z.val) from
    h.mono fun _ hn z hz => hn ⟨z,hz⟩
  have _ : CompactSpace ↥U := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set B))
  apply LineBundle.compact_eventually
  intro z
  obtain ⟨V,hz,_,hle,h⟩ := hL.exists_eventually_unitOpen 1 z.property
  refine ⟨Subtype.val ⁻¹' (V : Set B), (V.isOpen.preimage continuous_subtype_val).mem_nhds hz, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨s,hs,he⟩ := hn
  rw [mul_one] at hs
  intro w hw
  have e (t : B) : t ∈ V ↔ IsUnit (s t) := he ▸ hs.mem_unitOpen
  exact ⟨s,hs,fun hu => (show y ≠ y from hle ((e y).mpr hu)) rfl,(e w.val).mp hw⟩

theorem eventually_germ (hL : L.IsAmple) (r : B.Os y) (hr : r ∈ maximalIdeal (B.Os y)) :
    ∀ᶠ n : ℕ in atTop, r ∈ Ideal.span (pointValues (L^n) y) := by
  have := hL.compactSpace
  have := hL.isSeparated
  obtain ⟨U,hy,t,ht⟩ := B.exists_germOs_eq r
  obtain ⟨d,_,u,hu,hyu,_,hle⟩ := hL.exists_unitOpen_le hy
  obtain ⟨k,w,hw,hw',_⟩ := (hu.eventually_extend_func (t := B.rawOf U t)
    (fun z hz => B.regOn_rawOf U t z (hle hz))).exists
  have he := hw' y hyu
  rw [B.rawOf_apply t hy,ht] at he
  apply LineBundle.eventually_of_add (d*k)
  filter_upwards [hL.eventually_globallyGenerated] with n hn
  obtain ⟨v,hv,hyv⟩ := hn y
  have ha := hyv.mul ((hu.mem_unitOpen.mp hyu).pow k)
  apply (Submodule.smul_mem_iff_of_isUnit _ ha).mp
  apply Ideal.subset_span
  refine ⟨Ideal.mul_mem_left _ _ hr,v*w,?_,?_⟩
  · rw [pow_add,pow_mul,mul_comm]
    exact hv.mul hw
  · rw [Pi.mul_apply,he,← mul_assoc]
    rfl

theorem eventually_spans [IsNoetherianRing (B.Os y)] (hL : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, Ideal.span (pointValues (L^n) y) = maximalIdeal (B.Os y) := by
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian (maximalIdeal (B.Os y))
  have h : ∀ r ∈ t, ∀ᶠ n : ℕ in atTop, r ∈ Ideal.span (pointValues (L^n) y) :=
    fun r hr => eventually_germ y hL r (ht ▸ Submodule.subset_span (Finset.mem_coe.mpr hr))
  filter_upwards [(eventually_all_finset t).mpr h] with n hn
  refine le_antisymm (Ideal.span_le.mpr (fun r hr => hr.1)) ?_
  exact ht.ge.trans (Submodule.span_le.mpr fun r hr => hn r hr)

variable [AlgebraicGeometry.IsNoetherian B] [AlgebraicGeometry.IsNoetherian X]
    [IsRegularLocalRing (O y)] [Infinite (ResidueField (O y))] {b : ℕ}

theorem cuts_of_ample (hL : L.IsAmple) (p : X ⟶ B) (σ : Scalars y)
    (closed : IsClosed ({y} : Set B)) (flat : Through.flatOver p y)
    (dim : finrank (ResidueField (O y)) (CotangentSpace (O y)) = b) :
    ∀ᶠ n : ℕ in atTop, (L^n).GloballyGenerated ∧ Nonempty (BaseCut X (p.lineMap (L^n)) b) := by
  have : IsNoetherianRing (B.Os y) := inferInstanceAs (IsNoetherianRing (O y))
  filter_upwards [hL.eventually_globallyGenerated,eventually_separates y hL closed,
    eventually_spans y hL] with n hn hs ht
  obtain ⟨V⟩ := through_of_span _ y σ hs ht
  exact ⟨hn,V.of_flat p closed flat dim⟩

end
end MSPN.SheafCuts

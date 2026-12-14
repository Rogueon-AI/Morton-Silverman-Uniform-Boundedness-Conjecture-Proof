import MSPN.PointField
import MSPN.UltraProjective

/-!
# Specialization of scheme-valued points along an ultrafilter

A principal open on an affine chart tests a single nonzero regular
function. Evaluation in the ultrafield turns this into eventual
nonvanishing in the varying coefficient fields. The open sets here are
those of the scheme itself.
-/

namespace MSPN
open Filter OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry CategoryTheory AlgebraicGeometry
open scoped Classical Topology
noncomputable section

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {X : Scheme.{0}} {π : X ⟶ sp ℚ} {x : ι → AlgPt π} {y : X}
    {A : Type} [CommRing A]

/-- The chart and its coordinate values. At exceptional indices we require
no map from the chart ring, whose spectrum may have no rational points there. -/
def AffinelySpecializes (u : Ultrafilter ι) (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (x : ι → AlgPt π) (y : X) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (j : sp A ⟶ X) (_ : IsOpenImmersion j)
    (r : A →+* Ultrafield u F) (v : ∀ i, A → F i),
    supp (spMap r ≫ j) = y ∧
    (∀ a, Ultrafield.mk (fun i => v i a) = r a) ∧
    ∀ᶠ i in u, ∃ (s : A →+* F i) (φ : F i →ₐ[ℚ] AlgebraicClosure ℚ),
      (∀ a, s a = v i a) ∧ (x i).val = spMap (φ.toRingHom.comp s) ≫ j

/-- Testing membership of a field-valued point in a principal open. -/
theorem supp_mem_basicOpen {L : Type} [Field L] (r : A →+* L) (a : A) :
    supp (spMap r) ∈ PrimeSpectrum.basicOpen a ↔ r a ≠ 0 := by
  change r a ∉ IsLocalRing.maximalIdeal L ↔ _
  rw [IsLocalRing.notMem_maximalIdeal, isUnit_iff_ne_zero]

/-- It suffices to transfer each nonvanishing separately. In particular no
uniformity in a neighborhood or in the regular function is required. -/
theorem tendsto_of_affine_nonvanishing {L : Type} [Field L] (j : sp A ⟶ X) (r : A →+* L)
    (h : ∀ a, r a ≠ 0 → ∀ᶠ i in u, ∃ s : A →+* AlgebraicClosure ℚ,
        (x i).val = spMap s ≫ j ∧ s a ≠ 0) :
    Tendsto (fun i => supp (x i).val) u (𝓝 (supp (spMap r ≫ j))) := by
  apply tendsto_nhds.mpr
  intro O ho hy
  have hopen : IsOpen (X := PrimeSpectrum A) (j ⁻¹' O) := ho.preimage j.continuous
  have hp : supp (spMap r) ∈ j ⁻¹' O := hy
  obtain ⟨_,⟨a,rfl⟩,hm,hs⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen _ hp
  have hn := (supp_mem_basicOpen r a).mp hm
  filter_upwards [h a hn] with i hi
  obtain ⟨s,he,hne⟩ := hi
  change supp (x i).val ∈ O
  rw [he]
  exact hs ((supp_mem_basicOpen s a).mpr hne)

/-- Convergence in the scheme topology, including when the points are
presented by different embeddings into the algebraic closure. -/
theorem AffinelySpecializes.tendsto (h : AffinelySpecializes u F x y) :
    Tendsto (fun i => supp (x i).val) u (𝓝 y) := by
  obtain ⟨B,_,j,_,r,v,rfl,hv,he⟩ := h
  apply tendsto_of_affine_nonvanishing j r
  intro a ha
  rw [← hv a] at ha
  filter_upwards [Ultrafield.mk_ne_zero.mp ha,he] with i hi hpt
  obtain ⟨s,φ,hs,heq⟩ := hpt
  refine ⟨φ.toRingHom.comp s, heq, ?_⟩
  change φ (s a) ≠ 0
  rwa [map_ne_zero, hs a]

/-- Constructor when maps to the coefficient fields are available
at every index. The points need agree with them only eventually. -/
theorem AffinelySpecializes.of_maps (j : sp A ⟶ X) [IsOpenImmersion j]
    (r : A →+* Ultrafield u F) (s : ∀ i, A →+* F i)
    (φ : ∀ i, F i →ₐ[ℚ] AlgebraicClosure ℚ)
    (hv : ∀ a, Ultrafield.mk (fun i => s i a) = r a)
    (he : ∀ᶠ i in u, (x i).val = spMap ((φ i).toRingHom.comp (s i)) ≫ j) :
    AffinelySpecializes u F x (supp (spMap r ≫ j)) := by
  refine ⟨A,_,j,‹_›,r,(fun i a => s i a),rfl,hv,?_⟩
  filter_upwards [he] with i hi
  exact ⟨s i,φ i,fun _ => rfl,hi⟩

end
end MSPN

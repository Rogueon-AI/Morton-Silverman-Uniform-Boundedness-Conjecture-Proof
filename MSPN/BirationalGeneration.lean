import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

namespace MSPN
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y : Scheme.{0}} {f : Y ⟶ X}

namespace BirationalSystems

def GeneratedOn (A : Y.Line) (U : Y.Opens) : Prop :=
  ∀ y : Y, y ∈ U → ∃ s : Y.Raw, A.Reg s ∧ IsUnit (s y)

theorem unique_over_iso {x y : Y} (hx : f x ∈ isoLocus f) (e : f y = f x) : y = x := by
  let V := f ⁻¹ᵁ isoLocus f
  have hy : f y ∈ isoLocus f := e.symm ▸ hx
  have he : (f ∣_ isoLocus f) (⟨y,hy⟩ : V) = (f ∣_ isoLocus f) (⟨x,hx⟩ : V) := by
    apply (isoLocus f).ι.injective
    change ((f ∣_ isoLocus f) ≫ (isoLocus f).ι) _ = ((f ∣_ isoLocus f) ≫ (isoLocus f).ι) _
    rw [morphismRestrict_ι]
    exact e
  exact congrArg V.ι ((f ∣_ isoLocus f).injective he)

/-- A single large twist works over the entire isomorphism locus. -/
theorem eventually_generated [IsProper f] [AlgebraicGeometry.IsNoetherian Y]
    {L : X.Line} (hL : L.IsAmple) (M : Y.Line) :
    ∀ᶠ n : ℕ in atTop, GeneratedOn (M * f.lineMap L ^ n) (f ⁻¹ᵁ isoLocus f) := by
  let U := f ⁻¹ᵁ isoLocus f
  have _ : CompactSpace ↥U := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (U : Set Y))
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ z : U,
      ∃ s : Y.Raw, (M * f.lineMap L ^ n).Reg s ∧ IsUnit (s z.val) from
    h.mono fun _ hn z hz => hn ⟨z,hz⟩
  apply LineBundle.compact_eventually
  intro z
  obtain ⟨u,hu⟩ := M.exists_frame' z.val
  obtain ⟨W,hz,hw⟩ := hu.exists_regOn
  let V : X.Opens := ⟨(f '' (W : Set Y)ᶜ)ᶜ,(f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hv : f z.val ∈ V := by
    rintro ⟨w,hw',he⟩
    exact hw' ((unique_over_iso (f := f) z.property he).symm ▸ hz)
  obtain ⟨d,_,t,ht,htz,_,hle⟩ := hL.exists_unitOpen_le hv
  have hp := ht.pull f
  rw [map_pow] at hp
  have ht' : z.val ∈ Y.unitOpen (f.rawMap t) := by rw [← ht.preimage_unitOpen]; exact htz
  have hr : M.RegOn (Y.unitOpen (f.rawMap t)) u.val := by
    rw [← ht.preimage_unitOpen]
    intro y hy
    apply hw
    by_contra hn
    exact hle (show f y ∈ X.unitOpen t from hy) ⟨y,hn,rfl⟩
  obtain ⟨k,s,hs,_,e⟩ := (hp.eventually_extend hr).exists
  rw [Scheme.unitOpen_coe_unit, inf_top_eq] at e
  refine ⟨Subtype.val ⁻¹' (Y.unitOpen s : Set Y),
    ((Y.unitOpen s).isOpen.preimage continuous_subtype_val).mem_nhds (show z.val ∈ Y.unitOpen s by rwa [e]),?_⟩
  apply LineBundle.eventually_of_add (d*k)
  filter_upwards [hL.eventually_globallyGenerated] with n hn
  intro w hw'
  obtain ⟨v,hv,hv'⟩ := (hn.pull f) w.val
  rw [map_pow] at hv
  exact ⟨s*v, by rw [pow_add,pow_mul,← mul_assoc,mul_comm M]; exact hs.mul hv,
    (hs.mem_unitOpen.mp hw').mul hv'⟩

end BirationalSystems
end
end MSPN

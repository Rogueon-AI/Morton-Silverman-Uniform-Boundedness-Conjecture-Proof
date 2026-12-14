import MSPN.BirationalSeries
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
import OAI.NumberTheory.Vojta.Noetherian

/-! # A resolution with a common chart for two complete adjoints -/
namespace MSPN.BirationalSystems
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open MSPN.SectionGluing
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y Z : Scheme.{0}} {f : Y ⟶ X}

theorem frame_at {M : Y.Line} {y : Y} {s : Y.Raw} (hs : M.Reg s) (hy : IsUnit (s y)) :
    ∃ (A : Y.Line) (v : Y.Raw), M.Isomorphic A ∧ A.Reg v ∧ IsUnit (v y) ∧
      (∀ z : Y, IsUnit (v z) → v z = 1) := by
  let u := (LineBundle.unitize s)⁻¹
  let v := u.val * s
  have ev (z : Y) (h : IsUnit (s z)) : v z = 1 := by
    change u.val z * s z = 1
    rw [← LineBundle.unitize_apply h]
    exact congrFun (Units.inv_mul (LineBundle.unitize s)) z
  refine ⟨_,v,⟨u,rfl⟩,LineBundle.reg_principalLine_mul.mpr hs,by rw [ev y hy]; exact isUnit_one,?_⟩
  intro z h
  exact ev z (isUnit_of_mul_isUnit_right h)

theorem GeneratedOn.transfer {A M : Y.Line} {U : Y.Opens} (h : GeneratedOn M U)
    (he : M.Isomorphic A) : GeneratedOn A U := by
  obtain ⟨u,rfl⟩ := LineBundle.isomorphic_iff.mp he
  intro y hy
  obtain ⟨s,hs,hu⟩ := h y hy
  exact ⟨u.val*s,LineBundle.reg_principalLine_mul.mpr hs,(Pi.isUnit_iff.mp u.isUnit y).mul hu⟩

structure ResolutionChart (π : X ⟶ Sp K) (H : X.Line) where
  Y : Scheme.{0}
  f : Y ⟶ X
  [integral : IsIntegral Y]
  bir : Birat f
  [proper : IsProper f]
  [proj : IsProjective (f ≫ π)]
  [smooth : Smooth (f ≫ π)]
  t : ℕ
  pos : 0 < t
  L : X.Line
  M : Y.Line
  eL : H.Isomorphic L
  eM : (canonical (f ≫ π) * f.lineMap H ^ t).Isomorphic M
  gen : GeneratedOn M (f ⁻¹ᵁ isoLocus f)
  W : Y.Opens
  sub : W ≤ f ⁻¹ᵁ isoLocus f
  inhabited : (W : Set Y).Nonempty
  a : Y.Raw
  b : X.Raw
  ra : M.Reg a
  rb : L.Reg b
  oneA : ∀ y ∈ W, a y = 1
  oneB : ∀ y ∈ W, b (f y) = 1

attribute [instance] ResolutionChart.integral ResolutionChart.proper ResolutionChart.proj ResolutionChart.smooth

variable {π : X ⟶ Sp K} {H : X.Line}

theorem exists_resolution_chart [CharZero K] [IsIntegral X] [IsProper π]
    (h : H.IsAmple) (hf : H.GloballyGenerated) : Nonempty (ResolutionChart π H) := by
  obtain ⟨Y,f,hf'⟩ := exists_resolves π isClosed_empty (Set.empty_ne_univ (α := X))
  have := hf'.integral
  have := hf'.projective
  have := hf'.snc.smooth
  have := IsProjective.isProper (f ≫ π)
  have := IsProper.of_comp f π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (f ≫ π)

  obtain ⟨t,ht,hg⟩ := ((eventually_gt_atTop 0).and
    (eventually_generated (f := f) h (canonical (f ≫ π)))).exists
  obtain ⟨y,hy⟩ := hf'.birat.dense_preimage_isoLocus.nonempty
  obtain ⟨s,hs,hu⟩ := hg y hy
  obtain ⟨r,hr,hv⟩ := hf (f y)
  obtain ⟨M,a,eM,ha,hya,hA⟩ := frame_at hs hu
  obtain ⟨L,b,eL,hb,hyb,hB⟩ := frame_at hr hv
  let W := (f ⁻¹ᵁ isoLocus f) ⊓ Y.unitOpen a ⊓ (f ⁻¹ᵁ X.unitOpen b)
  exact ⟨⟨Y,f,hf'.birat,t,ht,L,M,eL,eM,hg.transfer eM,W,fun _ hz => hz.1.1,
    ⟨y,⟨hy,ha.mem_unitOpen.mpr hya⟩,hb.mem_unitOpen.mpr hyb⟩,
    a,b,ha,hb,fun z hz => hA z (ha.mem_unitOpen.mp hz.1.2),
    fun z hz => hB (f z) (hb.mem_unitOpen.mp hz.2)⟩⟩

end
end MSPN.BirationalSystems

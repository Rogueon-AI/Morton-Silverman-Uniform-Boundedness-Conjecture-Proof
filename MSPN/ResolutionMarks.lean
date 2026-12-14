import MSPN.ResolutionChart
import MSPN.AdjointGraph

/-! # Complete systems on a marked resolution -/
namespace MSPN.BirationalSystems
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open MSPN.SectionGluing
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y Z : Scheme.{0}} {f : Y ⟶ X}

namespace ResolutionChart

variable {π : X ⟶ Sp K} {H : X.Line} (R : ResolutionChart π H)

abbrev U := R.f ⁻¹ᵁ isoLocus R.f

instance integral_U : IsIntegral R.U.toScheme := by
  have : Nonempty R.U.toScheme := R.bir.dense_preimage_isoLocus.nonempty.to_subtype
  exact isIntegral_of_isOpenImmersion R.U.ι

instance immersion : IsOpenImmersion (R.U.ι ≫ R.f) := by
  rw [← morphismRestrict_ι]
  infer_instance

/-- The entire isomorphism locus is used for descent. Only the marks
are required to lie in the smaller chart where both frames are units. -/
structure Marks (R : ResolutionChart π H) (I : Type) where
  [base : IsIntegral X]
  [proper : IsProper π]
  normal : ∀ x : X, IsIntegrallyClosed (X.Os x)
  generated : H.GloballyGenerated
  p : I → R.U.toScheme.pt K
  inside : ∀ i, R.U.ι (p i).support ∈ R.W
  dense : DenseRange fun i => (p i).support
  over : ∀ i, ((R.U.ι ≫ R.f ≫ π).pt (p i)).toRingHom = RingHom.id K

namespace Marks
variable {R} (P : R.Marks I)

def chart : Chart K I R.f R.L := by
  have := P.base
  have := P.proper
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsProjective.isProper (R.f ≫ π)
  refine { normal := P.normal, π := R.f ≫ π, Z := R.U.toScheme, j := R.U.ι,
           p := P.p, dense := P.dense, over := P.over,
           free := P.generated.of_isomorphic R.eL, dvr := ?_ }
  intro x hx
  rw [← morphismRestrict_ι]
  obtain ⟨y,hy⟩ := (R.f ∣_ isoLocus R.f).surjective
    ⟨x,R.bir.mem_isoLocus_of_valuationRing x⟩
  exact ⟨y,congrArg (isoLocus R.f).ι hy⟩

theorem generated_M (z : P.chart.Z) :
    ∃ s : R.Y.Raw, R.M.Reg s ∧ IsUnit (s (P.chart.j z)) :=
  R.gen _ z.property

theorem unitU : (1 : I → K) ∈ P.chart.space R.M := by
  refine ⟨R.a,R.ra,funext fun i => ?_⟩
  change (P.chart.m i).evalOs (R.a (P.chart.m i).support) = 1
  exact (congrArg (P.chart.m i).evalOs (R.oneA _ (P.inside i))).trans (map_one _)

theorem unitV : (1 : I → K) ∈ P.chart.V := by
  refine ⟨_,R.rb.pull R.f,funext fun i => ?_⟩
  change (P.chart.m i).eval (R.f.rawMap R.b) = 1
  rw [← Scheme.pt.eval_pt]
  change (R.f.pt (P.chart.m i)).evalOs (R.b (R.f (P.chart.m i).support)) = 1
  exact (congrArg (R.f.pt (P.chart.m i)).evalOs (R.oneB _ (P.inside i))).trans (map_one _)

theorem unitW : (1 : I → K) ∈ P.chart.space (R.M * R.f.lineMap R.L) := by
  have h := (P.chart.witness P.generated_M).products 1 P.unitV ⟨1,P.unitU⟩
  exact (one_mul (1 : I → K)) ▸ h

def graph (D : P.chart.Dynamics) :
    PairData.SchemeGraph D.G (P.chart.space R.M)
      (P.chart.space (R.M * R.f.lineMap R.L)) P.chart.V :=
  D.graph P.generated_M P.unitU P.unitW

end Marks
end ResolutionChart
end
end MSPN.BirationalSystems

import MSPN.BirationalGeneration
import MSPN.CompleteFactor

/-! # Complete adjoints and Hartogs descent on the isomorphism open -/
namespace MSPN.BirationalSystems
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open MSPN.SectionGluing
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y Z : Scheme.{0}} {f : Y ⟶ X}

/-- Marks on a common open of a normal variety and a proper model. -/
structure Chart (K I : Type) [Field K] (f : Y ⟶ X) (L : X.Line) where
  [integral : IsIntegral Y]
  [normalBase : IsIntegral X]
  [localBase : IsLocallyNoetherian X]
  normal : ∀ x : X, IsIntegrallyClosed (X.Os x)
  π : Y ⟶ Sp K
  [proper : IsProper π]
  Z : Scheme.{0}
  [intZ : IsIntegral Z]
  j : Z ⟶ Y
  [openY : IsOpenImmersion j]
  [openX : IsOpenImmersion (j ≫ f)]
  dvr : ∀ x : X, IsDiscreteValuationRing (X.presheaf.stalk x) → x ∈ Set.range (j ≫ f)
  p : I → Z.pt K
  dense : DenseRange fun i => (p i).support
  over : ∀ i, ((j ≫ π).pt (p i)).toRingHom = RingHom.id K
  free : L.GloballyGenerated

attribute [instance] Chart.proper Chart.intZ
  Chart.openY Chart.openX

namespace Chart
variable {L : X.Line} (C : Chart K I f L)

abbrev m (i : I) := C.j.pt (C.p i)
theorem rat (i : I) : (C.π.pt (C.m i)).toRingHom = RingHom.id K := C.over i
abbrev space (M : Y.Line) := restriction C.m C.π C.rat M
abbrev V := C.space (f.lineMap L)

theorem sub (M : Y.Line) :
    C.space M ≤ restriction C.p (C.j ≫ C.π) C.over (C.j.lineMap M) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨_,hs.pull C.j,funext fun i => (Scheme.pt.eval_pt C.j (C.p i) _).symm⟩

/-- Multipliers extend even if the adjoint has exceptional base points. -/
theorem hartogs :
    C.V = restriction C.p (C.j ≫ C.π) C.over (C.j.lineMap (f.lineMap L)) := by
  have := C.normalBase
  have := C.localBase
  refine le_antisymm (C.sub _) ?_
  rintro _ ⟨t,ht,rfl⟩
  have ht' : ((C.j ≫ f).lineMap L).Reg t := by
    rw [Scheme.Hom.comp_lineMap]; exact ht
  obtain ⟨s,hs,rfl⟩ := extends_of_dvr C.normal C.dvr ht'
  refine ⟨_,hs.pull f,?_⟩
  funext i
  rw [Scheme.Hom.comp_rawMap]
  exact Scheme.pt.eval_pt C.j (C.p i) _

def witness {M : Y.Line} (gen : ∀ z : C.Z, ∃ s : Y.Raw, M.Reg s ∧ IsUnit (s (C.j z))) :
    LineSystems.Witness (C.space M) (C.space (M * f.lineMap L)) C.V where
  X := C.Z
  π := C.j ≫ C.π
  p := C.p
  over := C.over
  dense := C.dense
  M := C.j.lineMap M
  L := C.j.lineMap (f.lineMap L)
  small := C.sub _
  large := by rw [← map_mul]; exact C.sub _
  complete := C.hartogs
  generate := by
    intro z
    obtain ⟨s,hs,hu⟩ := gen z
    exact ⟨_,hs.pull C.j,(C.j.isUnit_rawMap _ _).mpr hu,s,hs,
      funext fun i => Scheme.pt.eval_pt C.j (C.p i) s⟩
  free := fun i => ((C.free.pull f).pull C.j) (C.p i).support
  products := by
    rintro _ ⟨v,hv,rfl⟩ ⟨_,u,hu,rfl⟩
    refine ⟨u*v,hu.mul hv,?_⟩
    funext i
    exact (map_mul (C.m i).eval _ _).trans (mul_comm _ _)

theorem finite [CharZero K] (M : Y.Line) : Module.Finite K (C.space M) := by
  have := C.integral
  exact finite_restriction C.m C.π C.rat M

theorem dense_model : DenseRange fun i => (C.m i).support := by
  have := C.integral
  have ho : DenseRange C.j := C.j.isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  exact ho.comp C.dense C.j.continuous

end Chart
end
end MSPN.BirationalSystems

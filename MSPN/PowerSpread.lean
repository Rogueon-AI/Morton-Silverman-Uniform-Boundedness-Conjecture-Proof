import MSPN.PowerBirat
import MSPN.RelPowerFiber
import MSPN.MainClosure

/-! # All lengths from one family, with unchanged base boundary -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {q d₀ : ℕ} {V Z X : Scheme.{0}} {π : V ⟶ Sp (LimitField s)}
  {r : Z ⟶ Sp (LimitField s)} {P : GeoPower π r n} {φ ψ : V ⟶ PSpace (Fin (q+1))}

namespace OneGraph
variable {Q : ℕ} (G : OneGraph B π φ ψ Q)
  {Y : Scheme.{0}} {b : Y ⟶ B.B} (R : RelPower G.p b n)

set_option maxHeartbeats 1600000 in
theorem spread [Smooth π] [GeometricallyIntegral π] (P : GeoPower π r n) :
    Nonempty (SpreadGraph B G.Δ P φ ψ Q) := by
  have := P.integral
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨Y,b,⟨R⟩,hproj⟩ := RelPower.exists_power G.p n
  obtain ⟨z,hz,he⟩ := R.fiber G.fiber P
  obtain ⟨R'⟩ := R.restrict G.U
  have hsm : Smooth (G.p ∣_ G.U) := G.smooth
  have hb := R'.smooth
  have hw (t : Sp (LimitField s)) : B.G.w.hom t = genericPoint B.B :=
    (congrArg B.G.w.hom (Subsingleton.elim t _)).trans B.G.hw
  have hi := integral_above_open G.U G.generic hw hz
  obtain ⟨X,f,hX,hf,ho,hπ⟩ := projective_main_closure b G.U hi
  have hw' : Set.range B.G.w.hom ⊆ (G.U : Set B.B) := by
    rintro _ ⟨t,rfl⟩
    rw [hw]
    exact G.generic
  obtain ⟨l,hl,hfib⟩ := lift_main_fiber ho hw' hz
  have := B.projective
  have hproper := IsProjective.isProper ((f ≫ b) ≫ B.G.b)
  have hit (i : Fin n) : l ≫ f ≫ R.p i = P.p i ≫ G.i := by
    rw [← Category.assoc,hl,he]

  refine ⟨{
    X := X, p := f ≫ b
    s := fun i => f ≫ R.p i ≫ G.s, g := fun i => f ≫ R.p i ≫ G.g
    bir := G.power_bir R f l P hit
    i := l, fiber := hfib, src := ?_, dst := ?_
    δ := G.δ, reg := G.reg, nz := G.nz
    smooth := smooth_main ho hb G.base
    polar := (G.power_polar R).pull f }⟩
  · intro i
    rw [← Category.assoc f,← Category.assoc,hit,Category.assoc,G.src]
  · intro i
    rw [← Category.assoc f,← Category.assoc,hit,Category.assoc,G.dst]

end OneGraph
end
end MSPN

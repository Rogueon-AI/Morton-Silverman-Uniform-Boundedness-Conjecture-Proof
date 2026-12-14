import MSPN.Assembly
import OAI.NumberTheory.Vojta.Geometry.Height.Center
import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound
import OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GlobalCost
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
open Filter Function Module OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith ArithmeticJacobian
open scoped Classical

/-! # A valuative test for an adelic Jacobian bound without a smooth model -/
namespace MSPN.Valuative
noncomputable section

theorem jacobian : BoundedDegreeJacobianBound :=
  ArithmeticJacobian.boundedDegreeJacobianBound dlogIsometry
    (arithLimitTheorem (Boundary.rational Jacobian.integerJacobianBound))
    (tensorBound InvariantTheory.tensorPrinciple dlogIsometry)

def along {Z I : Type} (l : Ultrafilter Z) (u : Ultrafilter I) : Ultrafilter (Z × I) :=
  l.bind fun z => u.map (Prod.mk z)

theorem along_iff {Z I : Type} {l : Ultrafilter Z} {u : Ultrafilter I} {p : Z × I → Prop} :
    (∀ᶠ t in along l u, p t) ↔ ∀ᶠ z in l, ∀ᶠ i in u, p (z,i) := Iff.rfl

/-- A chart may initially depend on a limiting valuation. Compactness
produces a finite menu of charts and one finite place bound. -/
theorem uniformize {A I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (u : Ultrafilter I)
    (p : A → PlaceBound → ∀ i, Place (F i) → Prop)
    (mono : ∀ a b c, b ≤ c → ∀ i v, p a b i v → p a c i v)
    (loc : ∀ {Z : Type} (l : Ultrafilter Z) (g : Z → I), Tendsto g l u →
      ∀ v : ∀ z, Place (F (g z)), ∃ a b, ∀ᶠ z in l, p a b (g z) (v z)) :
    ∃ (S : Finset A) (b : PlaceBound), ∀ᶠ i in u, ∀ v, ∃ a ∈ S, p a b i v := by
  by_contra! h
  let l := Ultrafilter.of (atTop : Filter (Finset A × PlaceBound))
  let w := along l u
  have hbad : ∀ᶠ (t : (Finset A × PlaceBound) × I) in w, ∃ v : Place (F t.2), ∀ a ∈ t.1.1, ¬p a t.1.2 t.2 v := by
    apply along_iff.mpr
    exact Eventually.of_forall fun z => h z.1 z.2
  have (i : I) : Nonempty (Place (F i)) := ⟨.inf Classical.ofNonempty⟩
  let v := fun t : (Finset A × PlaceBound) × I =>
    Classical.epsilon (fun y : Place (F t.2) => ∀ a ∈ t.1.1, ¬p a t.1.2 t.2 y)
  have ht : Tendsto (@Prod.snd (Finset A × PlaceBound) I) w (u : Filter I) := by
    intro s hs
    exact along_iff.mpr (Eventually.of_forall fun _ => hs)
  obtain ⟨a,b,hp⟩ := loc w Prod.snd ht v
  have hlarge : ∀ᶠ z in l, (({a} : Finset A), b) ≤ z :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  have hl : ∀ᶠ (t : (Finset A × PlaceBound) × I) in w, (({a} : Finset A), b) ≤ t.1 :=
    along_iff.mpr (hlarge.mono fun _ hz => Eventually.of_forall fun _ => hz)
  obtain ⟨t,hh,hp',hle⟩ := (hbad.and (hp.and hl)).exists
  exact Classical.epsilon_spec hh a (hle.1 (Finset.mem_singleton_self a))
    (mono a _ _ hle.2 _ _ hp')

end
end MSPN.Valuative

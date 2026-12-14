import MSPN.Family
import MSPN.GraphDescent
import MSPN.BasicLift

/-!
# The reduction from an actual sequence of projective morphisms

The outstanding input is geometric. It concerns the extracted component,
the normalized graph and construction of the adjoint products. There is no
assumption that the original witnesses have unbounded height, good reduction,
bounded periods or generic position in the ambient projective space.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D : ℕ} {s : ∀ i, Large N d D i}

/-- A complete monomial presentation of the embedded graph used to choose
coordinates. Section spaces are realized as functions on a trivializing locus. -/
structure EmbeddedGraph (s : ∀ i, Large N d D i) where
  J : ℕ
  P : GraphPattern J
  X : Type
  G : Set (X × X)
  V : Submodule (LimitField s) (X → LimitField s)
  b : Module.Basis (Fin P.h) (LimitField s) V
  complete : P.Complete
  rank : Module.finrank (LimitField s) (P.equations G b) = P.t

namespace EmbeddedGraph
variable (F : EmbeddedGraph s)

/-- A basis with the degree-R equation space generated over the code field. -/
def Descended (c : Fin F.P.size → LimitField s) : Prop :=
  let S := Subfield.closure (codeRatios limitFilter (codeAt c))
  ∃ (e : Module.Basis (Fin F.P.h) (LimitField s) F.V)
    (Q : Matrix (Fin F.P.s ⊕ Fin F.P.t) (Fin F.P.s ⊕ Fin F.P.t) S),
    Submodule.span (LimitField s) (Set.range (Q.map S.subtype).col) = F.P.equations F.G e

theorem choose_code :
    ∃ c : Fin F.P.size → LimitField s, F.P.IsGraphCode F.G F.b c ∧ F.Descended c ∧
      ∀ x : Fin F.J → LimitField s, F.P.Sample x F.G F.V →
        ∀ᶠ i in limitFilter, chartValue F.P.polynomials (codeAt x i) ≠ 0 ∧
          ht (codeAt c i) ≤ ht (chartValue F.P.polynomials (codeAt x i)) := by
  obtain ⟨c,hc,h⟩ := F.P.minimizing_code F.G F.b F.complete F.rank
  refine ⟨c,hc,F.P.code_equation_generators F.G F.b F.complete F.rank hc,?_⟩
  intro x hx
  exact h x (codeAt x) (fun j => Ultrafield.mk_rep _) hx

/-- The two missing constructions are confined to this proposition.
A model must use the minimized graph field. The costs must be chosen
before n and m. The product data do not mention the Vojta exceptional set. -/
def Realizable (C : Core s) : Prop :=
  ∀ c : Fin F.P.size → LimitField s, F.P.IsGraphCode F.G F.b c → F.Descended c →
    ∃ (L : Normalized C c) (a : Costs), ∀ n m : ℕ, 0 < n → 0 < m →
      Nonempty (AdjointProducts L a n m F.P F.G F.V)

theorem contradiction {C : Core s} (data : F.Realizable C)
    (hd : 2 ≤ d) (hD : 1 ≤ D)
    (V : OAI.NumberTheory.Vojta.TruncatedHeightInequality) : False := by
  obtain ⟨c,hc,desc,cheap⟩ := F.choose_code
  obtain ⟨L,a,prod⟩ := data c hc desc
  obtain ⟨big,R,hR,hb⟩ := L.specialize hd
  let p := charges C F.J F.P.degree R hR hd a
  apply impossible_products (p := p) (Q := F.P) (G := F.G) (V := F.V)
    (c := c) V hD le_rfl cheap big
  intro n m hn hm
  exact ⟨(prod n m hn hm).some.toProducts hn hd hR hb⟩

end EmbeddedGraph

/-- Proof obligation over an extracted component. The product data
include the two divisor estimates, before Vojta and arithmetic specialization. -/
def GeometricConstruction (N d D : ℕ) : Prop :=
  ∀ (s : ∀ i, Large N d D i) (C : Core s), ∃ F : EmbeddedGraph s, F.Realizable C

theorem uniform_from_geometry (hd : 2 ≤ d) (hD : 1 ≤ D)
    (V : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (geom : GeometricConstruction N d D) : Uniform N d D := by
  apply uniform_of_no_sequence
  intro s
  obtain ⟨C⟩ := extract_core s (by omega)
  obtain ⟨F,hF⟩ := geom s C
  exact F.contradiction hF hd hD V

end
end MSPN

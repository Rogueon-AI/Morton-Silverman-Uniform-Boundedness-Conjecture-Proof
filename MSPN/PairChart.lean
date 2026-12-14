import MSPN.PairSlots
import MSPN.PairLift
import MSPN.RatioChart

namespace MSPN
open Set
open scoped Classical
noncomputable section
variable {N d D : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

namespace PairLift
variable (E : PairLift C) (D' : AdjacentPlan E.a E.b (E.q+1) E.R)

/-- The sampling space is auxiliary. Its topology expresses the fact
that an entire configuration fits into every nonempty open of E.P.X. -/
def chart (h : E.P.Rank D') (hm : E.P.Meets D') (hd : 2 ≤ d) :
    RatioChart (E.initial D' h hd) := by
  let _ := populationTopology (E.P.family D')
  let _ : IrreducibleSpace (E.P.Row D') := population_irreducible _ hm
  exact {
    X := E.P.X
    M := univ
    S := E.P.systems
    A := E.P.Row D'
    T := univ
    dense := dense_univ
    system := fun j => (E.P.packed D' j).1
    slot := fun j => (E.P.packed D' j).2
    usable := E.P.usable D' hm
    sample := ⟨univ,isOpen_univ,univ_nonempty,fun z _ _ => E.P.samples D' z⟩ }

end PairLift
end
end MSPN

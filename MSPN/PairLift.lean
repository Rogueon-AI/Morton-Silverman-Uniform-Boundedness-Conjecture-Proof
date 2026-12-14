import MSPN.PairChoice
import MSPN.Minimum
namespace MSPN
open Set Projectivization OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {N d D q a b : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

def PairData.project (P : PairData (LimitField s) a b q) (x : P.X) : Pt (LimitField s) q :=
  Projectivization.mk _ (fun i => (P.v i).val x)
    (Function.ne_iff.mpr (exists_eval_ne_zero P.v P.hV x))

structure PairLift (C : Core s) where
  a : ℕ
  b : ℕ
  q : ℕ
  R : ℕ
  L : RawLift C q R
  P : PairData (LimitField s) a b q
  degree : d^C.period ≤ R
  graph : ∀ z : P.G, L.g (P.project z.val.1) = P.project z.val.2
  dense : closure (Set.range (fun z : P.G => P.project z.val.1)) = L.X

namespace PairLift
variable (E : PairLift C) (D' : AdjacentPlan E.a E.b (E.q+1) E.R)

def initial (h : E.P.Rank D') (hd : 2 ≤ d) : InitialGraph C := by
  let F : EmbeddedGraph s := ⟨D'.J,D'.pattern,E.P.X,E.P.G,E.P.V,E.P.v,D'.complete,h E.P.v⟩
  refine ⟨F,E.q,Equiv.refl _,E.L,E.P.v,?_,?_,E.degree⟩
  · exact ⟨fun z => Function.ne_iff.mpr (exists_eval_ne_zero E.P.v E.P.hV z.val.1),
      fun z => Function.ne_iff.mpr (exists_eval_ne_zero E.P.v E.P.hV z.val.2),
      E.dense,E.graph⟩
  · exact le_trans (show 1 ≤ d^C.period from (pow_pos (show 0 < d by omega) C.period : 0 < d^C.period)) E.degree

def Changed {k : ℕ} (c : Fin k → LimitField s) (L : Normalized C c) : Prop :=
  ∃ (T : CoordinateChange s E.q) (H : E.L.NewForms T)
    (A : Polarization (E.L.change T H).X (E.L.change T H).g
      (codeRatios limitFilter (codeAt c)) (d^C.period)),
    L = (E.L.change T H).withField c A

end PairLift
end
end MSPN

import MSPN.BasisClosure
import MSPN.BasisTransport

/-! # A marked pair from a normal polarized variety with its complete embedding -/
namespace MSPN
open AlgebraicGeometry CategoryTheory Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry BirationalSystems
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski

variable {N d D : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

/-- The data needed before resolving or choosing either adjoint. -/
structure NormalModel (C : Core s) where
  X : Scheme.{0}
  π : X ⟶ Sp (LimitField s)
  H : X.Line
  V : Invariant π H
  q : ℕ
  v : Basis (Fin (q+1)) (LimitField s) V.coordinates
  r : ℕ
  degree : d^C.period ≤ r
  L : RawLift C q r
  graph : ∀ t, L.g (V.imagePoint v t) = V.imagePoint v (V.step t)
  dense : closure (Set.range (V.imagePoint v)) = L.X
  marked : ∀ t, L.ν (V.imagePoint v t) ∈ marksOf s

namespace NormalModel
variable (M : NormalModel C)

def resolution : ResolutionChart M.π M.H := by
  have := M.V.base
  have := M.V.proper
  exact (exists_resolution_chart M.V.ample M.V.free).some

variable (R : ResolutionChart M.π M.H)
abbrev P := M.V.marks R
abbrev edges := M.V.dynamics R
def basis := M.v.map (M.V.transfer R).choose
abbrev pair := (M.P R).pair (M.edges R) (M.basis R)

theorem project (i : M.V.Idx R) :
    (M.pair R).project i = M.V.imagePoint M.v i.val := by
  obtain ⟨a,_,ha⟩ := (M.V.transfer R).choose_spec
  unfold PairData.project Invariant.imagePoint
  apply (Projectivization.mk_eq_mk_iff' ..).mpr
  refine ⟨a i,?_⟩
  funext j
  symm
  change (M.basis R j).val i = a i * (M.v j).val i.val
  rw [basis,Basis.map_apply]
  exact ha (M.v j) i

def lift : PairLift C where
  a := (M.P R).a
  b := (M.P R).b
  q := M.q
  R := M.r
  L := M.L
  P := M.pair R
  degree := M.degree
  graph := by
    intro z
    let t : M.V.edges R := z
    exact (congrArg M.L.g (M.project R t.val.1)).trans ((M.graph _).trans
      ((congrArg (M.V.imagePoint M.v) (show M.V.step t.val.1.val = t.val.2.val from t.property)).trans
        (M.project R t.val.2).symm))
  dense := by
    let u (z : M.V.edges R) := z.val.1.val
    have e : (fun z : (M.pair R).G => (M.pair R).project z.val.1) =
        M.V.imagePoint M.v ∘ u := funext fun z => M.project R z.val.1
    rw [e]
    exact (M.V.same_closure M.v u (M.V.edge_dense R)).trans M.dense

def factors (side : Bool) : RealizedFactor ((M.lift R).P.systems side) :=
  (M.P R).factor (M.edges R) (M.basis R) side

theorem first :
    (canonical (R.f ≫ M.π) * R.f.lineMap M.H ^ R.t).Isomorphic (M.factors R false).F.L :=
  (M.P R).first (M.edges R) (M.basis R)

theorem second :
    (canonical (R.f ≫ M.π) * R.f.lineMap M.H ^ (R.t+1)).Isomorphic (M.factors R true).F.L :=
  (M.P R).second (M.edges R) (M.basis R)

theorem lift_marked (x : (M.lift R).P.X) :
    (M.lift R).L.ν ((M.lift R).P.project x) ∈ marksOf s := by
  change M.L.ν ((M.pair R).project (x : M.V.Idx R)) ∈ _
  exact (congrArg (fun z => M.L.ν z ∈ marksOf s)
    (M.project R (show M.V.Idx R from x))).mpr (M.marked _)

end NormalModel
end
end MSPN

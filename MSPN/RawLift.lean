import MSPN.Geometry
import MSPN.GraphPolarization
import MSPN.WedgeTransport
import MSPN.RawForms

/-!
# A marked lift in arbitrary coordinates

The equations and the homogeneous presentation may use arbitrary
coefficients in the limit field. Only their degrees need to be bounded.
-/
namespace MSPN
open Filter MvPolynomial Projectivization OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D q R : ℕ} {s : ∀ i, Large N d D i}

/-- An embedded lift with no field of definition constraint. -/
structure RawLift (C : Core s) (q R : ℕ) where
  X : Set (Pt (LimitField s) q)
  g : Pt (LimitField s) q → Pt (LimitField s) q
  ν : Pt (LimitField s) q → Pt (LimitField s) N
  closed : @IsClosed _ (projectiveZariski (LimitField s) q) X
  irreducible : @IsIrreducible _ (projectiveZariski (LimitField s) q) X
  lift : ProjectiveOpenLift X C.W ν
  graph : SegreGraph X ν
  finite : ∀ y, {x ∈ X | ν x = y}.Finite
  comm : ∀ x ∈ X, ν (g x) = C.g^[C.period] (ν x)
  forms : RawForms X g (d^C.period) R

theorem Core.rawLift (C : Core s) (hR : C.deg ≤ R) :
    ∃ L : RawLift C N R, L.X = C.W ∧ L.g = C.g^[C.period] ∧ L.ν = id := by
  obtain ⟨P,hP,hn,he⟩ := C.presented.iterate C.period
  let _ := projectiveZariski (LimitField s) N
  refine ⟨⟨C.W,C.g^[C.period],id,C.closed,C.irreducible,?_,segreGraph_id _,
      fun y => (Set.finite_singleton y).subset (fun _ h => h.2),fun _ _ => rfl,
      ⟨C.num,fun _ => C.deg,P,C.eqs,hP,C.homogeneous,fun _ => hR,
        fun x hx _ => hn _ x hx,C.equations,fun x hx _ => he x hx,C.mapsTo_component⟩⟩,
    rfl,rfl,rfl⟩
  exact openLift_of_homeomorph C.closed C.irreducible isOpen_univ isOpen_univ
    (by simpa using C.irreducible.nonempty) (Homeomorph.refl _) (fun _ => rfl)

variable {C : Core s} (F : EmbeddedGraph s)
abbrev coords (B : Module.Basis (Fin (q+1)) (LimitField s) F.V) (a : F.X) :
    Fin (q+1) → LimitField s := fun i => (B i).val a

/-- Realization of the two projections of the graph in a particular basis. -/
structure Displays (B : Module.Basis (Fin (q+1)) (LimitField s) F.V)
    (L : RawLift C q R) : Prop where
  hx : ∀ z : F.G, coords F B z.val.1 ≠ 0
  hy : ∀ z : F.G, coords F B z.val.2 ≠ 0
  range : Set.range (fun z : F.G => Projectivization.mk _ (coords F B z.val.1) (hx z)) = L.X
  values : ∀ z : F.G, L.g (Projectivization.mk _ (coords F B z.val.1) (hx z)) =
    Projectivization.mk _ (coords F B z.val.2) (hy z)

namespace RawLift
variable {F} (L : RawLift C q R) {k : ℕ} {c : Fin k → LimitField s}

def withField (L : RawLift C q R) (c : Fin k → LimitField s)
    (P : Polarization L.X L.g (codeRatios limitFilter (codeAt c)) (d^C.period)) :
    Normalized C c :=
  ⟨q,L.X,L.g,L.ν,L.closed,L.irreducible,L.lift,L.graph,L.finite,L.comm,P⟩

open WedgeDescent in
theorem recover {F : EmbeddedGraph s} {B : Module.Basis (Fin (q+1)) (LimitField s) F.V}
    (h : Displays F B L) (hd : d^C.period ≤ R) (hR : 1 ≤ R)
    {ι : Type} [Fintype ι] {w : ι → Fin R → Fin (q+1) × Fin (q+1)}
    (full : Complete w)
    (desc : Descends (Subfield.closure (codeRatios limitFilter (codeAt c)))
      (wordRows w (fun z : F.G => coords F B z.val.1) (fun z : F.G => coords F B z.val.2))) :
    Nonempty (Polarization L.X L.g (codeRatios limitFilter (codeAt c)) (d^C.period)) := by
  let A := L.forms
  exact Polarization.of_projections A.P A.J A.hP A.hJ hd A.hb L.irreducible
    (ProjectionLaws.of_graph (g := L.g) w _ _ desc full hR hd A.hP h.hx h.hy h.range h.values A.ha)
    A.hn A.he A.ha A.hm

end RawLift
end
end MSPN

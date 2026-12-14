import MSPN.CorePoints
import MSPN.CompleteEmbedding
import MSPN.NormalGeneration

/-! # A normally generated complete embedding of the normalized component -/
namespace MSPN
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open OAI.NumberTheory.Transcendence BirationalSystems
open scoped Classical
noncomputable section

variable {N d D : ℕ} {s : ∀ i, Large N d D i} {C : Core s} {P : CorePoints C}

/-- Change only the line bundle. The marked family and dynamics are retained. -/
def CorePoints.power (P : CorePoints C) (l : ℕ) (hl : 0 < l) :
    Invariant P.π (P.H^l) where
  base := P.V.base
  proper := P.V.proper
  normal := P.V.normal
  ample := P.V.ample.pow hl
  free := P.V.free.pow l
  g := P.V.g
  T := P.V.T
  p := P.V.p
  over := P.V.over
  dense := P.V.dense
  step := P.V.step
  eq := P.V.eq

structure CoreEmbeddingData (P : CorePoints C) where
  l : ℕ
  hl : 0 < l
  va : (P.H^l).IsVeryAmple P.π
  ng : NormallyGenerated (P.H^l)
  q : ℕ
  v : Basis (Fin (q+1)) (LimitField s) (P.power l hl).coordinates
  a : Fin (q+1) → P.X.Raw
  ha : (P.H^l).Generates a
  ev : ∀ t, (fun i => (P.V.p t).eval (a i)) = fun i => (v i).val t

theorem CorePoints.exists_coreEmbeddingData (P : CorePoints C) :
    Nonempty (CoreEmbeddingData P) := by
  have := P.V.base
  have := P.V.proper
  obtain ⟨l,hl,va,ng⟩ := exists_normallyGenerated P.π (H := P.H) P.V.ample
  let V := P.power l hl
  have : Nonempty V.T := V.dense.nonempty
  have : Module.Finite (LimitField s) V.coordinates :=
    SectionGluing.finite_restriction V.p P.π V.over (P.H^l)
  have gen : GeneratesAtPoints V.coordinates := by
    intro t
    obtain ⟨r,hr,h⟩ := V.free (V.p t).support
    exact ⟨⟨_,r,hr,rfl⟩,(h.map (V.p t).evalOs).ne_zero⟩
  let q := finrank (LimitField s) V.coordinates - 1
  let v : Basis (Fin (q+1)) (LimitField s) V.coordinates :=
    Module.finBasisOfFinrankEq _ _ (Nat.sub_add_cancel gen.finrank_pos).symm
  obtain ⟨a,ha,he⟩ := V.basis_generates v
  exact ⟨⟨l,hl,va,ng,q,v,a,ha,fun t => funext (he t)⟩⟩

namespace CoreEmbeddingData
variable (E : CoreEmbeddingData P)

abbrev H := P.H^E.l
abbrev V := P.power E.l E.hl
abbrev φ := E.ha.hom

theorem proj (t : E.V.T) :
    E.φ.pt (E.V.p t) = PointClosure.proj (E.V.imagePoint E.v t) := by
  have h := (congrArg (PSpace.Rep (E.φ.pt (E.V.p t))) (E.ev t)).mp
    (E.ha.hasCoords.rep (P.V.p t))
  exact h.unique (PointClosure.rep_mk (E.V.at_nonzero E.v t))

instance closed : IsClosedImmersion (prod.lift P.π E.φ) := by
  apply E.V.complete_embedding E.v (LinearEquiv.refl _ _) E.φ E.va
  intro t
  rw [E.proj]
  exact PointClosure.rep _

theorem polar : (E.V.g.lineMap E.H).Isomorphic (E.H ^ (d^C.period)) := by
  change (P.V.g.lineMap (P.H^E.l)).Isomorphic ((P.H^E.l) ^ (d^C.period))
  rw [map_pow, ← pow_mul, mul_comm E.l, pow_mul]
  exact P.polarization.pow E.l

theorem poly (hd : 2 ≤ d) :
    ∀ z : P.X.Raw, (E.H^(d^C.period)).Reg z →
      ∃ p : MvPolynomial (Fin (E.q+1)) (LimitField s),
        p.IsHomogeneous (d^C.period) ∧ P.π.polyRaw E.a p = z := by
  intro z hz
  exact E.ng.polynomial P.π (E.V.transformed_spans E.v (LinearEquiv.refl _ _) E.ha E.ev)
    (pow_pos (show 0 < d by omega) _) hz

end CoreEmbeddingData
end
end MSPN

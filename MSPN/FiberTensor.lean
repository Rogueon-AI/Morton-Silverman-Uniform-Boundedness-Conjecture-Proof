import MSPN.FiberRestriction
import MSPN.AdjointVanishing
import MSPN.TensorSections

/-! # Extending tensor coordinates from one distinguished fiber -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open SheafCuts BaseSections
open scoped Classical
noncomputable section

variable {K T : Type} [Field K] {X Y : Scheme.{0}} {b Q n : ℕ}
    {A : Y.Line} {S : LinearSystem T K}

/-- Evaluation on the distinguished fiber. The span and the dimension
of the multivariable space are conclusions of interpolation. -/
structure FiberModel (q : Y ⟶ sp K) (C : BaseCut Y A b) (F : Y.Line)
    (S : LinearSystem T K) (n : ℕ) where
  grid : Fin S.dim → T
  det : (Matrix.of fun i j => S.v (grid i) j).det ≠ 0
  ev : letI := C.vs F q
       Γ(C.target F,C.U) →ₗ[K] ((Fin n → T) → K)
  inj : Function.Injective ev
  pure : ∀ j : S.Axis n, ∃ v, ∀ z, ev v z = ∏ i, S.v (z i) (j i)
  slice : ∀ (v : Γ(C.target F,C.U)) z i, ∃ c : Fin S.dim → K,
    ∀ t, ev v (Function.update z i t) = ∑ j, c j * S.v t j

variable [IsIntegral X] {p : X ⟶ sp ℚ} [Smooth p]
  [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  {W : BoundaryPresentation X Q} {ω D I : X.Line} {M : X.Modules}
  {g : Y ⟶ X} {q : Y ⟶ sp K} {f : sp K ⟶ sp ℚ} {α : Type}

omit [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem BoundaryPresentation.top_identification
    (h : W.twist = D ^ (b+1)) (hj : Represents (W.rounded ω) M) (g : Y ⟶ X) :
    Nonempty (pb g M ≅ sheaf (twistBy (g.lineMap (W.uncut ω)) (g.lineMap D) b 0)) := by
  rw [twist_pos _ _ (Nat.zero_le b),Nat.sub_zero,← map_pow,← map_mul,← h]
  exact hj.pull g

namespace FiberModel
variable {C : BaseCut Y (g.lineMap D) b}
    (E : FiberModel q C (g.lineMap (W.uncut ω)) S n)
    (e : pb g M ≅ sheaf (twistBy (g.lineMap (W.uncut ω)) (g.lineMap D) b 0))
    (v : α → Γ(M,⊤))

def values (z : Fin n → T) (i : α) : K :=
  E.ev (C.restrict _ (rational e v i)) z

/-- One matrix for all tuples. The original rational sections are
unchanged, and the interpolation identity holds on every tuple. -/
theorem extend (kv : KawamataViehweg) (P : W.Positive p ω D I)
    (hQ : 0 < Q) (bc : IsPullback g q p f) (hM : IsLine M)
    (span : letI := globals p M
            Submodule.span ℚ (Set.range v) = ⊤) :
    ∃ r : α → S.Axis n → K, RestrictionData r ∧
      ∀ z, S.expanded r z = E.values e v z := by
  let _ := C.vs (g.lineMap (W.uncut ω)) q
  obtain ⟨π,hπ⟩ := S.coordinates E.grid E.det E.ev E.inj E.pure E.slice
  refine ⟨_, C.restrictionData _ bc hM (P.diagonal kv hQ bc b) e v span π,?_⟩
  intro z
  funext i
  exact (hπ (C.restrict _ (rational e v i)) z).symm

end FiberModel
end
end MSPN

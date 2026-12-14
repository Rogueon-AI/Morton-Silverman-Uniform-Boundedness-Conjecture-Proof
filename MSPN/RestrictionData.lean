import MSPN.ClopenCut
import MSPN.DivisorHeight
import MSPN.FrameGrid

/-!
# Choose original sections by restriction to an isolated fiber

The indexing set of rational sections can be infinite. Restriction picks
a finite list, and only the height of this list is ever evaluated.
-/
namespace MSPN
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta SheafCuts
open scoped Classical
noncomputable section

variable {K ι α : Type} [Field K] [Fintype ι]

def RestrictionData (r : α → ι → K) : Prop :=
  ∃ (X Z : Scheme.{0}) (i : Z ⟶ X) (M : Z.Modules) (U : Z.Opens)
    (b : ℕ) (S : Flag X b) (e : S.F b 0 ≅ (Scheme.Modules.pushforward i).obj M)
    (p : X ⟶ sp K),
    S.Vanishing ∧ IsClosed (X := Z) U ∧
    letI := globals p (S.F 0 0)
    letI := sectionsOver i M U p
    ∃ (v : α → Γ(S.F 0 0, ⊤)) (π : Γ(M,U) ≃ₗ[K] (ι → K)),
      Submodule.span K (Set.range v) = ⊤ ∧
      ∀ j, r j = π (finalRestriction i M U e ((S.restriction b).app ⊤ (v j)))

theorem RestrictionData.select {r : α → ι → K} (h : RestrictionData r) :
    ∃ f : ι → α, (Matrix.of (fun j => r (f j))).det ≠ 0 := by
  obtain ⟨X,Z,i,M,U,b,S,e,p,hv,hc,v,π,hspan,hr⟩ := h
  let _ := globals p (S.F 0 0)
  let _ := sectionsOver i M U p
  obtain ⟨f,hf⟩ := S.clopen_basis_matrix i M U hv e hc p v hspan π
  exact ⟨f, by simp only [hr]; exact hf⟩

namespace SectionHeight.Decomposition
variable {Y : TotalSpace} {n b q Q j : ℕ}
  (B : SectionHeight.Decomposition Y n b q Q j α) (f : ι → α)

def select : SectionHeight.Decomposition Y n b q Q j ι :=
  { B with J := ⟨B.J.L,B.J.line,B.J.b,B.J.s ∘ f⟩ }

omit [Fintype ι] in
theorem select_realizes {y : sp K ⟶ Y.X} {z : MSPN.Pt K b} {P G : Fin n → MSPN.Pt K q}
    {w : α → K} (h : B.Realizes y z P G w) (hn : w ∘ f ≠ 0) :
    (B.select f).Realizes y z P G (w ∘ f) := by
  refine ⟨h.base,h.original,h.image,?_,hn,h.outside⟩
  obtain ⟨c,hc,he⟩ := h.adjoint
  exact ⟨c,hc,funext fun i => congrFun he (f i)⟩

end SectionHeight.Decomposition

namespace LinearSystem
variable {X : Type} (S : LinearSystem X K) {n : ℕ}

def expanded (r : α → S.Axis n → K) (z : Fin n → X) (i : α) :=
  ∑ j : S.Axis n, r i j * ∏ t, S.v (z t) (j t)

theorem select_ne_zero {r : α → S.Axis n → K} {z : Fin n → X}
    (f : S.Axis n → α) (hd : (Matrix.of (fun j => r (f j))).det ≠ 0)
    (hn : S.expanded r z ≠ 0) : S.expanded r z ∘ f ≠ 0 := by
  let B := Matrix.of (fun j => r (f j))
  let x : S.Axis n → K := fun j => ∏ t, S.v (z t) (j t)
  have hinj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hd))
  intro he
  have hz : x = 0 := hinj ((show B.mulVec x = 0 from he).trans (Matrix.mulVec_zero B).symm)
  apply hn
  funext i
  change (∑ j, r i j * x j) = 0
  simp [hz]

end LinearSystem
end
end MSPN

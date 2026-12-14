import MSPN.PointBirat
import MSPN.PointForms
import MSPN.CoreEmbeddingData
import MSPN.NormalModel

/-! # The normal polarized model of the extracted periodic component -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry BirationalSystems PointClosure
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski

variable {N d D q : ℕ} {s : ∀ i, Large N d D i} {C : Core s} {P : CorePoints C}

namespace CorePoints
variable (P : CorePoints C) (φ : P.X ⟶ PSpace (Fin (q+1)))
  [IsClosedImmersion (prod.lift P.π φ)]

abbrev ret := induced P.π φ (point ∘ φ.pt ∘ P.V.g.pt)
abbrev down := induced P.π φ (point ∘ (P.ν ≫ P.B.φ).pt)

theorem ret_eq (y : P.X.pt (LimitField s)) (hy : rational P.π y) :
    P.ret φ (point (φ.pt y)) = point (φ.pt (P.V.g.pt y)) :=
  induced_eq P.π φ _ _ hy

theorem down_eq (y : P.X.pt (LimitField s)) (hy : rational P.π y) :
    P.down φ (point (φ.pt y)) = point (P.B.φ.pt (P.ν.pt y)) :=
  induced_eq P.π φ _ _ hy

theorem ret_down (x : Pt (LimitField s) q) (hx : x ∈ imagePoints P.π φ) :
    P.down φ (P.ret φ x) = C.g^[C.period] (P.down φ x) := by
  obtain ⟨y,hy,rfl⟩ := all_image P.π φ hx
  have hg : rational P.π (P.V.g.pt y) := by
    unfold rational
    rw [← Scheme.pt.pt_comp,P.over]
    exact hy
  obtain ⟨z,hz⟩ := P.B.rational_lift C.closed (P.ν.pt y) hy
  have hc : P.ν.pt (P.V.g.pt y) = P.g.pt (P.ν.pt y) := by
    rw [← Scheme.pt.pt_comp,P.comm,Scheme.pt.pt_comp]
  rw [P.ret_eq φ _ hy,P.down_eq φ _ hg,P.down_eq φ _ hy,
    hc,← hz,P.action,P.B.point_φ,P.B.point_φ]

end CorePoints
namespace CoreEmbeddingData
variable (E : CoreEmbeddingData P)

theorem point_eq (t : E.V.T) : point (E.φ.pt (E.V.p t)) = E.V.imagePoint E.v t := by
  rw [E.proj t,point_proj]

theorem ret_mark (t : E.V.T) :
    P.ret E.φ (E.V.imagePoint E.v t) = E.V.imagePoint E.v (E.V.step t) := by
  rw [← E.point_eq,← E.point_eq,P.ret_eq E.φ _ (E.V.over t)]
  exact congrArg (fun x => point (E.φ.pt x)) (E.V.eq t)

theorem down_mark (t : E.V.T) :
    P.down E.φ (E.V.imagePoint E.v t) ∈ marksOf s := by
  obtain ⟨x,hx,e⟩ := P.marked t
  change P.B.m x = P.ν.pt (E.V.p t) at e
  rw [← E.point_eq,P.down_eq E.φ _ (E.V.over t),← e,P.B.point_φ]
  exact hx

theorem dense : closure (Set.range (E.V.imagePoint E.v)) = imagePoints P.π E.φ := by
  have h := dense_imagePoints P.π E.φ E.V.p E.V.over E.V.dense
  simp only [E.point_eq] at h
  exact h

def lift {r : ℕ} (F : RawForms (imagePoints P.π E.φ) (P.ret E.φ) (d^C.period) r) :
    RawLift C E.q r := by
  have := P.V.base
  have := P.V.proper
  exact {
    X := imagePoints P.π E.φ
    g := P.ret E.φ
    ν := P.down E.φ
    closed := isClosed_imagePoints _ _
    irreducible := irreducible_imagePoints P.π E.φ P.V.p P.V.over P.V.dense
    lift := P.B.open_lift P.ν E.φ P.birat
    graph := segre_graph P.π E.φ (P.ν ≫ P.B.φ)
    finite := P.B.finite_fiber P.ν E.φ
    comm := P.ret_down E.φ
    forms := F }

def model {r : ℕ} (hr : d^C.period ≤ r)
    (F : RawForms (imagePoints P.π E.φ) (P.ret E.φ) (d^C.period) r) : NormalModel C where
  X := P.X
  π := P.π
  H := E.H
  V := E.V
  q := E.q
  v := E.v
  r := r
  degree := hr
  L := E.lift F
  graph := E.ret_mark
  dense := E.dense
  marked := E.down_mark

end CoreEmbeddingData

theorem Core.exists_normalModel (C : Core s) (hd : 2 ≤ d) :
    ∃ M : NormalModel C, M.H.IsVeryAmple M.π ∧ M.V.g ≫ M.π = M.π := by
  obtain ⟨P⟩ := C.exists_corePoints
  obtain ⟨E⟩ := P.exists_coreEmbeddingData
  obtain ⟨r,hr,⟨F⟩⟩ := rawForms_of_polar P.π E.φ P.V.g P.over E.ha.hasCoords E.ha
    E.polar (E.poly hd) (P.ret_eq E.φ)
  exact ⟨E.model hr F,E.va,P.over⟩

end
end MSPN

import MSPN.NormalModel
import MSPN.PowerClosure

/-! # The source and iterated image maps on the resolved factor -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {side : Bool} {F : RealizedFactor (E.P.systems side)} {A : PairLift.GeoMarks E L}

open BirationalSystems

namespace NormalModel
variable (M : NormalModel C) (R : ResolutionChart M.π M.H)
  (A : PairLift.GeoMarks (M.lift R) L)

def iter : ℕ → (M.X ⟶ M.X)
  | 0 => 𝟙 _
  | l+1 => iter l ≫ M.V.g

theorem iter_pt (t : M.V.T) (l : ℕ) :
    (M.iter l).pt (M.V.p t) = M.V.p (M.V.step^[l] t) := by
  induction l with
  | zero => exact Scheme.pt.ext (Category.comp_id _)
  | succ l ih => rw [iter,Scheme.pt.pt_comp,ih,M.V.eq,Function.iterate_succ_apply']

theorem iter_emb (t : M.V.T) (l : ℕ) :
    M.V.imagePoint M.v (M.V.step^[l] t) = M.L.g^[l] (M.V.imagePoint M.v t) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← M.graph,ih]

structure Coordinates (M : NormalModel C) (R : ResolutionChart M.π M.H)
    (A : PairLift.GeoMarks (M.lift R) L) where
  φ : M.X ⟶ PSpace (Fin (L.q+1))
  line : (φ.lineMap (PSpace.O1 _)).Isomorphic M.H
  values : ∀ t, PSpace.Rep (φ.pt (M.V.p t)) (A.F (M.V.imagePoint M.v t)).rep

namespace Coordinates
variable {M R A} (H : Coordinates M R A)

abbrev source := R.f ≫ H.φ
abbrev image (m : ℕ) := R.f ≫ M.iter m ≫ H.φ

theorem source_line : (H.source.lineMap (PSpace.O1 _)).Isomorphic (R.f.lineMap M.H) := by
  rw [source,Scheme.Hom.comp_lineMap]
  exact H.line.pull R.f

theorem source_rep (t : M.V.Idx R) :
    PSpace.Rep (H.source.pt ((M.P R).chart.m t)) (A.t t).val.rep := by
  rw [source,Scheme.pt.pt_comp,show R.f.pt ((M.P R).chart.m t) = M.V.p t.val from M.V.point_eq R t]
  have e : (A.t t).val = A.F (M.V.imagePoint M.v t.val) :=
    (A.mark t).trans (congrArg A.F (M.project R t))
  rw [e]
  exact H.values _

theorem image_rep (m : ℕ) (t : M.V.Idx R) :
    PSpace.Rep ((H.image m).pt ((M.P R).chart.m t)) (L.g^[m] (A.t t).val).rep := by
  rw [image,Scheme.pt.pt_comp,show R.f.pt ((M.P R).chart.m t) = M.V.p t.val from M.V.point_eq R t,
    Scheme.pt.pt_comp,iter_pt]
  have e : L.g^[m] (A.t t).val = A.F (M.V.imagePoint M.v (M.V.step^[m] t.val)) := by
    exact (A.iterate m t).trans ((congrArg (fun x => A.F (M.L.g^[m] x)) (M.project R t)).trans
      (congrArg A.F (M.iter_emb t.val m).symm))
  rw [e]
  exact H.values _

theorem two {Z : Scheme.{0}} {r : Z ⟶ Sp (LimitField s)}
    (P : GeoPower (R.f ≫ M.π) r n)
    (h : ∀ j ∈ ({R.t,R.t+1} : Finset ℕ),
      Nonempty (PowerClosure B Δ P H.source (H.image m) m j (d^C.period))) :
    ∀ side, Nonempty (GenericProduct B Δ A (M.factors R side) n m
      (if side then R.t+1 else R.t)) := by
  intro side
  cases side with
  | false =>
    obtain ⟨W⟩ := h R.t (by simp)
    have h₁ : IsIntegral (M.factors R false).F.X := R.integral
    have h₂ : Smooth (M.factors R false).π := R.smooth
    exact ⟨PowerClosure.product (E := M.lift R) (F := M.factors R false) (A := A) W
      (((LineBundle.Isomorphic.refl (canonical (R.f ≫ M.π))).mul
        (H.source_line.pow R.t)).trans (M.first R)) H.source_rep (H.image_rep m)⟩
  | true =>
    obtain ⟨W⟩ := h (R.t+1) (by simp)
    have h₁ : IsIntegral (M.factors R true).F.X := R.integral
    have h₂ : Smooth (M.factors R true).π := R.smooth
    exact ⟨PowerClosure.product (E := M.lift R) (F := M.factors R true) (A := A) W
      (((LineBundle.Isomorphic.refl (canonical (R.f ≫ M.π))).mul
        (H.source_line.pow (R.t+1))).trans (M.second R)) H.source_rep (H.image_rep m)⟩

end Coordinates
end NormalModel
end
end MSPN

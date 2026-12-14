import MSPN.DenseKernel
import MSPN.WordMinimum

/-! # A common graph kernel before and after taking adjoints -/
namespace MSPN
open Matrix Module Projectivization WedgeDescent Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {N d D q R k a b : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

variable {F G : EmbeddedGraph s} {L : RawLift C q R}
  {B : Basis (Fin (q+1)) (LimitField s) F.V} {B' : Basis (Fin (q+1)) (LimitField s) G.V}

theorem DenseDisplays.same_kernel (h : DenseDisplays F B L) (h' : DenseDisplays G B' L)
    (w : WordOrder (q+1) R) :
    (GraphPattern.direct w.word).equations F.G B =
      (GraphPattern.direct w.word).equations G.G B' := by
  ext v
  exact (L.forms.word_kernel w.word h.hx h.hy h.range h.values v).trans
    (L.forms.word_kernel w.word h'.hx h'.hy h'.range h'.values v).symm

set_option maxHeartbeats 800000 in
theorem match_change {K X Y ι : Type} [Field K] {V : Submodule K (X → K)}
    {U : Submodule K (Y → K)} (v : Basis ι K V) (e : Basis ι K V) (b : Basis ι K U) :
    ∃ (u : Basis ι K U) (T : (ι → K) ≃ₗ[K] (ι → K)),
      (∀ x, (fun i => (e i).val x) = T (fun i => (v i).val x)) ∧
      (∀ y, (fun i => (u i).val y) = T (fun i => (b i).val y)) := by
  let S := v.equiv b (Equiv.refl _)
  let T := (v.constr (M' := K) K).trans (e.constr K).symm
  have he (f : V →ₗ[K] K) : (fun i => f (e i)) = T (fun i => f (v i)) := by
    change (e.constr K).symm f = (e.constr K).symm ((v.constr K) ((v.constr K).symm f))
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨e.map S,T,fun x => he ((LinearMap.proj x).comp V.subtype),fun y => ?_⟩
  have hs (i) : S (v i) = b i := by simp [S]
  have h := he (((LinearMap.proj y).comp U.subtype).comp S.toLinearMap)
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,hs] at h
  exact h

theorem DenseDisplays.match_kernel (h : DenseDisplays F B L) (h' : DenseDisplays G B' L)
    (w : WordOrder (q+1) R) (e : Basis (Fin (q+1)) (LimitField s) F.V) :
    ∃ b : Basis (Fin (q+1)) (LimitField s) G.V,
      (GraphPattern.direct w.word).equations F.G e =
        (GraphPattern.direct w.word).equations G.G b := by
  obtain ⟨b,T,hT,hT'⟩ := match_change B e B'
  obtain ⟨H⟩ := L.forms.change T
  exact ⟨b,(h.change (B' := e) T hT H).same_kernel (h'.change (B' := b) T hT' H) w⟩

end
end MSPN

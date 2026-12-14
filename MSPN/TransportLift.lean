import MSPN.RawLift
import MSPN.CoordinateChange
import MSPN.BasisChange

/-!
# A common coordinate change on the two factors of an embedded graph
-/
namespace MSPN
open Projectivization Set
open scoped Classical
noncomputable section
variable {N d D q R : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

abbrev CoordinateChange (s : ∀ i, Large N d D i) (q : ℕ) :=
  (Fin (q+1) → LimitField s) ≃ₗ[LimitField s] (Fin (q+1) → LimitField s)

attribute [local instance] projectiveZariski
namespace RawLift
variable (L : RawLift C q R) (T : CoordinateChange s q)

abbrev NewForms := RawForms (projectivity T '' L.X)
  (projectivity T ∘ L.g ∘ (projectivity T).symm) (d^C.period) R

def change (H : L.NewForms T) : RawLift C q R where
  X := projectivity T '' L.X
  g := projectivity T ∘ L.g ∘ (projectivity T).symm
  ν := L.ν ∘ (projectivity T).symm
  closed := by
    exact (projectivity T).isClosedMap _ L.closed
  irreducible := by
    exact L.irreducible.image _ (projectivity T).continuous.continuousOn
  lift := by
    obtain ⟨V,ho,hv,b,hb,hr,hi⟩ := L.lift
    refine ⟨V,ho,hv,projectivity T ∘ b,(projectivity T).continuous.comp hb,?_,?_⟩
    · rw [range_comp,← (projectivity T).image_closure,hr]
    · intro y
      rw [Function.comp_apply,Function.comp_apply,Homeomorph.symm_apply_apply,hi]
  graph := L.graph.change T
  finite := by
    intro y
    apply ((L.finite y).image (projectivity T)).subset
    rintro z ⟨⟨x,hx,rfl⟩,he⟩
    exact ⟨x,⟨hx,by rwa [Function.comp_apply, Homeomorph.symm_apply_apply] at he⟩,rfl⟩
  comm := by
    rintro z ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply,L.comm _ hx]
  forms := H

end RawLift

variable {F : EmbeddedGraph s} {B B' : Module.Basis (Fin (q+1)) (LimitField s) F.V}
  {L : RawLift C q R}

theorem Displays.change (h : Displays F B L) (T : CoordinateChange s q)
    (he : ∀ x, coords F B' x = T (coords F B x)) (H : L.NewForms T) :
    Displays F B' (L.change T H) := by
  have hx (z : F.G) : coords F B' z.val.1 ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ T.injective).mpr (h.hx z)
  have hy (z : F.G) : coords F B' z.val.2 ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ T.injective).mpr (h.hy z)
  have hp (a : F.X) (ha : coords F B a ≠ 0) (ha' : coords F B' a ≠ 0) :
      Projectivization.mk _ (coords F B' a) ha' = projectivity T (Projectivization.mk _ (coords F B a) ha) := by
    rw [projectivity_mk]
    exact (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,by rw [one_smul,← he]⟩
  refine ⟨hx,hy,?_,?_⟩
  · change _ = projectivity T '' L.X
    rw [← h.range, ← range_comp]
    exact congrArg Set.range (funext fun z => hp _ (h.hx z) (hx z))
  · intro z
    change (projectivity T ∘ L.g ∘ (projectivity T).symm) _ = _
    rw [hp _ (h.hx z) _,hp _ (h.hy z) _,Function.comp_apply,Function.comp_apply,
      Homeomorph.symm_apply_apply,h.values]

end
end MSPN

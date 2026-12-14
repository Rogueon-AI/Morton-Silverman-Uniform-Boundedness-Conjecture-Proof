import MSPN.FiberValues

/-! # Linearity of evaluation in a compatible fiber frame -/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf eval)
open scoped Classical
noncomputable section

variable {X Y : Scheme.{0}} {K : Type} [Field K] {U : X.Opens} {L : X.Line}
  (i : X ⟶ Y) (q : Y ⟶ sp K) (w : X.pt K)
  (hw : w.support ∈ U) (hq : ((i ≫ q).pt w).toRingHom = RingHom.id K)

include hq in
theorem scalar_eval (a : K) :
    w.evalOs (X.germOs U w.support hw ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)
      (i.appTop (q.appTop ((Scheme.ΓSpecIso (.of K)).inv a))))) = a := by
  rw [X.germOs_res]
  have h := Scheme.Hom.eval_spCoord (i ≫ q) a w
  rw [hq,RingHom.id_apply,Scheme.pt.eval_def,Scheme.Hom.spCoord_def,
    Scheme.Hom.rawMap_apply,Sp.raw_eq_germ] at h
  erw [Scheme.Hom.mapOs_germOs (i ≫ q) ⊤ w.support trivial (Sp.global a)] at h
  exact h

/-- Evaluation followed by division by the common frame factor. -/
def pointLinear (L : X.Line) (hw : w.support ∈ U)
    (hq : ((i ≫ q).pt w).toRingHom = RingHom.id K) (d : K) :
    letI := sectionsOver i (sheaf L) U q
    Γ(sheaf L,U) →ₗ[K] K := by
  letI := sectionsOver i (sheaf L) U q
  refine ⟨⟨fun s => value (frames L) s w.hom hw / d,?_⟩,?_⟩
  · intro s t
    simp only [value,germ,map_add,add_div]
  · intro a s
    let r : Γ(X,U) := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)
      (i.appTop (q.appTop ((Scheme.ΓSpecIso (.of K)).inv a)))
    change value (frames L) (r • s) w.hom hw / d = a * (value (frames L) s w.hom hw / d)
    let t : O w.support := X.germOs U w.support hw r
    let e : O w.support →+* K := w.evalOs
    have ht : e t = a := scalar_eval i q w hw hq a
    have he : frames L w.support (germ (sheaf L) (r • s) w.support hw) =
        t * frames L w.support (germ (sheaf L) s w.support hw) :=
      (congrArg (frames L w.support) (Comparison.germ_smul (sheaf L) U w.support hw r s)).trans
        (map_smul (frames L w.support) _ _)
    change e (frames L w.support (germ (sheaf L) (r • s) w.support hw)) / d = _
    rw [he,map_mul,ht, mul_div_assoc]
    rfl

end
end MSPN.SheafCuts

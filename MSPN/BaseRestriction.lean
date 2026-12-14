import MSPN.BaseChange
import MSPN.RestrictionData

/-!
# Rational section families in the restriction argument

The ambient family is supplied over the original field. Its span
after pullback follows from base change in degree zero.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta SheafCuts BaseSections
open scoped Classical
noncomputable section

variable {X Y Z : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
variable {k K α ι : Type} [Field k] [Field K] {f : sp K ⟶ sp k}
    {p : X ⟶ sp k} {q : Y ⟶ sp K} {g : Y ⟶ X}
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- Rational sections in the chosen presentation of the pulled-back bundle. -/
def BaseSections.rational (e : pb g M ≅ N) (v : α → Γ(M,⊤)) (i : α) : Γ(N,⊤) :=
  e.hom.app ⊤ (pull (pullArrow g M) (v i))

theorem BaseSections.span_rational (H : IsPullback g q p f) (h : IsLine M)
    (e : pb g M ≅ N) (v : α → Γ(M,⊤)) :
    letI := globals p M
    letI := globals q N
    Submodule.span k (Set.range v) = ⊤ →
    Submodule.span K (Set.range (rational e v)) = ⊤ := by
  let _ := globals p M
  let _ := globals q N
  let _ := globals q (pb g M)
  intro hv
  let ρ := q.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let l : Γ(pb g M,⊤) →ₗ[K] Γ(N,⊤) := {
    toFun := e.hom.app ⊤
    map_add' := fun x y => map_add _ x y
    map_smul' := fun z x => e.hom.app_smul (ρ z) x }
  have hl : Function.Surjective l := by
    intro x
    refine ⟨e.inv.app ⊤ x,?_⟩
    change e.hom.app ⊤ (e.inv.app ⊤ x) = x
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,e.inv_hom_id,
      Scheme.Modules.Hom.id_app,ConcreteCategory.id_apply]
  change Submodule.span K (Set.range (l ∘ (pull (pullArrow g M) ∘ v))) = ⊤
  rw [Set.range_comp,← Submodule.map_span,span_pull_family H h v hv,Submodule.map_top,
    LinearMap.range_eq_top.mpr hl]

theorem RestrictionData.ofBaseChange {b : ℕ} (H : IsPullback g q p f)
    (h : IsLine M) (S : Flag Y b) (hv : S.Vanishing)
    (e₀ : pb g M ≅ S.F 0 0) (i : Z ⟶ Y) (L : Z.Modules)
    (e : S.F b 0 ≅ (Scheme.Modules.pushforward i).obj L)
    (U : Z.Opens) (hc : IsClosed (X := Z) U) (v : α → Γ(M,⊤)) :
    letI := globals p M
    letI := sectionsOver i L U q
    Submodule.span k (Set.range v) = ⊤ →
    ∀ π : Γ(L,U) ≃ₗ[K] (ι → K),
      RestrictionData (fun j => π (finalRestriction i L U e
        ((S.restriction b).app ⊤ (rational e₀ v j)))) := by
  intro hs π
  exact ⟨Y,Z,i,L,U,b,S,e,q,hv,hc,rational e₀ v,π,span_rational H h e₀ v hs,fun _ => rfl⟩

end
end MSPN

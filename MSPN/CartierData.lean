import MSPN.CartierFlag
import MSPN.CartierQuotient
import MSPN.IsolatedCut
import MSPN.RestrictionData

/-!
# The restriction input of a spread from a Cartier flag

The last pushforward identification is definitional. The closedness
of the isolated fiber follows from the cotangent criterion on the base.
-/
namespace MSPN
open AlgebraicGeometry CategoryTheory IsLocalRing OAI.NumberTheory.Vojta SheafCuts
open scoped Classical
noncomputable section

variable {B D X : Scheme.{0}} {b : ℕ} {K α ι : Type} [Field K]

theorem RestrictionData.ofCartierFlag [IsLocallyNoetherian B]
    [AlgebraicGeometry.IsNoetherian D] (T : CartierFlag X b) (hv : T.toFlag.Vanishing)
    (j : D ⟶ B) [IsClosedImmersion j] (g : T.Z b ⟶ D) (p : D)
    (hc : IsClosed ({p} : Set D))
    (s : Set (maximalIdeal (B.presheaf.stalk (j p))))
    (hs : Submodule.span (ResidueField (B.presheaf.stalk (j p)))
      ((maximalIdeal _).toCotangent '' s) = ⊤)
    (hz : ∀ a ∈ s, j.stalkMap p a.val = 0)
    (π : X ⟶ sp K) :
    let U := isolatedFiber g p (clopen_cut j p hc s hs hz)
    letI := globals π (T.toFlag.F 0 0)
    letI := sectionsOver (T.i b) (T.L b 0) U π
    ∀ v : α → Γ(T.toFlag.F 0 0,⊤), Submodule.span K (Set.range v) = ⊤ →
      ∀ φ : Γ(T.L b 0,U) ≃ₗ[K] (ι → K),
        RestrictionData (fun a => φ (finalRestriction (T.i b) (T.L b 0) U (Iso.refl _)
          ((T.toFlag.restriction b).app ⊤ (v a)))) := by
  intro U v h φ
  exact ⟨X,T.Z b,T.i b,T.L b 0,U,b,T.toFlag,Iso.refl _,π,hv,
    isolatedFiber_closed g p (clopen_cut j p hc s hs hz),v,φ,h,fun _ => rfl⟩

end
end MSPN

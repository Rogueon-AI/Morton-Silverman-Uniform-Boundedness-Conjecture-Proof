import MSPN.SheafCuts
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The clopen fiber of a final cut

A section on an open-and-closed subset of the final cut extends by
zero. The modules in the flag live on the ambient scheme, so we use
the pushforward of the final module to transport this conclusion.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section
variable {X Z : Scheme.{0}} {b : ℕ}

private theorem section_eq_empty (M : Z.Modules) (U : Z.Opens) (hu : U = ⊥)
    (x y : Γ(M,U)) : x = y := by
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_,M.isSheaf⟩ (fun _ : Empty => ⊥)
    U (fun _ => homOfLE bot_le) (by rw [hu]; exact bot_le)
  intro i
  exact nomatch i

/-- The extension has the prescribed value on U and is identically
zero on the complementary open V. -/
theorem extend_zero (M : Z.Modules) (U V : Z.Opens)
    (hu : U ⊔ V = ⊤) (hd : U ⊓ V = ⊥) (x : Γ(M,U)) :
    ∃ s : Γ(M,⊤), M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = x ∧
      M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s = 0 := by
  let cover : Bool → Z.Opens := fun i => if i then U else V
  let t : ∀ i : Bool, Γ(M,cover i) := fun i => by
    cases i
    · exact 0
    · exact x
  have hc : ⊤ ≤ iSup cover := by
    rw [← hu]
    exact sup_le (le_iSup cover true) (le_iSup cover false)
  have ht : TopCat.Presheaf.IsCompatible M.presheaf cover t := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact section_eq_empty M (V ⊓ U) ((inf_comm _ _).trans hd) _ _
    · exact section_eq_empty M (U ⊓ V) hd _ _
    · rfl
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_,M.isSheaf⟩ cover ⊤
    (fun _ => homOfLE le_top) hc t ht
  exact ⟨s,hs true,hs false⟩

theorem clopen_surjective (M : Z.Modules) (U : Z.Opens) (hc : IsClosed (X := Z) U) :
    Function.Surjective (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  let V : Z.Opens := ⟨(↑U : Set Z)ᶜ,hc.isOpen_compl⟩
  have hu : U ⊔ V = ⊤ := by
    ext z
    exact iff_of_true (show z ∈ U ∨ z ∉ U from em _) trivial
  have hd : U ⊓ V = ⊥ := by
    ext z
    exact iff_of_false (fun h => h.2 h.1) (fun h => h)
  intro x
  obtain ⟨s,hs,_⟩ := extend_zero M U V hu hd x
  exact ⟨s,hs⟩

variable (i : Z ⟶ X) (M : Z.Modules) (U : Z.Opens)

/-- The pushforward identification on global sections followed by
restriction on the cut itself. -/
def finalRestriction {N : X.Modules} (e : N ≅ (Scheme.Modules.pushforward i).obj M) :
    Γ(N,⊤) → Γ(M,U) :=
  fun s => M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.hom.app ⊤ s)

theorem finalRestriction_surjective {N : X.Modules}
    (e : N ≅ (Scheme.Modules.pushforward i).obj M) (hc : IsClosed (X := Z) U) :
    Function.Surjective (finalRestriction i M U e) := by
  intro x
  obtain ⟨s,hs⟩ := clopen_surjective M U hc x
  have he (z : Γ((Scheme.Modules.pushforward i).obj M,⊤)) :
      e.hom.app ⊤ (e.inv.app ⊤ z) = z := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,e.inv_hom_id,
      Scheme.Modules.Hom.id_app,ConcreteCategory.id_apply]
  exact ⟨e.inv.app ⊤ s,(congrArg (fun z : Γ(M,⊤) =>
    M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op z) (he s)).trans hs⟩

theorem Flag.clopen_surjective (S : Flag X b) (hv : S.Vanishing)
    (e : S.F b 0 ≅ (Scheme.Modules.pushforward i).obj M) (hc : IsClosed (X := Z) U) :
    Function.Surjective (fun s : Γ(S.F 0 0,⊤) =>
      finalRestriction i M U e ((S.restriction b).app ⊤ s)) :=
  (finalRestriction_surjective i M U e hc).comp (S.surjective hv le_rfl)

variable {K : Type} [Field K]

/-- The scalar action on sections on the distinguished open is induced
by the ambient map to the spectrum of the ground field. -/
abbrev sectionsOver (p : X ⟶ sp K) : Module K Γ(M,U) :=
  Module.compHom _ ((Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (i.appTop.hom.comp (p.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)))

def finalRestrictionLinear (p : X ⟶ sp K) {N : X.Modules}
    (e : N ≅ (Scheme.Modules.pushforward i).obj M) :
    letI := globals p N
    letI := sectionsOver i M U p
    Γ(N,⊤) →ₗ[K] Γ(M,U) := by
  letI := globals p N
  letI := sectionsOver i M U p
  let ρ := p.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let j := homOfLE (le_top : U ≤ ⊤)
  refine ⟨⟨finalRestriction i M U e,?_⟩,?_⟩
  · intro x y
    exact (congrArg (fun z : Γ(M,⊤) => M.presheaf.map j.op z)
      (map_add (e.hom.app ⊤).hom x y)).trans (map_add (M.presheaf.map j.op).hom _ _)
  · intro a x
    exact (congrArg (fun z : Γ(M,⊤) => M.presheaf.map j.op z)
      (e.hom.app_smul (ρ a) x)).trans
        (M.map_smul j (i.appTop.hom (ρ a)) (e.hom.app ⊤ x))

/-- Once the sections on the isolated fiber are identified with the
desired coordinate space, restriction to those coordinates is surjective.
The sections defining the rows can be chosen from the original list. -/
theorem Flag.clopen_basis_matrix (S : Flag X b) (hv : S.Vanishing)
    (e : S.F b 0 ≅ (Scheme.Modules.pushforward i).obj M) (hc : IsClosed (X := Z) U)
    {α ι : Type} [Fintype ι] (p : X ⟶ sp K) :
    letI := globals p (S.F 0 0)
    letI := sectionsOver i M U p
    ∀ v : α → Γ(S.F 0 0,⊤), Submodule.span K (Set.range v) = ⊤ →
      ∀ π : Γ(M,U) ≃ₗ[K] (ι → K),
        ∃ f : ι → α, (Matrix.of (fun j => π (finalRestriction i M U e
          ((S.restriction b).app ⊤ (v (f j)))))).det ≠ 0 := by
  let _ := globals p (S.F 0 0)
  let _ := globals p (S.F b 0)
  let _ := sectionsOver i M U p
  intro v h π
  exact S.basis_matrix hv p v h (π.toLinearMap.comp (finalRestrictionLinear i M U p e))
    (π.surjective.comp (finalRestriction_surjective i M U e hc))

end
end MSPN.SheafCuts

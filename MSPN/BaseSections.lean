import MSPN.BaseChart

/-!
# Descent of global sections on a finite affine cover

There are only finitely many scalar basis indices in the expansions
of a given section on the cover. Uniqueness on overlaps glues the
coefficients to global sections before extending the field.
-/
namespace MSPN.BaseSections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta TopologicalSpace
open scoped Classical
noncomputable section

variable {X Y T : Scheme.{0}} {ι I : Type} {M : X.Modules} {N : Y.Modules}
variable {g : Y ⟶ X} (q : Y ⟶ T) (a : M ⟶ (Scheme.Modules.pushforward g).obj N)

abbrev pull (s : Γ(M,⊤)) : Γ(N,⊤) := app a ⊤ s

variable (U : I → X.Opens) (b : ι → Γ(T,⊤))

theorem glue (cover : ⊤ ≤ iSup U)
    (h : ∀ i j, Frame a (U i ⊓ U j))
    (e : ∀ i j, RingExpansion (g.app (U i ⊓ U j))
      (fun k => coeff q (g ⁻¹ᵁ (U i ⊓ U j)) (b k)))
    (t : Γ((Scheme.Modules.pushforward g).obj N,⊤))
    (d : Finset ι) (v : ∀ i, ι → Γ(M,U i))
    (hv : ∀ i, combine q a b (U i) d (v i) =
      ((Scheme.Modules.pushforward g).obj N).presheaf.map (homOfLE le_top).op t) :
    ∃ w : ι → Γ(M,⊤), combine q a b ⊤ d w = t := by
  let P := (Scheme.Modules.pushforward g).obj N
  have cmp (k : ι) (hk : k ∈ d) :
      TopCat.Presheaf.IsCompatible M.presheaf U (fun i => v i k) := by
    intro i j
    let l := Opens.infLELeft (U i) (U j)
    let r := Opens.infLERight (U i) (U j)
    apply unique q a (h i j) (e i j) (d := d)
      (v := fun n => M.presheaf.map l.op (v i n))
      (w := fun n => M.presheaf.map r.op (v j n)) _ k hk
    rw [← combine_map,← combine_map,hv,hv,← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp]
    rfl
  have ex (k : ι) : ∃ w : Γ(M,⊤), k ∈ d →
      ∀ i, M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op w = v i k := by
    by_cases hk : k ∈ d
    · obtain ⟨w,hw,_⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_,M.isSheaf⟩ U ⊤
        (fun _ => homOfLE le_top) cover _ (cmp k hk)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun hmem => (hk hmem).elim⟩
  choose w hw using ex
  refine ⟨w,?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_,P.isSheaf⟩ U ⊤ (fun _ => homOfLE le_top) cover
  intro i
  change P.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op _ = P.presheaf.map _ _
  rw [combine_map,← hv]
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg (fun z : Γ(M,U i) =>
    coeff q (g ⁻¹ᵁ U i) (b k) • app a (U i) z) (hw k hk i)

theorem global_expansion [Fintype I] (cover : ⊤ ≤ iSup U)
    (h : ∀ i, Frame a (U i)) (h' : ∀ i j, Frame a (U i ⊓ U j))
    (e : ∀ i, RingExpansion (g.app (U i)) (fun k => coeff q (g ⁻¹ᵁ U i) (b k)))
    (e' : ∀ i j, RingExpansion (g.app (U i ⊓ U j))
      (fun k => coeff q (g ⁻¹ᵁ (U i ⊓ U j)) (b k)))
    (t : Γ(N,⊤)) : ∃ (d : Finset ι) (w : ι → Γ(M,⊤)), combine q a b ⊤ d w = t := by
  let P := (Scheme.Modules.pushforward g).obj N
  choose D v hv using fun i => expand q a (h i) (e i)
    (P.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op t)
  let d := Finset.univ.biUnion D
  let u : ∀ i, ι → Γ(M,U i) := fun i k => if k ∈ D i then v i k else 0
  refine ⟨d,glue q a U b cover h' e' t d u ?_⟩
  intro i
  rw [← hv]
  have hs : D i ⊆ d := fun _ hk => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩
  unfold combine
  rw [← Finset.sum_subset hs (f := fun k =>
    coeff q (g ⁻¹ᵁ U i) (b k) • (app a (U i) (u i k) : Γ(N,g ⁻¹ᵁ U i)))
      (fun k _ hk => by simp [u,hk])]
  exact Finset.sum_congr rfl fun k hk => by simp [u,hk]

variable {k K : Type} [Field k] [Field K]

/-- Scalar extension on H⁰ for line bundles trivialized on a finite
affine cover. The morphism a takes each chosen frame to a frame.
No generation by global sections is assumed. -/
theorem span [Fintype I] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {f : sp K ⟶ sp k} {p : X ⟶ sp k} {q : Y ⟶ sp K}
    (H : IsPullback g q p f) (cover : ⊤ ≤ iSup U) (aff : ∀ i, IsAffineOpen (U i))
    (frame : ∀ i V, V ≤ U i → IsAffineOpen V → Frame a V) :
    letI := globals q N
    Submodule.span K (Set.range (pull a)) = ⊤ := by
  let _ := globals q N
  obtain ⟨ι,b,hb⟩ := affine_scalars H (spec_isField k)
  apply eq_top_iff.mpr
  intro t _
  obtain ⟨d,w,rfl⟩ := global_expansion q a U b cover
    (fun i => frame i _ le_rfl (aff i))
    (fun i j => frame i _ inf_le_left ((aff i).inf (aff j)))
    (fun i => hb _ (aff i)) (fun i j => hb _ ((aff i).inf (aff j))) t
  apply Submodule.sum_mem
  intro i _
  obtain ⟨r,hr⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2 (b i)
  have he : coeff q (g ⁻¹ᵁ ⊤) (b i) • (app a ⊤ (w i) : Γ(N,g ⁻¹ᵁ ⊤)) =
      (r : K) • pull a (w i) := by
    rw [← hr]
    have hc : coeff q (g ⁻¹ᵁ ⊤) = q.app ⊤ := q.appLE_eq_app
    rw [hc]
    rfl
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w i,rfl⟩)

end
end MSPN.BaseSections

import MSPN.BaseFrames
import MSPN.BaseSections

/-!
# Global sections of a line bundle under field extension

Use the canonical unit to pull back global sections. The finite affine
cover and its compatible frames are obtained from quasi-compactness,
affine diagonal and the line-bundle condition.
-/
namespace MSPN.BaseSections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta TopologicalSpace SheafOfModules
open scoped Classical
noncomputable section

variable {X Y : Scheme.{0}} {M : X.Modules}
variable {k K : Type} [Field k] [Field K] {f : sp K ⟶ sp k}
    {p : X ⟶ sp k} {q : Y ⟶ sp K} {g : Y ⟶ X}

theorem span_pull [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (H : IsPullback g q p f) (h : IsLine M) :
    letI := globals q ((Scheme.Modules.pullback g).obj M)
    Submodule.span K (Set.range (pull (pullArrow g M))) = ⊤ := by
  have he (x : X) : ∃ A : X.Opens, x ∈ A ∧ IsAffineOpen A ∧
      Nonempty (unit (X.ringCatSheaf.over A) ≅ over M A) := by
    obtain ⟨U,hx,⟨e⟩⟩ := h x
    obtain ⟨_,⟨A,ha,rfl⟩,hxA,hAU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
    exact ⟨A,hxA,ha,smaller e.symm (homOfLE hAU)⟩
  choose A hx ha he using he
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set X))
    (fun x => (A x).2) (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have hc : ⊤ ≤ iSup (fun i : s => A i.val) := by
    intro x _
    obtain ⟨y,hy,hm⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hm⟩
  refine span (pullArrow g M) _ H hc (fun i => ha i.val) ?_
  intro i V hj _
  exact pullFrame g (smaller (he i.val).some (homOfLE hj)).some

theorem pull_smul_global {N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N) (H : IsPullback g q p f) :
    letI := globals p M
    letI := globals q N
    ∀ (r : k) (s : Γ(M,⊤)), ∃ z : K, pull a (r • s) = z • pull a s := by
  let _ := globals p M
  let _ := globals q N
  intro r s
  let w := (Scheme.ΓSpecIso (.of k)).inv r
  obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2
    (f.appTop w)
  refine ⟨z,?_⟩
  have he : p.appTop ≫ g.appTop = f.appTop ≫ q.appTop := by
    rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,H.w]
  change app a ⊤ (p.appTop w • s) =
    q.appTop ((Scheme.ΓSpecIso (.of K)).inv z) • pull a s
  rw [pull_smul,hz]
  exact congrArg (fun c : Γ(Y,⊤) => c • (pull a s : Γ(N,⊤)))
    (ConcreteCategory.congr_hom he w)

/-- The original indexing set can be retained for any spanning family,
including a basis over the ground field. -/
theorem span_pull_family [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (H : IsPullback g q p f) (h : IsLine M) {α : Type} (v : α → Γ(M,⊤)) :
    letI := globals p M
    letI := globals q ((Scheme.Modules.pullback g).obj M)
    Submodule.span k (Set.range v) = ⊤ →
    Submodule.span K (Set.range (pull (pullArrow g M) ∘ v)) = ⊤ := by
  let _ := globals p M
  let _ := globals q ((Scheme.Modules.pullback g).obj M)
  intro hv
  let a := pullArrow g M
  rw [eq_top_iff,← span_pull H h]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  have hs : s ∈ Submodule.span k (Set.range v) := by rw [hv]; exact Submodule.mem_top
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero =>
    have he : pull a 0 = 0 := map_zero (app a ⊤).hom
    rw [he]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have he : pull a (x+y) = pull a x + pull a y := map_add (app a ⊤).hom x y
    rw [he]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    obtain ⟨z,hz⟩ := pull_smul_global a H r x
    rw [hz]
    exact Submodule.smul_mem _ z hx

end
end MSPN.BaseSections

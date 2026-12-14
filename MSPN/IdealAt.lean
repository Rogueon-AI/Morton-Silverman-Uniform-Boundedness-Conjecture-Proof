import MSPN.CartierCuts

/-!
# From the ideal sheaf of a divisor to its twisted restriction sequence

The ideal of the closed immersion on each stalk is computed from the
affine equations used in the definition of `idealAt`.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
noncomputable section

variable {X : Scheme.{0}} (D : X.IdealSheafData)

theorem germ_mem_idealAt (U : X.affineOpens) (x : X) (hx : x ∈ U.1)
    (s : Γ(X,U)) (hs : D.subschemeι.app U s = 0) :
    X.presheaf.germ U x hx s ∈ idealAt D x := by
  have h : s ∈ D.ideal U := by rw [← D.ker_subschemeι_app]; exact hs
  have hle : (D.ideal U).map (X.presheaf.germ U x hx).hom ≤ idealAt D x := by
    unfold idealAt
    apply le_iSup_of_le U
    apply le_iSup_of_le hx
    exact le_rfl
  exact hle (Ideal.mem_map_of_mem _ h)

theorem idealAt_image (z : D.subscheme) :
    idealAt D (D.subschemeι z) = RingHom.ker (D.subschemeι.stalkMap z).hom := by
  let i := D.subschemeι
  apply le_antisymm
  · apply iSup₂_le
    intro U hx
    apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    rw [← D.ker_subschemeι_app] at hs
    change i.app U s = 0 at hs
    change i.stalkMap z (X.presheaf.germ U (i z) hx s) = 0
    rw [i.germ_stalkMap_apply,hs,map_zero]
  · intro r hr
    obtain ⟨U,hx,s,rfl⟩ := X.presheaf.exists_germ_eq r
    change i.stalkMap z (X.presheaf.germ U (i z) hx s) = 0 at hr
    rw [i.germ_stalkMap_apply] at hr
    obtain ⟨W,hw,k,l,h⟩ := D.subscheme.presheaf.germ_eq z
      (show z ∈ i ⁻¹ᵁ U from hx) (show z ∈ i ⁻¹ᵁ U from hx) (i.app U s) 0
      (by rw [map_zero]; exact hr)
    rw [map_zero] at h
    let V : X.Opens := ⟨(i '' (W : Set D.subscheme)ᶜ)ᶜ,
      (i.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
    have hv : i z ∈ V := by
      rintro ⟨y,hy,he⟩
      exact hy (i.isClosedEmbedding.injective he ▸ hw)
    obtain ⟨_,⟨A,ha,rfl⟩,hz,hA : A ≤ U ⊓ V⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show i z ∈ U ⊓ V from ⟨hx,hv⟩) (U ⊓ V).2
    have hW : i ⁻¹ᵁ A ≤ W := by
      intro y hy
      by_contra hn
      exact (hA hy).2 ⟨y,hn,rfl⟩
    let j : A ⟶ U := homOfLE (hA.trans inf_le_left)
    rw [← X.presheaf.germ_res_apply j (i z) hz s]
    apply germ_mem_idealAt D ⟨A,ha⟩
    change i.app A (X.presheaf.map j.op s) = 0
    rw [← ConcreteCategory.comp_apply,i.naturality]
    have eq : ((Opens.map i.base).map j.op.unop).op = k.op ≫ (homOfLE hW).op :=
      Subsingleton.elim _ _
    rw [eq,Functor.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,h,map_zero]

theorem idealAt_top_iff (x : X) : idealAt D x = ⊤ ↔ x ∉ (D.support : Set X) := by
  rw [← D.range_subschemeι]
  constructor
  · rintro h ⟨z,rfl⟩
    rw [idealAt_image] at h
    exact RingHom.ker_ne_top _ h
  · intro h
    obtain ⟨_,⟨A,ha,rfl⟩,hx,hA⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open h
        D.subschemeι.isClosedEmbedding.isClosed_range.isOpen_compl
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← map_one (X.presheaf.germ A x hx).hom]
    apply germ_mem_idealAt D ⟨A,ha⟩
    apply TopCat.Presheaf.section_ext D.subscheme.sheaf (D.subschemeι ⁻¹ᵁ A)
    intro z hz
    exact False.elim (hA hz ⟨z,rfl⟩)

/-- The section and the compatible frames from the Vojta library's
definition of the line of a divisor. -/
structure CartierEquation (L : X.Modules) where
  s : Γ(L,⊤)
  e : StalkCoordinates L
  equation : ∀ x : X, idealAt D x = Ideal.span {e x (germ L s x trivial)}
  regular : ∀ x : X, e x (germ L s x trivial) ∈ (O x)⁰

variable {D} {L M N : X.Modules}

theorem equation_of_lineOf (h : LineOf D L) : Nonempty (CartierEquation D L) := by
  obtain ⟨s,hs⟩ := h.2
  choose e he using hs
  exact ⟨⟨s,e,fun x => (he x).1,fun x => (he x).2⟩⟩

def CartierEquation.toRestriction (E : CartierEquation D L)
    {P : D.subscheme.Modules} {g : N ⟶ (Scheme.Modules.pushforward D.subschemeι).obj P}
    (f : M ⟶ N) (u : StalkCoordinates M) (v : StalkCoordinates N) (w : StalkCoordinates P)
    (hm : ∀ x, v x (stalkArrow f x ((u x).symm 1)) = E.e x (germ L E.s x trivial))
    (hr : ∀ z, w z (atImage D.subschemeι P z
      (stalkArrow g (D.subschemeι z) ((v (D.subschemeι z)).symm 1))) = 1) :
    CartierRestriction D.subschemeι P M N g where
  f := f
  u := u
  v := v
  w := w
  a x := E.e x (germ L E.s x trivial)
  regular := E.regular
  off x hx := by
    rw [← Ideal.span_singleton_eq_top,← E.equation,idealAt_top_iff,← D.range_subschemeι]
    exact hx
  on z := by rw [← E.equation,idealAt_image]
  mul := hm
  res := hr

end
end MSPN.SheafCuts

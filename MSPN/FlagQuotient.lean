import MSPN.CartierFlag

/-!
# Successive quotients on the original scheme

A quotient is recorded by its projection and its kernel in line coordinates.
Descent and uniqueness use the abelian category of modules, so no scheme
structure on intermediate intersections is needed.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section

variable {X : Scheme.{0}} {L M N P : X.Modules}

theorem arrow_comp (f : M ⟶ N) (g : N ⟶ P) (x : X) (s : stalk M x) :
    stalkArrow (f ≫ g) x s = stalkArrow g x (stalkArrow f x s) := by
  obtain ⟨U,hx,v,rfl⟩ := M.presheaf.exists_germ_eq s
  rw [stalkArrow_germ,stalkArrow_germ,stalkArrow_germ]
  rfl

theorem arrow_zero (x : X) (s : stalk M x) :
    stalkArrow (0 : M ⟶ N) x s = 0 := by
  obtain ⟨U,hx,v,rfl⟩ := M.presheaf.exists_germ_eq s
  rw [stalkArrow_germ]
  exact map_zero _

theorem arrow_id (x : X) (s : stalk M x) : stalkArrow (𝟙 M) x s = s := by
  obtain ⟨U,hx,v,rfl⟩ := M.presheaf.exists_germ_eq s
  rw [stalkArrow_germ]
  rfl

attribute [local instance] underlying_preservesFiniteColimits

theorem onto_of_epi (f : M ⟶ N) [Epi f] (x : X) :
    Function.Surjective (stalkArrow f x) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr
      (inferInstance : Epi ((underlying X).map f))) x

theorem epi_of_onto (f : M ⟶ N) (h : ∀ x, Function.Surjective (stalkArrow f x)) :
    Epi f := by
  apply Functor.epi_of_epi_map (underlying X)
  exact (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    ((TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr h)

theorem through_epi (f : M ⟶ N) [Epi f] (g : M ⟶ P)
    (h : ∀ x (s : stalk M x), stalkArrow f x s = 0 → stalkArrow g x s = 0) :
    ∃ a : N ⟶ P, f ≫ a = g := by
  have hz : kernel.ι f ≫ g = 0 := by
    apply hom_zero_of_stalks
    intro x
    ext t
    rw [arrow_comp]
    apply h
    rw [← arrow_comp,kernel.condition,arrow_zero]
  exact ⟨Abelian.epiDesc f g hz,Abelian.comp_epiDesc f g hz⟩

/-- A line modulo a family of stalk ideals. The family need not be
represented by a previously constructed subscheme. -/
structure LocalQuotient (u : StalkCoordinates M) (I : ∀ x : X, Ideal (O x)) where
  obj : X.Modules
  π : M ⟶ obj
  epi : Epi π
  kill : ∀ x (s : stalk M x), stalkArrow π x s = 0 ↔ u x s ∈ I x

attribute [instance] LocalQuotient.epi

namespace LocalQuotient
variable {u : StalkCoordinates M} {v : StalkCoordinates N}
    {I : ∀ x : X, Ideal (O x)}

def start (u : StalkCoordinates M) : LocalQuotient u (fun _ => ⊥) where
  obj := M
  π := 𝟙 M
  epi := inferInstance
  kill x s := by rw [arrow_id,Ideal.mem_bot,map_eq_zero_iff _ (u x).injective]

theorem identify (A B : LocalQuotient u I) :
    ∃ e : A.obj ≅ B.obj, A.π ≫ e.hom = B.π := by
  obtain ⟨a,ha⟩ := through_epi A.π B.π (fun x s h => (B.kill x s).mpr ((A.kill x s).mp h))
  obtain ⟨b,hb⟩ := through_epi B.π A.π (fun x s h => (A.kill x s).mpr ((B.kill x s).mp h))
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · apply (cancel_epi A.π).mp
    rw [← Category.assoc,ha,hb,Category.comp_id]
  · apply (cancel_epi B.π).mp
    rw [← Category.assoc,hb,ha,Category.comp_id]

/-- Cancellation in the quotient, including the unit-ideal case off the cut. -/
def RegularMod {R : Type} [CommRing R] (J : Ideal R) (a : R) : Prop :=
  ∀ r, r * a ∈ J → r ∈ J

def enlarge (I : ∀ x : X, Ideal (O x)) (a : ∀ x : X, O x) (x : X) : Ideal (O x) :=
  I x ⊔ Ideal.span {a x}

theorem step (A : LocalQuotient u I) (B : LocalQuotient v I)
    (f : M ⟶ N) (a : ∀ x : X, O x)
    (hf : ∀ x (s : stalk M x), v x (stalkArrow f x s) = u x s * a x) :
    ∃ (C : LocalQuotient v (enlarge I a)) (r : B.obj ⟶ C.obj), B.π ≫ r = C.π ∧
      ((∀ x, RegularMod (I x) (a x)) → Row A.obj r) := by
  obtain ⟨d,hd⟩ := through_epi A.π (f ≫ B.π) (by
    intro x s h
    rw [arrow_comp,B.kill,hf]
    exact Ideal.mul_mem_right _ _ ((A.kill x s).mp h))
  have comm (x : X) (s : stalk M x) :
      stalkArrow d x (stalkArrow A.π x s) = stalkArrow B.π x (stalkArrow f x s) := by
    rw [← arrow_comp,hd,arrow_comp]
  have ex := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk d _ (cokernel.condition d)) (cokernelIsCokernel d)
  have he (x : X) : Function.Exact (stalkArrow d x) (stalkArrow (cokernel.π d) x) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp (ex.map (underlying X)) x)
  have kill (x : X) (s : stalk N x) :
      stalkArrow (B.π ≫ cokernel.π d) x s = 0 ↔ v x s ∈ enlarge I a x := by
    rw [arrow_comp,he,enlarge,Submodule.mem_sup]
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨z,rfl⟩ := onto_of_epi A.π x w
      rw [comm] at hw
      refine ⟨v x (s - stalkArrow f x z), (B.kill _ _).mp ?_,
        v x (stalkArrow f x z), Ideal.mem_span_singleton'.mpr ⟨u x z,(hf x z).symm⟩,?_⟩
      · rw [map_sub,hw,sub_self]
      · rw [map_sub,sub_add_cancel]
    · rintro ⟨y,hy,w,hw,h⟩
      obtain ⟨t,ht⟩ := Ideal.mem_span_singleton'.mp hw
      let z := (u x).symm t
      have hk : stalkArrow B.π x (s - stalkArrow f x z) = 0 := by
        unfold z
        rw [B.kill,map_sub,hf,LinearEquiv.apply_symm_apply,ht,← h,add_sub_cancel_right]
        exact hy
      rw [map_sub,sub_eq_zero] at hk
      exact ⟨stalkArrow A.π x z,(comm x z).trans hk.symm⟩
  refine ⟨⟨cokernel d,B.π ≫ cokernel.π d,inferInstance,kill⟩,cokernel.π d,rfl,?_⟩
  intro hr
  have hm : Mono d := by
    apply Functor.mono_of_mono_map (underlying X)
    apply (TopCat.Presheaf.mono_iff_stalk_mono _).mpr
    intro x
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    change Function.Injective (stalkArrow d x)
    apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    obtain ⟨z,rfl⟩ := onto_of_epi A.π x s
    rw [comm,B.kill,hf] at hs
    exact (A.kill x z).mpr (hr x _ hs)
  exact ⟨d,cokernel.condition d,ShortComplex.ShortExact.mk' ex hm inferInstance⟩

end LocalQuotient
end
end MSPN.SheafCuts

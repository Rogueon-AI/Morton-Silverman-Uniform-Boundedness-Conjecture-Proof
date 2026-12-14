import MSPN.SectionCut
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Restricting by quotient, without specifying the target sheaf

The multiplication map alone determines the ambient restriction as a
cokernel. Its stalk at x is the quotient of the local ring by the
divisor ideal, with the canonical quotient map in coordinates.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
noncomputable section

variable {X : Scheme.{0}} {M N : X.Modules}
variable {D : X.IdealSheafData} {f : M ⟶ N}

/-- The local equation of the cut is the multiplier on a rank-one stalk. -/
structure CartierTwist (D : X.IdealSheafData) (f : M ⟶ N) where
  u : StalkCoordinates M
  v : StalkCoordinates N
  equation : ∀ x, idealAt D x = Ideal.span {v x (stalkArrow f x ((u x).symm 1))}
  regular : ∀ x, v x (stalkArrow f x ((u x).symm 1)) ∈ (O x)⁰

def CartierTwist.ofEffective (h : IsEffectiveCartier D)
    (u : StalkCoordinates M) (v : StalkCoordinates N)
    (hm : ∀ x, idealAt D x = Ideal.span {v x (stalkArrow f x ((u x).symm 1))}) :
    CartierTwist D f :=
  ⟨u,v,hm,fun x => effective_regular h x (hm x)⟩

def CartierEquation.twist (E : CartierEquation D N) :
    CartierTwist D (sectionArrow E.s) where
  u := structureFrame X
  v := E.e
  equation x := by rw [sectionArrow_germ,E.equation]
  regular x := by rw [sectionArrow_germ]; exact E.regular x

namespace CartierTwist

variable (T : CartierTwist D f)

theorem mul_apply (x : X) (t : stalk M x) :
    T.v x (stalkArrow f x t) =
      T.u x t * T.v x (stalkArrow f x ((T.u x).symm 1)) := by
  have h : T.u x t • (T.u x).symm 1 = t := by
    apply (T.u x).injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  calc
    _ = T.v x (stalkArrow f x (T.u x t • (T.u x).symm 1)) := by rw [h]
    _ = _ := by rw [stalkArrow_smul,map_smul,smul_eq_mul]

include T in
theorem mono : Mono f := by
  apply Functor.mono_of_mono_map (underlying X)
  apply (TopCat.Presheaf.mono_iff_stalk_mono _).mpr
  intro x
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  change Function.Injective (stalkArrow f x)
  intro s t h
  apply (T.u x).injective
  apply (mul_cancel_right_mem_nonZeroDivisors (T.regular x)).mp
  rw [← T.mul_apply,← T.mul_apply]
  exact congrArg (T.v x) h

include T in
theorem shortExact : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f))
    T.mono (inferInstanceAs (Epi (cokernel.π f)))

include T in
theorem row : Row M (cokernel.π f) := ⟨f,cokernel.condition f,T.shortExact⟩

attribute [local instance] underlying_preservesFiniteColimits

/-- The canonical cokernel gives precisely the expected local quotient
including the formula for restricting a germ. -/
theorem quotient_stalk (x : X) :
    ∃ e : (O x ⧸ idealAt D x) ≃ₗ[O x] stalk (cokernel f) x, ∀ t : stalk N x,
      e (Ideal.Quotient.mk _ (T.v x t)) = stalkArrow (cokernel.π f) x t := by
  have hs := T.shortExact.map_of_exact (underlying X)
  have he : Function.Exact (stalkArrow f x) (stalkArrow (cokernel.π f) x) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp hs.exact x)
  have hsurj : Function.Surjective (stalkArrow (cokernel.π f) x) :=
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr hs.epi_g) x
  let q : O x →ₗ[O x] stalk (cokernel f) x := {
    toFun := fun r => stalkArrow (cokernel.π f) x ((T.v x).symm r)
    map_add' := by intros; rw [map_add,map_add]
    map_smul' := by intros; rw [map_smul,stalkArrow_smul]; rfl }
  have hk : idealAt D x = LinearMap.ker q := by
    ext r
    rw [T.equation,Ideal.mem_span_singleton',LinearMap.mem_ker]
    change _ ↔ stalkArrow (cokernel.π f) x ((T.v x).symm r) = 0
    rw [he]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨(T.u x).symm a, (T.v x).injective ?_⟩
      rw [T.mul_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,ha]
    · rintro ⟨s,hs⟩
      refine ⟨T.u x s,?_⟩
      rw [← T.mul_apply,hs,LinearEquiv.apply_symm_apply]
  have hq : Function.Surjective q := hsurj.comp (T.v x).symm.surjective
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq),?_⟩
  intro t
  change q ((T.v x) t) = _
  exact congrArg (fun s => stalkArrow (cokernel.π f) x s) ((T.v x).symm_apply_apply t)

end CartierTwist

/-- A line of a divisor has its canonical twisted restriction sequence,
with a local description at every point. -/
theorem restriction_of_lineOf (h : LineOf D N) :
    ∃ s : Γ(N,⊤), Row (structureLine X) (cokernel.π (sectionArrow s)) ∧
      ∀ x, Nonempty ((O x ⧸ idealAt D x) ≃ₗ[O x] stalk (cokernel (sectionArrow s)) x) := by
  obtain ⟨E⟩ := equation_of_lineOf h
  exact ⟨E.s,E.twist.row,fun x => ⟨(E.twist.quotient_stalk x).choose⟩⟩

end
end MSPN.SheafCuts

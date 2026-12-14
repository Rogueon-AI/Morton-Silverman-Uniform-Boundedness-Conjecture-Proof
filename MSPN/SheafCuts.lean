import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import OAI.NumberTheory.Vojta.Statements

/-!
# Cohomology of a sequence of hyperplane cuts on a scheme

All sheaves live on a single ambient scheme. The sheaves on the cuts are
understood via their pushforwards. The short exact sequences are sequences
of modules over the structure sheaf. Cohomology is that of the underlying
abelian sheaves, and the conclusion concerns the actual global sections.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
noncomputable section

namespace SheafCuts

private theorem preserves_after_reflector
    {C D E : Type*} [Category C] [Category D] [Category E]
    (L : C ⥤ D) (R : D ⥤ C) (adj : L ⊣ R) [IsIso adj.counit] (F : D ⥤ E)
    [HasFiniteColimits C] [PreservesFiniteColimits L] [PreservesFiniteColimits (L ⋙ F)] :
    PreservesFiniteColimits F where
  preservesFiniteColimits J _ _ := by
    constructor
    intro K
    have h : PreservesColimit ((K ⋙ R) ⋙ L) F :=
      preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves L (colimit.isColimit (K ⋙ R)))
        (isColimitOfPreserves (L ⋙ F) (colimit.isColimit (K ⋙ R)))
    exact preservesColimit_of_iso_diagram F
      ((Functor.associator K R L) ≪≫ Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫
        Functor.rightUnitor K)

variable {X : Scheme.{0}}

/-- The additive sheaf on the Zariski site underlying an O_X-module. -/
def underlying (X : Scheme.{0}) :
    X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  SheafOfModules.toSheaf X.ringCatSheaf

theorem underlying_preservesFiniteColimits (X : Scheme.{0}) :
    PreservesFiniteColimits (underlying X) := by
  let A := X.ringCatSheaf
  let L := PresheafOfModules.sheafification.{0} (𝟙 A.obj)
  let F := SheafOfModules.toSheaf.{0} A
  have h : PreservesFiniteColimits (L ⋙ F) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf.{0} (𝟙 A.obj)).symm
  exact preserves_after_reflector L _ (PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)) F

instance underlying_leftExact (X : Scheme.{0}) : PreservesFiniteLimits (underlying X) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{0} X.ringCatSheaf))

instance underlying_additive (X : Scheme.{0}) : (underlying X).Additive :=
  inferInstanceAs (SheafOfModules.toSheaf.{0} X.ringCatSheaf).Additive

attribute [local instance] underlying_preservesFiniteColimits

/-- Cohomology here is the derived category cohomology of the underlying
abelian sheaf on the Zariski site of the scheme. -/
local instance extSheaves (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives _

abbrev H (M : X.Modules) (i : ℕ) : Type :=
  Sheaf.H.{0} ((underlying X).obj M) i

/-- A restriction onto a cut has kernel given by the preceding twist. -/
def Row (M : X.Modules) {N P : X.Modules} (g : N ⟶ P) : Prop :=
  ∃ (f : M ⟶ N) (hz : f ≫ g = 0), (ShortComplex.mk f g hz).ShortExact

variable {M N P : X.Modules} {g : N ⟶ P}

theorem Row.vanish (h : Row M g) {i : ℕ} (hN : Subsingleton (H N i))
    (hM : Subsingleton (H M (i+1))) : Subsingleton (H P i) := by
  obtain ⟨f,hz,hs⟩ := h
  have he := hs.map_of_exact (underlying X)
  constructor
  intro x y
  obtain ⟨x',rfl⟩ := Sheaf.H.longSequence_exact₃.{0} he x rfl (hM.elim _ _)
  obtain ⟨y',rfl⟩ := Sheaf.H.longSequence_exact₃.{0} he y rfl (hM.elim _ _)
  exact congrArg _ (hN.elim x' y')

theorem Row.surjective (h : Row M g) (hM : Subsingleton (H M 1)) :
    Function.Surjective (g.app ⊤) := by
  obtain ⟨f,hz,hs⟩ := h
  have he := hs.map_of_exact (underlying X)
  intro x
  exact Sheaf.H.longSequence_equiv₀_exact₃.{0} he
    (isTerminalTop (α := X.Opens)) x (hM.elim _ _)

/-- The sheaf F k j is the pushforward from the kth cut with twist
b+1-j. Only entries with k+j ≤ b and restriction arrows in that
triangle are used. -/
structure Flag (X : Scheme.{0}) (b : ℕ) where
  F : ℕ → ℕ → X.Modules
  res : ∀ k j, F k j ⟶ F (k+1) j
  row : ∀ k j, k + j < b → Row (F k (j+1)) (res k j)

namespace Flag

variable {b : ℕ} (S : Flag X b)

/-- The argument only needs the b diagonal vanishings, one in each
positive cohomological degree up to the dimension of the base. -/
def Vanishing : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ b → Subsingleton (H (S.F 0 j) j)

theorem vanish (hv : S.Vanishing) {k j : ℕ} (hj : 0 < j) (hk : k+j ≤ b) :
    Subsingleton (H (S.F k j) j) := by
  induction k generalizing j with
  | zero => exact hv j hj (by omega)
  | succ k ih =>
    exact (S.row k j (by omega)).vanish
      (ih hj (by omega)) (ih (Nat.succ_pos _) (by omega))

/-- The composite restriction is itself a morphism of sheaves of modules. -/
def restriction : ∀ k, S.F 0 0 ⟶ S.F k 0
  | 0 => 𝟙 _
  | k+1 => restriction k ≫ S.res k 0

/-- Restriction on sections over the entire ambient scheme is surjective
all along the flag, up to and including the last cut. -/
theorem surjective (hv : S.Vanishing) {k : ℕ} (hk : k ≤ b) :
    Function.Surjective ((S.restriction k).app ⊤) := by
  induction k with
  | zero => exact fun x => ⟨x,rfl⟩
  | succ k ih =>
    have h := (S.row k 0 (by omega)).surjective (S.vanish hv (by omega) (by omega))
    exact h.comp (ih (by omega))

open OAI.NumberTheory.Vojta Module

/-- Select a full-rank family of section restrictions from an original
list. In the scalar-extended situation the list may consist of sections
defined over the smaller field. No change to the chosen sections is made. -/
theorem basis_matrix (hv : S.Vanishing) {K α ι : Type} [Field K] [Fintype ι]
    (p : X ⟶ sp K) :
    letI := globals p (S.F 0 0)
    letI := globals p (S.F b 0)
    ∀ v : α → Γ(S.F 0 0, ⊤), Submodule.span K (Set.range v) = ⊤ →
      ∀ π : Γ(S.F b 0, ⊤) →ₗ[K] (ι → K), Function.Surjective π →
        ∃ f : ι → α, (Matrix.of (fun i => π ((S.restriction b).app ⊤ (v (f i))))).det ≠ 0 := by
  let _ := globals p (S.F 0 0)
  let _ := globals p (S.F b 0)
  intro v h π hp
  let ρ := p.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let r : Γ(S.F 0 0, ⊤) →ₗ[K] Γ(S.F b 0, ⊤) := {
    toFun := (S.restriction b).app ⊤
    map_add' := fun x y => map_add _ x y
    map_smul' := fun c x => (S.restriction b).app_smul (ρ c) x }
  let g := π.comp r
  have hg : Function.Surjective g := hp.comp (S.surjective hv le_rfl)
  have htop : Submodule.span K (Set.range (g ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, h, Submodule.map_top,
      LinearMap.range_eq_top.mpr hg]
  have hr := Submodule.exists_fun_fin_finrank_span_eq K (Set.range (g ∘ v))
  rw [htop,finrank_top,finrank_pi] at hr
  obtain ⟨u,hu,_,hi⟩ := hr
  choose w hw using hu
  let e := Fintype.equivFin ι
  refine ⟨w ∘ e,?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  have he : (fun i => π ((S.restriction b).app ⊤ (v ((w ∘ e) i)))) = u ∘ e :=
    funext fun i => hw (e i)
  rw [he]
  exact hi.comp e e.injective

end Flag

end SheafCuts

end
end MSPN

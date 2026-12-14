import KVAdapter
import MSPN.CartierCuts
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic
import StacksFrontier.Homology.Injectives.DerivedCategory.Existence

/-! The vanishing statement is an explicit premise. This module defines local
versions of the relevant MMP declarations and cannot be imported alongside MMP. -/

/-! ## PinnedDivisors -/
section
/- Excerpts from AxiomMath/Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb
and AxiomMath/MMP 53e5ba1a99cff54a19cae10b910942ef991710e2, Apache 2.0.
Selected and adapted for this conditional proof.
This module replaces the large import for the local check only. -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Order Topology Opposite
open scoped WithZero
universe u v
namespace AlgebraicGeometry
variable {X S : Scheme.{u}}

-- Projective.lean 108-110
def IsProjectiveMorphism (f : X ⟶ S) : Prop :=
  ∃ n : ℕ, ∃ i : X ⟶ projectiveSpaceOver n S,
    IsClosedImmersion i ∧ i ≫ (projectiveSpaceOver n S ↘ S) = f

-- Projective.lean 83-86
class IsProjectiveVariety (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop extends IsVariety k f where
  /-- The structure morphism of a projective variety is H-projective. -/
  isProjective : IsProjectiveMorphism f

-- Normal.lean 85-92
class IsNormal (X : Scheme.{u}) : Prop where
  /-- Every local ring of a normal scheme is a domain. -/
  stalk_isDomain (x : X) : IsDomain (X.presheaf.stalk x)
  /-- Every local ring of a normal scheme is normal. -/
  stalk_normal (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x)

attribute [instance] IsNormal.stalk_isDomain
-- Normal.lean 193-194
instance isReduced_of_isNormal (X : Scheme.{u}) [IsNormal X] : IsReduced X :=
  isReduced_of_isReduced_stalk X

namespace IdealSheafData

-- Basic.lean 63-66
noncomputable def stalk {X : Scheme.{u}} (I : X.IdealSheafData) (s : X) :
    Ideal (X.presheaf.stalk s) :=
  ⨆ (U : X.affineOpens) (hs : s ∈ U.val),
    (I.ideal U).map (X.presheaf.germ U.val s hs).hom

end IdealSheafData
end AlgebraicGeometry
namespace Stacks.Chow
variable {X : Scheme.{u}}

-- IntegralComponent.lean 187-189
def genericPointOf (W : X.IdealSheafData) (hW : IsIntegral W.subscheme) : X :=
  letI := hW
  W.subschemeι.base (genericPoint W.subscheme)
-- IntegralComponent.lean 192-203
theorem support_eq_closure_genericPointOf (W : X.IdealSheafData)
    (hW : IsIntegral W.subscheme) :
    (W.support : Set X) = closure {genericPointOf W hW} := by
  let _ := hW
  have hrange : Set.range W.subschemeι.base = (W.support : Set X) := W.range_subschemeι
  refine subset_antisymm ?_ (closure_minimal ?_ W.support.isClosed)
  · rw [← hrange, ← Set.image_univ, ← genericPoint_spec W.subscheme]
    refine (image_closure_subset_closure_image W.subschemeι.continuous).trans ?_
    rw [Set.image_singleton]
    exact subset_rfl
  · rw [Set.singleton_subset_iff, ← hrange]
    exact ⟨_, rfl⟩

end Stacks.Chow
namespace AlgebraicGeometry
variable {X : Scheme.{u}}
namespace PrimeDivisor

-- GenericPoint.lean 82-84
theorem support_eq_closure (Z : PrimeDivisor X) :
    Z.support = closure ({Z.genericPoint} : Set X) :=
  Stacks.Chow.support_eq_closure_genericPointOf Z.idealSheaf Z.integral
-- GenericPoint.lean 100-101
theorem coheight_genericPoint (Z : PrimeDivisor X) : coheight Z.genericPoint = 1 :=
  (coheight_eq_codimension_closureSingleton _).trans Z.codimension_closureSingleton_genericPoint

end PrimeDivisor
end AlgebraicGeometry

namespace MMP.Mori
section

-- Basic.lean 105-105
variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
-- Basic.lean 123-123
abbrev IsProjectiveVariety : Prop := AlgebraicGeometry.IsProjectiveVariety k f

end

-- Basic.lean 153-160
abbrev PrimeDivisor (X : Scheme.{u}) : Type u := AlgebraicGeometry.PrimeDivisor X

namespace PrimeDivisor

variable {X : Scheme.{u}} (D : PrimeDivisor X)

/-- The generic point `η_D` of a prime divisor `D`, as a point of `X`. -/
abbrev genericPoint : X := AlgebraicGeometry.PrimeDivisor.genericPoint D
-- Basic.lean 164-164
abbrev localRing : CommRingCat.{u} := X.presheaf.stalk D.genericPoint

end PrimeDivisor

-- Basic.lean 178-178
abbrev DivisorWithCoeffs (R : Type*) [Zero R] (X : Scheme.{u}) := PrimeDivisor X →₀ R
-- Basic.lean 183-183
abbrev Divisor (X : Scheme.{u}) := DivisorWithCoeffs ℤ X
-- Basic.lean 188-188
abbrev QDivisor (X : Scheme.{u}) := DivisorWithCoeffs ℚ X

-- Basic.lean 195-195
namespace DivisorWithCoeffs
-- Basic.lean 197-197
variable {R S T : Type*} {X : Scheme.{u}}
-- Basic.lean 199-199
section Zero
-- Basic.lean 201-201
variable [Zero R]
-- Basic.lean 206-206
def coeff (D : DivisorWithCoeffs R X) (E : PrimeDivisor X) : R := D E
-- Basic.lean 288-290
def mapCoeffs [Zero S] (f : R → S) (hf : f 0 = 0) (D : DivisorWithCoeffs R X) :
    DivisorWithCoeffs S X :=
  Finsupp.mapRange f hf D
-- Basic.lean 319-319
end Zero
-- Basic.lean 321-321
section AddMonoid
-- Basic.lean 323-323
variable [AddCommMonoid R]
-- Basic.lean 350-352
def mapCoeffsAddMonoidHom [AddCommMonoid S] (f : R →+ S) :
    DivisorWithCoeffs R X →+ DivisorWithCoeffs S X :=
  Finsupp.mapRange.addMonoidHom f
-- Basic.lean 359-359
end AddMonoid
-- Basic.lean 394-394
end DivisorWithCoeffs

section

-- Arithmetic.lean 105-105
variable {X : Scheme.{u}}
-- Arithmetic.lean 107-107
namespace DivisorWithCoeffs
-- Arithmetic.lean 159-159
variable {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
-- Arithmetic.lean 170-171
def roundUp (D : DivisorWithCoeffs R X) : Divisor X :=
  D.mapCoeffs Int.ceil Int.ceil_zero
-- Arithmetic.lean 176-177
def fract (D : DivisorWithCoeffs R X) : DivisorWithCoeffs R X :=
  D.mapCoeffs Int.fract Int.fract_zero

end DivisorWithCoeffs
end
open DivisorWithCoeffs
section

-- Basic.lean 415-415
variable {X : Scheme.{u}}
-- Basic.lean 419-420
def Divisor.toQDivisor : Divisor X →+ QDivisor X :=
  mapCoeffsAddMonoidHom (Int.castAddHom ℚ)

section
variable (X)

-- Basic.lean 499-504
abbrev componentGenericPoint (Z : irreducibleComponents X) : X := Z.2.1.genericPoint

/-- `η_Z` is a generic point of the irreducible component `Z`. -/
theorem isGenericPoint_componentGenericPoint (Z : irreducibleComponents X) :
    IsGenericPoint (componentGenericPoint X Z) Z.1 :=
  Z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.2)
-- Basic.lean 519-520
abbrev RationalFunctions : Type u :=
  ∀ Z : irreducibleComponents X, X.presheaf.stalk (componentGenericPoint X Z)
-- Basic.lean 524-526
def RationalFunctions.component (Z : irreducibleComponents X) :
    RationalFunctions X →+* X.presheaf.stalk (componentGenericPoint X Z) :=
  Pi.evalRingHom _ Z
-- Basic.lean 536-540
theorem RationalFunctions.isField_stalk [IsReduced X] (Z : irreducibleComponents X) :
    IsField (X.presheaf.stalk (componentGenericPoint X Z)) := by
  apply isField_stalk_of_closure_mem_irreducibleComponents
  rw [(isGenericPoint_componentGenericPoint X Z).def]
  exact Z.2
-- Basic.lean 545-547
def stalkToRationalFunctions {x : X} {Z : irreducibleComponents X} (hx : x ∈ Z.1) :
    X.presheaf.stalk x ⟶ X.presheaf.stalk (componentGenericPoint X Z) :=
  X.presheaf.stalkSpecializes ((isGenericPoint_componentGenericPoint X Z).specializes hx)
-- Basic.lean 553-571
def rationalFunctionsPresheaf : TopCat.Presheaf CommRingCat.{u} X where
  obj U := CommRingCat.of
    (∀ Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ U.unop},
      X.presheaf.stalk (componentGenericPoint X Z.1))
  map {U _} i := CommRingCat.ofHom
    (RingHom.pi fun Z => Pi.evalRingHom
      (fun Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ U.unop} =>
        X.presheaf.stalk (componentGenericPoint X Z.1)) ⟨Z.1, i.unop.le Z.2⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The restriction maps of `𝒦_X` are the projections onto the components meeting the smaller
open. -/
@[simp]
theorem rationalFunctionsPresheaf_map_apply {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (s : ToType ((rationalFunctionsPresheaf X).obj U))
    (Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ V.unop}) :
    (rationalFunctionsPresheaf X).map i s Z = s ⟨Z.1, i.unop.le Z.2⟩ := rfl

-- Basic.lean 575-581
def toRationalFunctionsPresheaf : X.presheaf ⟶ rationalFunctionsPresheaf X where
  app U := CommRingCat.ofHom
    (RingHom.pi fun Z => (X.presheaf.germ U.unop (componentGenericPoint X Z.1) Z.2).hom)
  naturality {U V} i := by
    ext s
    funext Z
    exact TopCat.Presheaf.germ_res_apply' X.presheaf i _ Z.2 s

end

-- Basic.lean 636-636
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
-- Basic.lean 641-641
def smoothLocus : X.Opens := sSup {U : X.Opens | Smooth (U.ι ≫ f)}
-- Basic.lean 645-645
def IsSmoothScheme : Prop := smoothLocus f = ⊤

open IsLocalRing

-- SNC.lean 66-73
section RegularSystemOfParameters

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- A *regular system of parameters* of a local ring `(A, 𝔪)`: a family `z₁, …, zₙ` of
`n = dim A` elements generating the maximal ideal `𝔪`. -/
def IsRegularSystemOfParameters {n : ℕ} (z : Fin n → A) : Prop :=
  Ideal.span (Set.range z) = maximalIdeal A ∧ ringKrullDim A = n
-- SNC.lean 94-94
end RegularSystemOfParameters
-- SNC.lean 112-114
namespace DivisorWithCoeffs

variable {R S : Type*} [Zero R] [Zero S] {X Y : Scheme.{u}} (f : X ⟶ Y)
-- SNC.lean 122-127
def IsSNC (D : DivisorWithCoeffs R X) : Prop :=
  (∀ E ∈ D.support, IsSmoothScheme (E.idealSheaf.subschemeι ≫ f)) ∧
    ∀ x : X, ∃ (n : ℕ) (z : Fin n → X.presheaf.stalk x)
      (j : {E : PrimeDivisor X // E ∈ D.support ∧ x ∈ E.support} → Fin n),
      IsRegularSystemOfParameters z ∧ Function.Injective j ∧
        ∀ E, IdealSheafData.stalk E.1.idealSheaf x = Ideal.span {z (j E)}

end DivisorWithCoeffs

-- Principal.lean 103-127
theorem isFractionRing_stalkToRationalFunctions [IsNormal X] {x : X}
    {Z : irreducibleComponents X} (hx : x ∈ Z.1) :
    letI : Algebra (X.presheaf.stalk x) (X.presheaf.stalk (componentGenericPoint X Z)) :=
      (stalkToRationalFunctions X hx).hom.toAlgebra
    IsFractionRing (X.presheaf.stalk x) (X.presheaf.stalk (componentGenericPoint X Z)) := by
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk (componentGenericPoint X Z)) :=
      (stalkToRationalFunctions X hx).hom.toAlgebra
  let P := (IsLocalRing.maximalIdeal (X.presheaf.stalk (componentGenericPoint X Z))).under
    (X.presheaf.stalk x)
  have hloc : IsLocalization P.primeCompl (X.presheaf.stalk (componentGenericPoint X Z)) :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes
      ((isGenericPoint_componentGenericPoint X Z).specializes hx)
  have hm : IsLocalRing.maximalIdeal (X.presheaf.stalk (componentGenericPoint X Z)) = ⊥ :=
    (IsLocalRing.isField_iff_maximalIdeal_eq).mp (RationalFunctions.isField_stalk X Z)
  have hM : P.primeCompl = nonZeroDivisors (X.presheaf.stalk x) := by
    ext a
    rw [mem_nonZeroDivisors_iff_ne_zero]
    refine ⟨fun ha h => ha (h ▸ P.zero_mem), fun ha h => ha ?_⟩
    have h' : algebraMap _ (X.presheaf.stalk (componentGenericPoint X Z)) a ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk (componentGenericPoint X Z)) := h
    rw [hm, Ideal.mem_bot] at h'
    exact IsLocalization.injective (M := P.primeCompl) _ (Ideal.primeCompl_le_nonZeroDivisors P)
      (h'.trans (map_zero _).symm)
  exact (hM ▸ hloc : IsLocalization (nonZeroDivisors (X.presheaf.stalk x))
    (X.presheaf.stalk (componentGenericPoint X Z)))
-- Principal.lean 210-217
namespace PrimeDivisor

variable (D : PrimeDivisor X)

/-- Some irreducible component of `X` contains the closure of the generic point of `D`. -/
theorem exists_component :
    ∃ Z ∈ irreducibleComponents X, closure {D.genericPoint} ⊆ Z :=
  exists_mem_irreducibleComponents_subset_of_isIrreducible _ isIrreducible_singleton.closure
-- Principal.lean 222-232
def component : irreducibleComponents X :=
  ⟨D.exists_component.choose, D.exists_component.choose_spec.1⟩

/-- `D` is contained in its chosen component `X_{i(D)}`. -/
theorem support_subset_component : D.support ⊆ D.component.1 := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact D.exists_component.choose_spec.2

/-- The generic point of `D` lies in its chosen component `X_{i(D)}`. -/
theorem genericPoint_mem_component : D.genericPoint ∈ D.component.1 :=
  D.exists_component.choose_spec.2 (subset_closure rfl)
-- Principal.lean 243-257
/-- The generic point of the component of `D` specializes to the generic point of `D`. -/
theorem specializes_genericPoint :
    componentGenericPoint X D.component ⤳ D.genericPoint :=
  (isGenericPoint_componentGenericPoint X D.component).specializes D.genericPoint_mem_component

/-- The generic point of a prime divisor has codimension one. -/
theorem coheight_genericPoint : coheight D.genericPoint = 1 :=
  AlgebraicGeometry.PrimeDivisor.coheight_genericPoint D

/-- The generization map `𝒪_{X,D} ⟶ 𝒪_{X,η_{i(D)}}` into the factor of `K(X)` along the component
of `D`. -/
abbrev toComponent : D.localRing ⟶ X.presheaf.stalk (componentGenericPoint X D.component) :=
  stalkToRationalFunctions X D.genericPoint_mem_component

variable [IsLocallyNoetherian X] [IsNormal X]
-- Principal.lean 263-270
def valuation : X.presheaf.stalk (componentGenericPoint X D.component) →*₀ ℤᵐ⁰ :=
  letI := D.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions D.genericPoint_mem_component
  haveI : Ring.KrullDimLE 1 D.localRing := krullDimLE_of_coheight_le D.coheight_genericPoint.le
  (Ring.ordFrac D.localRing).comp
    (IsLocalization.algEquiv (nonZeroDivisors D.localRing)
      (X.presheaf.stalk (componentGenericPoint X D.component))
      (FractionRing D.localRing)).toRingEquiv.toMonoidWithZeroHom
-- Principal.lean 285-288
def ordHom : (RationalFunctions X)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    ((Units.map D.valuation.toMonoidHom).comp
      (Units.map (RationalFunctions.component X D.component).toMonoidHom))
-- Principal.lean 294-294
def ord (φ : (RationalFunctions X)ˣ) : ℤ := Multiplicative.toAdd (D.ordHom φ)
-- Principal.lean 310-312
@[simp]
theorem ord_inv (φ : (RationalFunctions X)ˣ) : D.ord φ⁻¹ = -D.ord φ := by
  simp [ord]
-- Principal.lean 341-343
theorem valuation_component (φ : (RationalFunctions X)ˣ) :
    D.valuation ((φ : RationalFunctions X) D.component) = WithZero.exp (D.ord φ) := by
  simp [ord, ordHom, RationalFunctions.component, WithZero.exp]

-- A direct proof of the same DVR fact using Mathlib's TFAE.
theorem isDiscreteValuationRing_localRing : IsDiscreteValuationRing D.localRing := by
  have hdim : ringKrullDim D.localRing = 1 := by
    change ringKrullDim (X.presheaf.stalk D.genericPoint) = 1
    rw [ringKrullDim_stalk_eq_coheight, D.coheight_genericPoint]; rfl
  have nf : ¬ IsField D.localRing := fun hF => zero_ne_one
    ((ringKrullDim_eq_zero_of_isField hF).symm.trans hdim)
  have hd : Ring.KrullDimLE 1 D.localRing := Ring.krullDimLE_iff.mpr (by rw [hdim]; simp)
  apply ((IsDiscreteValuationRing.TFAE D.localRing nf).out 4 1).mp
  exact ⟨IsNormal.stalk_normal _, IsLocalRing.maximalIdeal D.localRing,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp nf, inferInstance⟩,
    fun J hJ => IsLocalRing.eq_maximalIdeal
      (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hd J hJ.1 hJ.2)⟩
end PrimeDivisor

-- DivisorialSheaf.lean 89-91
namespace PrimeDivisor

variable (E : PrimeDivisor X) [IsLocallyNoetherian X] [IsNormal X]
-- DivisorialSheaf.lean 95-130
theorem valuation_add {f g : X.presheaf.stalk (componentGenericPoint X E.component)}
    (h : f + g ≠ 0) : min (E.valuation f) (E.valuation g) ≤ E.valuation (f + g) := by
  let := E.toComponent.hom.toAlgebra
  have := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  have : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le E.coheight_genericPoint.le
  have := E.isDiscreteValuationRing_localRing
  let e := IsLocalization.algEquiv (nonZeroDivisors E.localRing)
    (X.presheaf.stalk (componentGenericPoint X E.component)) (FractionRing E.localRing)
  change min (Ring.ordFrac E.localRing (e f)) (Ring.ordFrac E.localRing (e g)) ≤
    Ring.ordFrac E.localRing (e (f + g))
  rw [map_add]
  exact Ring.ordFrac_add _ _ (map_add e f g ▸ (map_ne_zero_iff e e.injective).mpr h)

/-- `v_E(-f) = v_E(f)`. -/
theorem valuation_neg (f : X.presheaf.stalk (componentGenericPoint X E.component)) :
    E.valuation (-f) = E.valuation f := by
  let := E.toComponent.hom.toAlgebra
  have := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  have : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le E.coheight_genericPoint.le
  have := E.isDiscreteValuationRing_localRing
  let e := IsLocalization.algEquiv (nonZeroDivisors E.localRing)
    (X.presheaf.stalk (componentGenericPoint X E.component)) (FractionRing E.localRing)
  change Ring.ordFrac E.localRing (e (-f)) = Ring.ordFrac E.localRing (e f)
  rw [map_neg, Ring.ordFrac_eq_valuation_inv, Ring.ordFrac_eq_valuation_inv, Valuation.map_neg]

/-- A nonzero element of the local ring `𝒪_{X,E}` has `v_E ≥ 0` in `K(X)`. -/
theorem one_le_valuation_toComponent {a : E.localRing} (ha : a ≠ 0) :
    1 ≤ E.valuation (E.toComponent.hom a) := by
  let := E.toComponent.hom.toAlgebra
  have := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  have : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le E.coheight_genericPoint.le
  have := E.isDiscreteValuationRing_localRing
  change 1 ≤ Ring.ordFrac E.localRing (IsLocalization.algEquiv (nonZeroDivisors E.localRing) _
    (FractionRing E.localRing) (algebraMap E.localRing _ a))
  rw [AlgEquiv.commutes]
  exact Ring.ordFrac_ge_one_of_ne_zero ha
-- DivisorialSheaf.lean 157-195
omit [IsLocallyNoetherian X] [IsNormal X] in
/-- If the prime divisor `E` meets the open `U`, then its generic point lies in `U`. -/
theorem genericPoint_mem_of_nonempty {U : X.Opens} (h : (E.support ∩ U).Nonempty) :
    E.genericPoint ∈ U := by
  obtain ⟨x, hxE, hxU⟩ := h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hxE
  exact (specializes_iff_mem_closure.mpr hxE).mem_open U.isOpen hxU

omit [IsLocallyNoetherian X] [IsNormal X] in
/-- If the prime divisor `E` meets the open `U`, then the generic point of the irreducible
component containing `E` lies in `U`. -/
theorem componentGenericPoint_mem_of_nonempty {U : X.Opens} (h : (E.support ∩ U).Nonempty) :
    componentGenericPoint X E.component ∈ U :=
  E.specializes_genericPoint.mem_open U.isOpen (E.genericPoint_mem_of_nonempty h)

/-- `v_E(f) ≥ n`: the element `f` of the factor `𝒪_{X,η_{i(E)}}` of `K(X)` is zero, or has
order of vanishing at least `n` along `E`. -/
def OrdGE (n : ℤ) (f : X.presheaf.stalk (componentGenericPoint X E.component)) : Prop :=
  f = 0 ∨ WithZero.exp n ≤ E.valuation f

variable {E}

/-- `v_E(0) ≥ n` for every `n`. -/
@[simp]
theorem OrdGE.zero (n : ℤ) : E.OrdGE n 0 := Or.inl rfl

/-- If `v_E(f) ≥ n` and `v_E(g) ≥ n`, then `v_E(f + g) ≥ n`. -/
theorem OrdGE.add {n : ℤ} {f g : X.presheaf.stalk (componentGenericPoint X E.component)}
    (hf : E.OrdGE n f) (hg : E.OrdGE n g) : E.OrdGE n (f + g) := by
  by_cases hfg : f + g = 0
  · exact Or.inl hfg
  refine Or.inr ?_
  rcases hf with rfl | hf
  · rcases hg with rfl | hg
    · exact absurd (add_zero _) hfg
    · rwa [zero_add]
  rcases hg with rfl | hg
  · rwa [add_zero]
  exact (le_min hf hg).trans (E.valuation_add hfg)
-- DivisorialSheaf.lean 210-222
theorem OrdGE.toComponent_mul {n : ℤ} {f : X.presheaf.stalk (componentGenericPoint X E.component)}
    (hf : E.OrdGE n f) (a : E.localRing) : E.OrdGE n (E.toComponent.hom a * f) := by
  by_cases h : E.toComponent.hom a * f = 0
  · exact Or.inl h
  refine Or.inr ?_
  have ha : a ≠ 0 := by
    rintro rfl
    exact h (by rw [map_zero, zero_mul])
  have hf' : f ≠ 0 := by
    rintro rfl
    exact h (mul_zero _)
  rw [map_mul]
  exact (hf.resolve_left hf').trans (le_mul_of_one_le_left' (E.one_le_valuation_toComponent ha))
-- DivisorialSheaf.lean 235-235
end PrimeDivisor
-- DivisorialSheaf.lean 242-259
instance rationalFunctionsAlgebra (U : X.Opens) :
    Algebra Γ(X, U) ((rationalFunctionsPresheaf X).obj (op U)) :=
  ((toRationalFunctionsPresheaf X).app (op U)).hom.toAlgebra

/-- The component of `r • φ` at `Z` is the germ of `r` at the generic point of `Z` times `φ_Z`. -/
theorem rationalFunctions_smul_apply {U : X.Opens} (r : Γ(X, U))
    (φ : ToType ((rationalFunctionsPresheaf X).obj (op U)))
    (Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ U}) :
    (r • φ) Z = X.presheaf.germ U _ Z.2 r * φ Z := rfl

/-- Restriction in `𝒦_X` is semilinear: `(r • φ)|_V = r|_V • φ|_V`. -/
theorem rationalFunctionsPresheaf_map_smul {U V : X.Opens} (i : V ⟶ U) (r : Γ(X, U))
    (φ : ToType ((rationalFunctionsPresheaf X).obj (op U))) :
    (rationalFunctionsPresheaf X).map i.op (r • φ) =
      X.presheaf.map i.op r • (rationalFunctionsPresheaf X).map i.op φ := by
  funext Z
  simp only [rationalFunctions_smul_apply, rationalFunctionsPresheaf_map_apply]
  rw [TopCat.Presheaf.germ_res_apply]
-- DivisorialSheaf.lean 368-370
variable [IsLocallyNoetherian X] [IsNormal X]

namespace Divisor
-- DivisorialSheaf.lean 376-469
def IsDivisorialSection (D : Divisor X) (U : X.Opens)
    (φ : ToType ((rationalFunctionsPresheaf X).obj (op U))) : Prop :=
  ∀ (E : PrimeDivisor X) (h : (E.support ∩ U).Nonempty),
    E.OrdGE (-D.coeff E) (φ ⟨E.component, E.componentGenericPoint_mem_of_nonempty h⟩)

/-- The sections `𝒪_X(D)(U) ⊆ 𝒦_X(U)`, as a `Γ(X, U)`-submodule. -/
def divisorialSubmodule (D : Divisor X) (U : X.Opens) :
    Submodule Γ(X, U) ((rationalFunctionsPresheaf X).obj (op U)) where
  carrier := {φ | D.IsDivisorialSection U φ}
  zero_mem' := fun E _ => PrimeDivisor.OrdGE.zero _
  add_mem' := fun hφ hψ E h => (hφ E h).add (hψ E h)
  smul_mem' := fun r φ hφ E h => by
    have hE := E.genericPoint_mem_of_nonempty h
    rw [rationalFunctions_smul_apply, ← TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hE
      E.specializes_genericPoint]
    exact (hφ E h).toComponent_mul _

/-- `φ ∈ 𝒪_X(D)(U)` if and only if `φ` is a section of `𝒪_X(D)` over `U`. -/
@[simp]
theorem mem_divisorialSubmodule {D : Divisor X} {U : X.Opens}
    {φ : ToType ((rationalFunctionsPresheaf X).obj (op U))} :
    φ ∈ D.divisorialSubmodule U ↔ D.IsDivisorialSection U φ := Iff.rfl

/-- The restriction to `V ⊆ U` of a section of `𝒪_X(D)` over `U` is a section over `V`. -/
theorem IsDivisorialSection.map {D : Divisor X} {U V : X.Opens} (i : V ⟶ U)
    {φ : ToType ((rationalFunctionsPresheaf X).obj (op U))} (hφ : D.IsDivisorialSection U φ) :
    D.IsDivisorialSection V ((rationalFunctionsPresheaf X).map i.op φ) := fun E h =>
  hφ E (h.mono (Set.inter_subset_inter_right _ i.le))

/-- The restriction `𝒪_X(D)(U) → 𝒪_X(D)(V)` along `V ⊆ U`, the restriction of `𝒦_X`. -/
def divisorialRestrict (D : Divisor X) {U V : X.Opens} (i : V ⟶ U) :
    D.divisorialSubmodule U →+ D.divisorialSubmodule V where
  toFun φ := ⟨(rationalFunctionsPresheaf X).map i.op φ.1, φ.2.map i⟩
  map_zero' := Subtype.ext (map_zero ((rationalFunctionsPresheaf X).map i.op).hom)
  map_add' φ ψ := Subtype.ext (map_add ((rationalFunctionsPresheaf X).map i.op).hom φ.1 ψ.1)

/-- The restriction in `𝒪_X(D)` is the restriction in `𝒦_X`. -/
@[simp]
theorem coe_divisorialRestrict (D : Divisor X) {U V : X.Opens} (i : V ⟶ U)
    (φ : D.divisorialSubmodule U) :
    (D.divisorialRestrict i φ : ToType ((rationalFunctionsPresheaf X).obj (op V))) =
      (rationalFunctionsPresheaf X).map i.op φ.1 := rfl

/-- `𝒪_X(D)` as a presheaf of abelian groups. -/
def divisorialPresheafAb (D : Divisor X) : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (D.divisorialSubmodule U.unop)
  map i := AddCommGrpCat.ofHom (D.divisorialRestrict i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sections of `𝒪_X(D)` over `U` form a `Γ(X, U)`-module. -/
instance (D : Divisor X) (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) (D.divisorialPresheafAb.obj U) :=
  inferInstanceAs (Module Γ(X, U.unop) (D.divisorialSubmodule U.unop))

/-- `𝒪_X(D)` as a presheaf of `𝒪_X`-modules. -/
def divisorialPresheafOfModules (D : Divisor X) : X.PresheafOfModules :=
  PresheafOfModules.ofPresheaf D.divisorialPresheafAb fun _ _ i r φ =>
    Subtype.ext (rationalFunctionsPresheaf_map_smul i.unop r φ.1)

/-- The presheaf of abelian groups `𝒪_X(D)` is a sheaf. -/
theorem isSheaf_divisorialPresheafAb (D : Divisor X) : D.divisorialPresheafAb.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hmem : ∀ Z : irreducibleComponents X, componentGenericPoint X Z ∈ iSup U →
      ∃ i, componentGenericPoint X Z ∈ U i := fun Z h => Opens.mem_iSup.mp h
  have hagree : ∀ (i j : ι) (Z : irreducibleComponents X) (hi : componentGenericPoint X Z ∈ U i)
      (hj : componentGenericPoint X Z ∈ U j), (sf i).1 ⟨Z, hi⟩ = (sf j).1 ⟨Z, hj⟩ :=
    fun i j Z hi hj => congrFun (congrArg Subtype.val (hsf i j)) ⟨Z, ⟨hi, hj⟩⟩
  let s : ToType ((rationalFunctionsPresheaf X).obj (op (iSup U))) :=
    fun Z => (sf (hmem Z.1 Z.2).choose).1 ⟨Z.1, (hmem Z.1 Z.2).choose_spec⟩
  have hs : D.IsDivisorialSection (iSup U) s := by
    intro E h
    obtain ⟨x, hxE, hxU⟩ := h
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxU
    have hEj : (E.support ∩ U j).Nonempty := ⟨x, hxE, hj⟩
    have key := (sf j).2 E hEj
    rwa [← hagree _ j _ _ (E.componentGenericPoint_mem_of_nonempty hEj)] at key
  refine ⟨⟨s, hs⟩, fun i => Subtype.ext (funext fun Z => hagree _ _ _ _ _), fun t ht => ?_⟩
  refine Subtype.ext (funext fun Z => ?_)
  have := congrFun (congrArg Subtype.val (ht (hmem Z.1 Z.2).choose))
    ⟨Z.1, (hmem Z.1 Z.2).choose_spec⟩
  exact this.symm ▸ rfl

/-- The *divisorial sheaf* `𝒪_X(D)` of a divisor `D` on a locally Noetherian normal scheme `X`:
the sub-`𝒪_X`-module of the sheaf of rational functions `𝒦_X` whose sections over `U` are the
`φ ∈ 𝒦_X(U) = ∏_{η_Z ∈ U} 𝒪_{X,η_Z}` such that, on each irreducible component `Z` meeting `U`,
the component `φ_Z` is zero or satisfies `v_E(φ_Z) + d_E ≥ 0` for every prime divisor `E ⊆ Z`
meeting `U`. -/
def divisorialSheaf (D : Divisor X) : X.Modules where
  val := D.divisorialPresheafOfModules
  isSheaf := D.isSheaf_divisorialPresheafAb

end Divisor
namespace Divisor

-- Principal.lean 539-540
def IsLocalEquation (D : Divisor X) (U : X.Opens) (φ : (RationalFunctions X)ˣ) : Prop :=
  ∀ E : PrimeDivisor X, (E.support ∩ U).Nonempty → D.coeff E = E.ord φ
-- Principal.lean 545-546
def IsCartier (D : Divisor X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ φ : (RationalFunctions X)ˣ, D.IsLocalEquation U φ

theorem IsCartier.neg {D : Divisor X} (h : D.IsCartier) : (-D).IsCartier := by
  intro x
  obtain ⟨U, hxU, φ, hφ⟩ := h x
  refine ⟨U, hxU, φ⁻¹, fun E hE => ?_⟩
  rw [PrimeDivisor.ord_inv, ← hφ E hE]
  rfl
end Divisor
namespace QDivisor

-- Principal.lean 647-648
def IsCartierDivisor (D : QDivisor X) : Prop :=
  ∃ D' : Divisor X, Divisor.toQDivisor D' = D ∧ D'.IsCartier
-- Principal.lean 657-660
theorem IsCartierDivisor.neg {D : QDivisor X} (h : D.IsCartierDivisor) :
    (-D).IsCartierDivisor := by
  obtain ⟨D', hD', h⟩ := h
  exact ⟨-D', by rw [map_neg, hD'], h.neg⟩
-- Principal.lean 665-676
def IsQCartier (D : QDivisor X) : Prop :=
  ∃ m : ℤ, m ≠ 0 ∧ (m • D).IsCartierDivisor

/-- A `ℚ`-Cartier `ℚ`-divisor has a positive integral multiple that is a Cartier divisor. -/
theorem IsQCartier.exists_pos {D : QDivisor X} (h : D.IsQCartier) :
    ∃ m : ℕ, 0 < m ∧ ((m : ℤ) • D).IsCartierDivisor := by
  obtain ⟨m, hm, hD⟩ := h
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rwa [← h]
  · rw [Int.natCast_natAbs, abs_of_neg (by omega : m < 0), neg_smul]
    exact hD.neg
-- Principal.lean 689-689
open Classical in
-- Principal.lean 693-705
def cartierIndex (D : QDivisor X) (h : D.IsQCartier) : ℕ :=
  Nat.find h.exists_pos

/-- The Cartier index `m_D` is positive. -/
theorem cartierIndex_pos {D : QDivisor X} (h : D.IsQCartier) : 0 < D.cartierIndex h := by
  classical
  exact (Nat.find_spec h.exists_pos).1

/-- `m_D D` is a Cartier divisor, where `m_D` is the Cartier index of `D`. -/
theorem isCartierDivisor_cartierIndex_smul {D : QDivisor X} (h : D.IsQCartier) :
    (((D.cartierIndex h : ℕ) : ℤ) • D).IsCartierDivisor := by
  classical
  exact (Nat.find_spec h.exists_pos).2

-- QCartierCurveNumber.lean 83-94
def IsCartierDivisor.toDivisor {D : QDivisor X} (h : D.IsCartierDivisor) : Divisor X :=
  Classical.choose h

/-- The integral divisor `h.toDivisor` is `D` as a `ℚ`-divisor. -/
theorem IsCartierDivisor.toQDivisor_toDivisor {D : QDivisor X} (h : D.IsCartierDivisor) :
    Divisor.toQDivisor h.toDivisor = D :=
  (Classical.choose_spec h).1

/-- The integral divisor `h.toDivisor` is Cartier. -/
theorem IsCartierDivisor.isCartier_toDivisor {D : QDivisor X} (h : D.IsCartierDivisor) :
    h.toDivisor.IsCartier :=
  (Classical.choose_spec h).2

end QDivisor
end
section

-- LinearSystem.lean 119-119
variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
-- LinearSystem.lean 122-123
def scalarsToGlobalSections : k →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom

end
section

-- LinearSystem.lean 156-157
variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsLocallyNoetherian X] [IsNormal X]
-- LinearSystem.lean 159-159
namespace Divisor
-- LinearSystem.lean 163-166
def h0 (D : Divisor X) : ℕ :=
  letI : Module k (D.divisorialSubmodule ⊤) := Module.compHom _ (scalarsToGlobalSections k f)
  Module.finrank k (D.divisorialSubmodule ⊤)
-- LinearSystem.lean 171-173
def IsBig (D : Divisor X) : Prop :=
  ∃ n : ℕ, topologicalKrullDim X = n ∧ ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℤ, ∀ m : ℤ, k₀ ≤ m →
    c * (m : ℝ) ^ n < (h0 k f (m • D) : ℝ)

end Divisor
namespace QDivisor

-- LinearSystem.lean 188-190
def IsBig (M : QDivisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ D : Divisor X, Divisor.toQDivisor D = (m : ℚ) • M ∧ D.IsCartier ∧
    D.IsBig k f

end QDivisor
end
end MMP.Mori
end
end

/-! ## PinnedDegree -/
section
/- Excerpts from AxiomMath/Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb
and AxiomMath/MMP 53e5ba1a99cff54a19cae10b910942ef991710e2, Apache 2.0.
Selected and adapted for this conditional proof.
This module replaces the large import for the local check only. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace MMP.Mori
section
variable {X : Scheme.{u}}

-- QCartierCurveNumber.lean 116-120
variable (k : Type u) [Field k] {C : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [QuasiCompact sX]
  (i : C ⟶ X) [IsProper (i ≫ sX)] (hdim : topologicalKrullDim C ≤ 1)
  [IsLocallyNoetherian X] [IsNormal X]

namespace Divisor

-- The body after unfolding the two degree functions and zeta reduction.
-- Explicitly retain all the instance arguments of the original definition.
set_option linter.unusedVariables false in
def degreeOn (D : Divisor X) (hD : D.IsCartier) : ℤ :=
  let _ := hdim
  let _ := (inferInstance : QuasiCompact sX)
  let _ := (inferInstance : IsProper (i ≫ sX))
  let f := i ≫ sX
  let L := (Scheme.Modules.pullback i).obj D.divisorialSheaf

-- Degree.lean 110-114
  (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
    (Module.finrank k (cohomologyOverField k f L n) : ℤ)) -
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k
        (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) n) : ℤ))

end Divisor
namespace QDivisor

-- QCartierCurveNumber.lean 168-170
def intersectionNumber (D : QDivisor X) (hD : D.IsQCartier) : ℚ :=
  ((isCartierDivisor_cartierIndex_smul hD).toDivisor.degreeOn k sX i hdim
      (isCartierDivisor_cartierIndex_smul hD).isCartier_toDivisor : ℚ) / D.cartierIndex hD

end QDivisor
end

-- Nef.lean 66-66
variable (k : Type u) [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
-- Nef.lean 102-102
namespace QDivisor
-- Nef.lean 104-104
variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
-- Nef.lean 110-113
def IsNef (D : QDivisor X) : Prop :=
  ∃ hD : D.IsQCartier,
    ∀ (C : Scheme.{u}) (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C] [IsProper (i ≫ sX)]
      (hC : topologicalKrullDim C = 1), 0 ≤ D.intersectionNumber k sX i hC.le hD

end QDivisor
end MMP.Mori
end
end

/-! ## PinnedDerived -/
section
/- Excerpts from AxiomMath/Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb
and AxiomMath/MMP 53e5ba1a99cff54a19cae10b910942ef991710e2, Apache 2.0.
Selected and adapted for this conditional proof.
This module replaces the large import for the local check only. -/

noncomputable section
open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
universe w₁ w₂ w v u

-- LocallySmall.lean 134-134
namespace ModuleCat
-- LocallySmall.lean 144-147
abbrev hasDerivedCategory {R : Type u} [Ring R] : HasDerivedCategory.{u} (ModuleCat.{u} R) :=
  Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian _

end ModuleCat
-- LocallySmall.lean 151-153
namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
-- LocallySmall.lean 159-160
abbrev hasDerivedCategory : HasDerivedCategory.{u} (SheafOfModules.{u} R) :=
  Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian _

end SheafOfModules

-- LocallySmall.lean 174-176
namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u})
-- LocallySmall.lean 185-186
abbrev hasDerivedCategory : HasDerivedCategory.{u} X.Modules :=
  Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian _

end AlgebraicGeometry.Scheme.Modules

-- LocallySmall.lean 229-234
namespace Stacks.SmallDerivedModel

attribute [scoped instance] ModuleCat.hasDerivedCategory SheafOfModules.hasDerivedCategory
  AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

end Stacks.SmallDerivedModel

namespace Stacks.RingedSpace
open TopologicalSpace CategoryTheory.Sheaf

-- PullbackTensorComparison.lean 198-200
abbrev structureRingSheaf (X : RingedSpace.{u, u}) :
    Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u} :=
  toRingCat (Opens.grothendieckTopology X.carrier) X.sheaf

end Stacks.RingedSpace

-- DifferentialForms.lean 87-87
namespace AlgebraicGeometry.Scheme.Modules
-- DifferentialForms.lean 90-92
noncomputable def exteriorAlgebra {X : Scheme.{u}} (F : X.Modules) :
    SheafOfModules.GradedAlgebra.{u, u} (Stacks.RingedSpace.structureRingSheaf X.toRingedSpace) :=
  (SheafOfModules.algebras _ F).exterior
-- DifferentialForms.lean 96-97
noncomputable abbrev exteriorPower {X : Scheme.{u}} (F : X.Modules) (n : ℤ) : X.Modules :=
  (exteriorAlgebra F).piece n

end AlgebraicGeometry.Scheme.Modules

-- DerivedGlobalSections.lean 86-112
namespace AlgebraicGeometry

namespace Scheme.Modules

/-- Every cochain complex of sheaves of modules on a scheme admits a quasi-isomorphism into a
K-injective complex: `𝒪_X`-modules form a Grothendieck abelian category, and such a category
carries a functorial K-injective resolution (Stacks 079P). -/
theorem exists_quasiIso_isKInjective (X : Scheme.{u}) (K : CochainComplex X.Modules ℤ) :
    ∃ (I : CochainComplex X.Modules ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f :=
  ⟨_, (Stacks.Injectives.kInjectiveResolutionInclusion X.Modules).app K,
    inferInstance, inferInstance⟩

/-- **Unbounded right derived functors out of `K(𝒪_X)` always exist.** Any functor from the
homotopy category of cochain complexes of `𝒪_X`-modules to any category has a right derived
functor along the quasi-isomorphisms: the K-injective resolutions of
`exists_quasiIso_isKInjective` feed the derivability criterion of Stacks 070K. No boundedness
hypothesis is involved. -/
theorem hasRightDerivedFunctor (X : Scheme.{u}) {H : Type v} [Category.{w} H]
    (F : HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ H) :
    F.HasRightDerivedFunctor (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  have : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{u, w,
      0, u + 1, v, 0} F (exists_quasiIso_isKInjective X)).1
  inferInstance

end Scheme.Modules
-- DerivedGlobalSections.lean 121-155
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

/-- **`A`-linear global sections of a scheme over `A`.** Global sections of a sheaf of
`𝒪_X`-modules, regarded as an `A`-module by restriction of scalars along
`A ≅ Γ(Spec A, 𝒪) ⟶ Γ(X, 𝒪_X)`. -/
abbrev globalSectionsOver : X.Modules ⥤ ModuleCat.{u} A :=
  SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
    ModuleCat.restrictScalars (((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom)

/-- `A`-linear global sections is an additive functor; addition of sections of a sheaf of
modules is computed open by open. -/
instance globalSectionsOver_additive : (globalSectionsOver f).Additive where
  map_add := rfl

/-- `A`-linear global sections read on the homotopy category of cochain complexes of
`𝒪_X`-modules, with values in `D(A)`. This is the functor whose right derived functor is
`derivedGlobalSectionsOver`. -/
abbrev homotopyGlobalSectionsOver :
    HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (globalSectionsOver f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- `A`-linear unbounded derived global sections exist for every scheme over `A`. -/
instance homotopyGlobalSectionsOver_hasRightDerivedFunctor :
    (homotopyGlobalSectionsOver f).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  Scheme.Modules.hasRightDerivedFunctor X _

/-- **`A`-linear unbounded derived global sections** `RΓ(X, -) : D(𝒪_X) ⥤ D(A)` of a scheme over
`A`: the total right derived functor of `globalSectionsOver` on the whole unbounded derived
category. -/
abbrev derivedGlobalSectionsOver :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (homotopyGlobalSectionsOver f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

end AlgebraicGeometry
namespace Stacks.Duality
open scoped Stacks.SmallDerivedModel

-- ProperOverFieldDuality.lean 211-212
variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  [QuasiCompact f] [QuasiSeparated f]
-- ProperOverFieldDuality.lean 229-231
abbrev derivedCohomologyOverField (K : DerivedCategory X.Modules) (i : ℤ) : ModuleCat.{u} k :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
    ((derivedGlobalSectionsOver f).obj K)

end Stacks.Duality
end
end

/-! ## Statement -/
section
/- Excerpts from AxiomMath/Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb
and AxiomMath/MMP 53e5ba1a99cff54a19cae10b910942ef991710e2, Apache 2.0.
Selected and adapted for this conditional proof.
This module replaces the large import for the local check only. -/

open CategoryTheory AlgebraicGeometry
open scoped Stacks.SmallDerivedModel
namespace MMP.Mori
set_option linter.unusedVariables false in
/-- The declaration at lines 110–120 with its parameters universally quantified. -/
def RoundUpStatement : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProjectiveVariety k f] (hsm : IsSmoothScheme f)
    [IsLocallyNoetherian X] [IsNormal X] {n : ℕ} (hn : topologicalKrullDim X = n)
    (M : QDivisor X) (hMnef : M.IsNef k f) (hMbig : M.IsBig k f) (hM : M.fract.IsSNC f)
    (i : ℤ) (hi : 0 < i),
    Subsingleton (Stacks.Duality.derivedCohomologyOverField f
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.toRingedSpace.sheaf).obj
          (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials f) n)).obj
            M.roundUp.divisorialSheaf)) i)

-- Check the original theorem header verbatim, in a separate namespace.
namespace SignatureCheck
variable (vanishing : RoundUpStatement)
include vanishing in
public theorem subsingleton_derivedCohomologyOverField_exteriorPower_tensor_divisorialSheaf_roundUp
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProjectiveVariety k f] (hsm : IsSmoothScheme f)
    [IsLocallyNoetherian X] [IsNormal X] {n : ℕ} (hn : topologicalKrullDim X = n)
    (M : QDivisor X) (hMnef : M.IsNef k f) (hMbig : M.IsBig k f) (hM : M.fract.IsSNC f)
    (i : ℤ) (hi : 0 < i) :
    Subsingleton (Stacks.Duality.derivedCohomologyOverField f
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.toRingedSpace.sheaf).obj
          (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials f) n)).obj
            M.roundUp.divisorialSheaf)) i) := by
  exact vanishing f hsm hn M hMnef hMbig hM i hi
end SignatureCheck
end MMP.Mori
end

/-! ## Comparisons -/
section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)
namespace MSPN.KV.Exact
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [AlgebraicGeometry.IsNoetherian X]
open scoped Stacks.SmallDerivedModel
open MMP.Mori (Divisor QDivisor)
variable [IsNormal X]
set_option maxHeartbeats 1200000

def present (D : Divisor X) :
    DivisorPresentation D D.divisorialSheaf :=
  Factors.presentation MMP.Mori.PrimeDivisor.component D D.divisorialSheaf
    (fun _ => ⟨⟨fun s => s.val, rfl⟩, fun _ _ => rfl⟩)
    (fun _ _ _ he => Subtype.ext he)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun U φ => by
      constructor
      · rintro ⟨s, rfl⟩
        exact s.property
      · intro h
        exact ⟨⟨φ,h⟩,rfl⟩)

theorem cartier (D : Divisor X) (h : LocallyPrincipal D) : D.IsCartier :=
  Factors.cartier MMP.Mori.PrimeDivisor.component
    (fun P φ => MMP.Mori.PrimeDivisor.ord P φ)
    (fun P φ => MMP.Mori.PrimeDivisor.valuation_component P φ) D h

variable {p : X ⟶ sp k} {normal : ∀ x : X, IsIntegrallyClosed (X.Os x)}
  {n : ℕ} {M : QDivisor X}

theorem big (h : PositiveMultiple p normal n M) (hd : topologicalKrullDim X = n) :
    M.IsBig k p :=
  h.big Divisor.divisorialSheaf present Divisor.IsCartier cartier hd

theorem qCartier (h : PositiveMultiple p normal n M) : M.IsQCartier :=
  h.qCartier Divisor.IsCartier cartier

omit [IsNormal X] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem smooth (f : X ⟶ sp k) [Smooth f] : MMP.Mori.IsSmoothScheme f := by
  apply top_unique
  apply le_sSup
  change Smooth ((⊤ : X.Opens).ι ≫ f)
  infer_instance

omit [IsIntegral X] in
theorem derived [CharZero k] [IsAlgClosed k] [Smooth p] [IsProjectiveVariety k p]
    (van : MMP.Mori.RoundUpStatement) (hd : topologicalKrullDim X = n)
    (hm : M.IsNef k p) (hb : M.IsBig k p) (hs : PrimeSNC p (fraction M).support) :
    DerivedVanishes p (adjoint p n (MMP.Mori.DivisorWithCoeffs.roundUp M).divisorialSheaf) := by
  refine ⟨inferInstance, inferInstance, fun i hi => ?_⟩
  exact van p (smooth p) hd M hm hb hs i hi

end MSPN.KV.Exact
end
end

/-! ## LocalEquations -/
section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)
namespace MSPN.KV.Exact
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [AlgebraicGeometry.IsNoetherian X]
open Topology TopologicalSpace Filter
open MMP.Mori (Divisor)
open Factors
set_option maxHeartbeats 1200000

theorem locallyPrincipal [IsNormal X] (D : Divisor X) (h : D.IsCartier) :
    LocallyPrincipal D := by
  intro x
  obtain ⟨U,hx,φ,hφ⟩ := h x
  let Z := (idx (⊤ : X.Opens) (by trivial)).val
  let f : X.Fn := toFF Z (φ.val Z)
  have hf : f ≠ 0 := (map_ne_zero_iff _ (toFF_bijective Z).1).mpr
    (Pi.isUnit_iff.mp φ.isUnit Z).ne_zero
  refine ⟨U,hx,f,hf,fun P hp => ?_⟩
  let T := MMP.Mori.PrimeDivisor.component P
  have e : f = toFF T (φ.val T) := congrArg (fun z => toFF z (φ.val z)) (irreducibleComponents_eq Z T)
  have hs : point T ⤳ P.genericPoint := by rw [point_eq]; exact genericPoint_specializes _
  have hv : MMP.Mori.PrimeDivisor.valuation P (φ.val T) =
      Scheme.ordHom P.genericPoint (prime_coheight P) (toFF T (φ.val T)) :=
    valuation_compat P _ (point_eq _) hs (Factors.fraction P _ (point_eq _) hs) _
  rw [← e, MMP.Mori.PrimeDivisor.valuation_component] at hv
  exact (hφ P hp).trans ((Scheme.ord_eq_iff (prime_coheight P) (f := f) hf).mpr hv.symm).symm

variable (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
include hn in
theorem regular_at {x : X} (f : X.Fn)
    (h : ∀ P : PrimeDivisor X, P.genericPoint ⤳ x → 0 ≤ fnOrder P f) :
    f ∈ X.fnLocal x := by
  apply LineBundle.regular_one.mp
  have : IsIntegrallyClosed (X.Os x) := hn x
  apply LineBundle.Regular.of_dvr
  intro y hy hd
  have : IsDiscreteValuationRing (X.presheaf.stalk y) := hd
  have hc : Order.coheight y = 1 := Scheme.coheight_eq_one_of_isDiscreteValuationRing
  obtain ⟨P,rfl⟩ := prime_of_coheight_one hc
  apply LineBundle.regular_one.mpr
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg (X := X) (x := P.genericPoint) f).mpr (h P hy)

include hn in
theorem unit_ratio {x : X} {f g : X.Fn} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ P : PrimeDivisor X, P.genericPoint ⤳ x → fnOrder P f = fnOrder P g) :
    ∃ u : (X.Os x)ˣ, X.toFn x u = f / g := by
  obtain ⟨u,hu⟩ := regular_at hn (x := x) (f / g) fun P hp => by
    rw [fnOrder_div P hf hg, h P hp, sub_self]
  obtain ⟨v,hv⟩ := regular_at hn (x := x) (g / f) fun P hp => by
    rw [fnOrder_div P hg hf, h P hp, sub_self]
  have he : u * v = 1 := by
    apply X.toFn_injective x
    rw [map_mul, hu, hv, map_one, div_mul_div_cancel₀ hg, div_self hf]
  exact ⟨⟨u,v,he,(mul_comm _ _).trans he⟩,hu⟩

omit [AlgebraicGeometry.IsNoetherian X] in
theorem realize_coeff (c : X → X.Fn)
    (cover : ∀ x : X, ∃ u : X.Rawˣ, ∀ᶠ y in 𝓝 x, X.toFn y (u.val y) = c y * X.atGen u.val) :
    ∃ L : X.Line, ∀ x, L.coeff x = c x := by
  let atlas : LineBundle.Atlas X.𝒪 := {
    Frame := fun x u => ∀ᶠ y in 𝓝 x, X.toFn y (u.val y) = c y * X.atGen u.val
    eventually := fun h => h.eventually_nhds
    cover := cover
    compat := by
      intro x u v hu hv
      change (1 : X.Line).RegAt x (↑(u⁻¹) * v.val)
      apply LineBundle.regAt_iff_toFn.mpr
      filter_upwards [hu,hv] with y hy hz
      rw [LineBundle.coeff_one, one_mul, Pi.mul_apply, map_mul, map_mul, hz]
      have h1 : X.toFn y ((u⁻¹).val y) * X.toFn y (u.val y) = 1 := by
        rw [← map_mul, ← Pi.mul_apply, Units.inv_mul, Pi.one_apply, map_one]
      have h2 : X.atGen (u⁻¹).val * X.atGen u.val = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [← mul_assoc, show X.toFn y ((u⁻¹).val y) * c y = X.atGen (u⁻¹).val from by
        apply mul_right_cancel₀ (X.atGen_unit_ne_zero u)
        rw [mul_assoc, ← hy, h1, h2]]
  }
  refine ⟨atlas.line, fun x => ?_⟩
  obtain ⟨u,hu⟩ := cover x
  exact mul_right_cancel₀ (X.atGen_unit_ne_zero u)
    ((atlas.regAt_line (x := x) (u := u) hu).toFn.symm.trans hu.self_of_nhds)

/-- In a suitable rational frame the order at every prime is the prescribed coefficient. -/
def Presents (D : IntegralDiv X) (L : X.Line) (g : X.Fn) : Prop :=
  g ≠ 0 ∧ ∀ P : PrimeDivisor X, fnOrder P (L.coeff P.genericPoint * g) = D P

include hn in
theorem exists_line {D : IntegralDiv X} (hD : LocallyPrincipal D) :
    ∃ (L : X.Line) (g : X.Fn), Presents D L g := by
  classical
  choose U hx f hf he using hD
  let η := genericPoint X
  let c : X → X.Fn := fun y => f y / f η
  have cover (x : X) : ∃ u : X.Rawˣ, ∀ᶠ y in 𝓝 x, X.toFn y (u.val y) = c y * X.atGen u.val := by
    have hu (y : X) : ∃ u : (X.Os y)ˣ, y ∈ U x → X.toFn y u = f y / f x := by
      by_cases hy : y ∈ U x
      · obtain ⟨u,hu⟩ := unit_ratio hn (x := y) (hf y) (hf x) (fun P hp =>
          (he y P ((prime_meets_iff P _).mpr (hp.mem_open (U y).isOpen (hx y)))).symm.trans
            (he x P ((prime_meets_iff P _).mpr (hp.mem_open (U x).isOpen hy))))
        exact ⟨u,fun _ => hu⟩
      · exact ⟨1, fun h => (hy h).elim⟩
    choose u hu using hu
    let w : X.Rawˣ := ⟨(fun y => (u y).val), (fun y => ((u y)⁻¹).val),
      funext (fun y => (u y).val_inv), funext (fun y => (u y).inv_val)⟩
    have hw : X.atGen w.val = f η / f x := by
      exact (X.toFn_genericPoint _).symm.trans
        (hu η ((genericPoint_specializes x).mem_open (U x).isOpen (hx x)))
    refine ⟨w, ?_⟩
    filter_upwards [(U x).isOpen.mem_nhds (hx x)] with y hy
    rw [hw, show c y = f y / f η from rfl, div_mul_div_cancel₀ (hf η)]
    exact hu y hy
  obtain ⟨L,hL⟩ := realize_coeff c cover
  refine ⟨L, f η, hf η, fun P => ?_⟩
  rw [hL, show c P.genericPoint = f P.genericPoint / f η from rfl, div_mul_cancel₀ _ (hf η)]
  exact (he _ P ((prime_meets_iff P _).mpr (hx _))).symm

end MSPN.KV.Exact
end
end

/-! ## LinePresentation -/
section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)
namespace MSPN.KV.Exact
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [AlgebraicGeometry.IsNoetherian X]
variable {D : IntegralDiv X} {L : X.Line} {g : X.Fn}
set_option maxHeartbeats 1200000

namespace Presents
private def genericValue (L : X.Line) (U : X.Opens) (hU : genericPoint X ∈ U)
    (s : Γ(sheaf L,U)) : X.Fn :=
  X.modSec L.toMod U s (genericPoint X) ⟨hU⟩

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem genericValue_injective (U : X.Opens) (hU : genericPoint X ∈ U) :
    Function.Injective (genericValue L U hU) := by
  intro s t e
  obtain ⟨u,hu,eu⟩ := (X.modSec L.toMod U s).good.exists_extend
  obtain ⟨v,hv,ev⟩ := (X.modSec L.toMod U t).good.exists_extend
  have eq : X.atGen u = X.atGen v :=
    (eu _ ⟨hU⟩).trans (e.trans (ev _ ⟨hU⟩).symm)
  apply (X.modSec L.toMod U).injective
  apply Sheets.Hom.ext
  funext x hx
  have ru : L.RegAt x u := hu hx.down
  have rv : L.RegAt x v := hv hx.down
  exact (eu x hx).symm.trans ((ru.eq_apply rv eq).trans (ev x hx))

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem genericValue_range (U : X.Opens) (hU : genericPoint X ∈ U) (r : X.Fn) :
    (∃ s, genericValue L U hU s = r) ↔ ∃ u, L.RegOn U u ∧ X.atGen u = r := by
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨u,hu,eu⟩ := (X.modSec L.toMod U s).good.exists_extend
    exact ⟨u,hu,eu _ ⟨hU⟩⟩
  · rintro ⟨u,hu,rfl⟩
    let v : L.toMod.Sec U := Sheets.mkSec _ _ (Sheets.regOn_iff_good.mp hu)
    refine ⟨(X.modSec L.toMod U).symm v, ?_⟩
    rw [genericValue, AddEquiv.apply_symm_apply]
    rfl

variable (h : Presents D L g)
  (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))

include h hn in
theorem bound (P : PrimeDivisor X) (f : X.Fn) :
    L.Regular P.genericPoint (f * g) ↔ OrderBound P (-(D P)) f := by
  let x := P.genericPoint
  have : IsDiscreteValuationRing (X.presheaf.stalk x) := prime_dvr hn P
  rw [LineBundle.Regular, mul_left_comm]
  by_cases hf : f = 0
  · simp [hf, OrderBound]
  have e (z : X.Fn) : z ∈ X.fnLocal x ↔ 0 ≤ fnOrder P z :=
    Scheme.exists_algebraMap_eq_iff_ord_nonneg (X := X) (x := x) z
  rw [e, orderBound_iff P _ hf, fnOrder_mul P hf (mul_ne_zero (L.coeff_ne_zero _) h.1), h.2]
  omega

include h hn in
theorem sections (U : X.Opens) (f : X.Fn) :
    (∃ s : X.Raw, L.RegOn U s ∧ X.atGen s = f * g) ↔ DivisorialOn D U f := by
  refine (LineBundle.regular_on_iff (X := X) (L := L) (U := (U : Set X))
    (f := f * g)).symm.trans ?_
  constructor
  · intro sec P meets
    exact (h.bound hn P f).mp (sec _ ((prime_meets_iff P U).mp meets))
  · intro ok x hx
    have : IsIntegrallyClosed (X.Os x) := hn x
    apply LineBundle.Regular.of_dvr
    intro y hy hd
    have : IsDiscreteValuationRing (X.presheaf.stalk y) := hd
    have hc : Order.coheight y = 1 := Scheme.coheight_eq_one_of_isDiscreteValuationRing
    obtain ⟨P,rfl⟩ := prime_of_coheight_one hc
    exact (h.bound hn P f).mpr (ok P ((prime_meets_iff P U).mpr (hy.mem_open U.isOpen hx)))

def presentation : DivisorPresentation D (sheaf L) where
  value U hU := { toFun := fun s => genericValue L U hU s / g
                  map_zero' := zero_div _
                  map_add' := fun _ _ => add_div _ _ _ }
  injective U hU := fun _ _ e => genericValue_injective U hU ((div_left_inj₀ h.1).mp e)
  smul U hU r s := mul_div_assoc _ _ _
  natural _ _ _ := rfl
  range_iff U hU f := by
    change (∃ s, genericValue L U hU s / g = f) ↔ _
    simp only [div_eq_iff h.1]
    rw [genericValue_range]
    exact h.sections hn U f

include h in
theorem power (m : ℕ) : Presents (m • D) (L ^ m) (g ^ m) := by
  refine ⟨pow_ne_zero m h.1, fun P => ?_⟩
  rw [LineBundle.coeff_pow, ← mul_pow, Finsupp.smul_apply, ← h.2 P]
  have hf := mul_ne_zero (L.coeff_ne_zero P.genericPoint) h.1
  induction m with
  | zero =>
    have e := fnOrder_mul P (f := 1) one_ne_zero (g := 1) one_ne_zero
    rw [one_mul] at e
    rw [pow_zero, zero_smul]
    omega
  | succ m ih =>
    rw [pow_succ, fnOrder_mul P (pow_ne_zero m hf) hf, ih, succ_nsmul]

end Presents

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem clear_cross {m r : ℕ} {E : IntegralDiv X} {M : RationalDiv X}
    (he : rational E = (r : ℤ) • M) (hd : rational D = (m : ℚ) • M) :
    m • E = r • D := by
  ext P
  have he' := DFunLike.congr_fun he P
  have hd' := DFunLike.congr_fun hd P
  rw [Finsupp.smul_apply, zsmul_eq_mul] at he'
  rw [Finsupp.smul_apply, smul_eq_mul] at hd'
  change ((E P : ℤ) : ℚ) = _ at he'
  change ((D P : ℤ) : ℚ) = _ at hd'
  rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [he',hd']
  push_cast
  ring

theorem index_line [IsNormal X] (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    {N : X.Line} (t : SectionPair N)
    {E : MMP.Mori.Divisor X} (hE : E.IsCartier) {m r : ℕ} (he : m • E = r • t.weil) :
    ∃ J : X.Line, Nonempty (E.divisorialSheaf ≅ sheaf J) ∧
      (J ^ m).Isomorphic (N ^ r) := by
  obtain ⟨J,g,hg⟩ := exists_line hn (locallyPrincipal E hE)
  refine ⟨J, ⟨(present E).iso (hg.presentation hn)⟩, Geometry.Line.isomorphic_iff.mpr ?_⟩
  have j := (hg.power m).presentation hn
  rw [he, ← t.power_weil] at j
  exact ⟨j.iso ((t.power r).presentation hn)⟩

end MSPN.KV.Exact
end
end

/-! ## CutSequence -/
section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry Geometry.Numerical ModSh Function
open Geometry.Bridge (sheaf)
namespace MSPN.KV.Euler
variable {k : Type} [Field k] {X Y : Scheme.{0}}
set_option maxHeartbeats 1600000

open MSPN.SheafCuts
open scoped RingSh.Realization

theorem transfer {F G H : ModSh.{0,0,0} X.𝒪} {u : F.Hom G} {v : G.Hom H}
    (h : ModSh.ShortExact u v) :
    ∃ hz : X.modFunctor.map u ≫ X.modFunctor.map v = 0,
      (ShortComplex.mk _ _ hz).ShortExact := by
  apply shortExact_of_stalks
  · intro x a b e
    apply (X.modStalk F x).injective
    apply h.inj x
    exact (X.modStalk_map u x a).symm.trans ((congrArg (X.modStalk G x) e).trans
      (X.modStalk_map u x b))
  · intro x b
    rw [← (X.modStalk H x).injective.eq_iff, map_zero]
    erw [X.modStalk_map v, h.exact]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨a,rfl⟩ := (X.modStalk F x).surjective a
      exact ⟨a,(X.modStalk G x).injective ((X.modStalk_map u x a).trans ha)⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_, (X.modStalk_map u x a).symm⟩
  · intro x c
    obtain ⟨b,hb⟩ := h.surj x (X.modStalk H x c)
    obtain ⟨b,rfl⟩ := (X.modStalk G x).surjective b
    exact ⟨b,(X.modStalk H x).injective ((X.modStalk_map v x b).trans hb)⟩

/- Local use of the restriction sequence from OAI Numerical.RestrictionInequalities,
   lines 155–204 and 266–275. -/
section
variable (j : Y ⟶ X) (L : X.Line)

/-- Restrict and push forward. -/
private abbrev resMod := j.map𝒪.pushMod (j.lineMap L).toMod

private abbrev resMap : L.toMod.Hom (resMod j L) :=
  (j.map𝒪.mapLine L).transpose

private abbrev counit := j.map𝒪.counitMod (j.lineMap L).toMod

private theorem counit_resMap (y : Y) (a : X.Os (j y)) :
    counit j L y (resMap j L (j y) a) = j.mapOs y a :=
  (j.map𝒪.mapLine L).counitMod_transpose y a

variable [IsClosedImmersion j]

open IsClosedImmersion

theorem counit_bij (y : Y) : Bijective (counit j L y) :=
  (j.map𝒪.isPush_counitMod (j.lineMap L).toMod).bijective_of_isInducing
    (isClosedEmbedding j).isInducing y

theorem resMod_subsingleton {x : X} (hx : x ∉ Set.range j) :
    Subsingleton (resMod j L x) :=
  ((Map.isPush_iff_isClosedEmbedding (isClosedEmbedding j)).mp
    (j.map𝒪.isPush_counitMod (j.lineMap L).toMod)).2 x hx

theorem resMap_surj (x : X) : Surjective (resMap j L x) := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    intro b
    obtain ⟨a, ha⟩ := j.stalkMap_surjective y (counit j L y b)
    exact ⟨a, (counit_bij j L y).1 ((counit_resMap ..).trans ha)⟩
  · exact fun _ => ⟨0, (resMod_subsingleton _ _ hx).allEq _ _⟩

theorem support_ker : (j.ker.support : Set X) = Set.range j :=
  j.support_ker.trans (isClosedEmbedding j).isClosed_range.closure_eq

theorem resMap_eq_zero (x : X) (a : X.Os x) :
    resMap j L x a = 0 ↔ a ∈ j.ker.stalk x := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    rw [← (counit_bij j L y).1.eq_iff, counit_resMap, map_zero, j.stalk_ker]
    rfl
  · have := resMod_subsingleton j L hx
    rw [← support_ker j] at hx
    have : j.ker.stalk x = ⊤ := not_ne_iff.mp
      (mt j.ker.mem_support_iff_stalk_ne_top.mpr hx)
    rw [this]
    exact ⟨fun _ => trivial, fun _ => Subsingleton.elim ..⟩
end

variable {j : Y ⟶ X} [IsClosedImmersion j] {B : X.Line} {s : X.Raw}
variable (hc : Cut j B s)
include hc in
theorem ses (L : X.Line) :
    ∃ u : (L / B).toMod.Hom L.toMod, ShortExact u (resMap j L) := by
  have hr : ((L / B)⁻¹ * L).Reg s := by
    rw [inv_div, div_mul_cancel]
    exact hc.reg
  refine ⟨homOfLine s (fun x _ => hr x), ?_, ?_, resMap_surj j L⟩
  · exact fun x => (hc.regular x).right
  · intro x a
    rw [resMap_eq_zero, hc.stalk, Ideal.mem_span_singleton']
    rfl

include hc in
theorem push_acyclic (p : X ⟶ Sp k) [IsProjective p] (dim : topologicalKrullDim X = 1)
    (L : X.Line) : (j.map𝒪.pushMod (j.lineMap L).toMod).Acyclic := by
  obtain ⟨_,_⟩ := hc.discrete p dim.le
  have h := (j.lineMap L).fp.qc
  intro n hn
  have := h.acyclic n hn
  exact ((j.map𝒪.isPush_counitMod _).bijective_H (h.acyclicFor_affine j) n).injective.subsingleton

end MSPN.KV.Euler
end
end

/-! ## SectionsOverField -/
section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry Geometry.Numerical ModSh Function
open Geometry.Bridge (sheaf)
namespace MSPN.KV.Euler
variable {k : Type} [Field k] {X Y : Scheme.{0}}
set_option maxHeartbeats 1600000

open scoped RingSh.Realization
open CategoryTheory.Limits
local instance extC (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives _

variable (p : X ⟶ Sp k) (M : ModSh.{0,0,0} X.𝒪)

theorem vanishes (h : M.Acyclic) (i : ℕ) (hi : 0 < i) :
    Subsingleton (cohomologyOverField k p (X.modFunctor.obj M) i) := by
  rw [← ModuleCat.isZero_iff_subsingleton, isZero_cohomologyOverField_iff_isZero_hgroup,
    Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH]
  exact (MSPN.acyclic_iff_sheafH (X := TopCat.of X) M.ab).mp h i hi

def readTop (t : M.Sec ⊤) : M.Sections :=
  M.sheets.mkGlobal (fun x => t x ⟨trivial⟩) (Sheets.global_of_regAt fun x => by
    obtain ⟨u,hu,eu⟩ := t.good.exists_extend
    have he : u = (fun y => t y ⟨trivial⟩) := funext fun y => eu y ⟨trivial⟩
    exact he ▸ hu (x := x) trivial)

def evalEquiv :
    letI : Module k Γ(X.modFunctor.obj M, ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
    Γ(X.modFunctor.obj M, ⊤) ≃ₗ[k] S p M := by
  let r := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  letI : Module k Γ(X.modFunctor.obj M, ⊤) := Module.compHom _ r
  let v : Γ(X.modFunctor.obj M, ⊤) →ₗ[k] S p M := {
    toFun := fun t => readTop M (X.modSec M ⊤ t)
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro c t
      apply Sheets.Hom.ext
      funext x a
      change X.germOs ⊤ x trivial (r c) • _ = (p.spCoord c x) • (X.modSec M ⊤ t x ⟨trivial⟩)
      rw [p.spCoord_def, p.rawMap_apply, Sp.raw_eq_germ]
      erw [p.mapOs_germOs]
      rfl }
  apply LinearEquiv.ofBijective v
  constructor
  · intro s t e
    apply (X.modSec M ⊤).injective
    apply Sheets.Hom.ext
    funext x hx
    exact congrArg (fun a : M.Sections => a x ()) e
  · intro a
    let u : M.Sec ⊤ := Sheets.mkSec _ _ (Sheets.regOn_iff_good.mp (a.isGlobal.regOn
      ((⊤ : X.Opens) : Set X)))
    refine ⟨(X.modSec M ⊤).symm u, ?_⟩
    change readTop M (X.modSec M ⊤ ((X.modSec M ⊤).symm u)) = a
    rw [AddEquiv.apply_symm_apply]
    rfl

def sectionsIso : cohomologyOverField k p (X.modFunctor.obj M) 0 ≃ₗ[k] S p M :=
  (cohomologyOverFieldZeroIsoSections k p (X.modFunctor.obj M)).toLinearEquiv.trans
    (evalEquiv p M)

end MSPN.KV.Euler
end
end

/-! ## EulerShift -/
section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry Geometry.Numerical ModSh Function
open Geometry.Bridge (sheaf)
namespace MSPN.KV.Euler
variable {k : Type} [Field k] {X Y : Scheme.{0}}
set_option maxHeartbeats 1600000

open scoped RingSh.Realization
open CategoryTheory.Limits
variable (p : X ⟶ Sp k)

def chi (F : X.Modules) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k p F n) : ℤ)

theorem chi_iso {F G : X.Modules} (e : F ≅ G) : chi p F = chi p G := by
  let T := SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))
  let R := ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom
  have eq (n : ℕ) : Module.finrank k (cohomologyOverField k p F n) =
      Module.finrank k (cohomologyOverField k p G n) :=
    (R.mapIso ((T.rightDerived n).mapIso e)).toLinearEquiv.finrank_eq
  simp only [chi, eq]

variable {F G H : ModSh.{0,0,0} X.𝒪}

theorem chi_acyclic (h : F.Acyclic) : chi p (X.modFunctor.obj F) = h0 p F := by
  unfold chi
  rw [finsum_eq_single _ 0]
  · rw [pow_zero, one_mul, (sectionsIso p F).finrank_eq]
    rfl
  · intro n hn
    have := vanishes p F h n (Nat.pos_of_ne_zero hn)
    rw [Module.finrank_zero_of_subsingleton, Int.ofNat_zero, mul_zero]

theorem finite_zero [IsProjective p] (hf : F.FP) :
    FiniteDimensional k (cohomologyOverField k p (X.modFunctor.obj F) 0) := by
  have := finite_S p hf
  exact Module.Finite.of_surjective (sectionsIso p F).symm.toLinearMap (sectionsIso p F).symm.surjective

theorem finite_acyclic [IsProjective p] (hf : F.FP) (h : F.Acyclic) (n : ℕ) :
    FiniteDimensional k (cohomologyOverField k p (X.modFunctor.obj F) n) := by
  cases n with
  | zero => exact finite_zero p hf
  | succ n =>
    have := vanishes p F h (n + 1) (Nat.succ_pos n)
    infer_instance

/-- The terms on the right are acyclic. Exactness makes the only possibly
nonzero higher cohomology on the left a quotient of the rightmost H⁰. -/
theorem shift [IsProjective p] {u : F.Hom G} {v : G.Hom H} (h : ModSh.ShortExact u v)
    (hf : F.FP) (hg : G.FP) (hh : H.FP) (ag : G.Acyclic) (ah : H.Acyclic) :
    chi p (X.modFunctor.obj F) = h0 p G - h0 p H := by
  obtain ⟨hz,hs⟩ := transfer h
  obtain ⟨δ,_,_,_,hex⟩ := exists_cohomologyOverField_longExactSequence k p hs
  have sur (n : ℕ) : Surjective (δ n) := by
    intro x
    exact (hex n x).mp ((vanishes p G ag (n+1) (by omega)).elim _ _)
  have fin (n : ℕ) : FiniteDimensional k (cohomologyOverField k p (X.modFunctor.obj F) n) := by
    cases n with
    | zero => exact finite_zero p hf
    | succ n =>
      have := finite_acyclic p hh ah n
      exact Module.Finite.of_surjective (δ n).hom (sur n)
  have high (n : ℕ) (hn : 2 ≤ n) : IsZero (cohomologyOverField k p (X.modFunctor.obj F) n) := by
    cases n with
    | zero => omega
    | succ n =>
      have := vanishes p H ah n (by omega)
      exact ModuleCat.isZero_iff_subsingleton.mpr (sur n).subsingleton
  have e := finsum_alternating_finrank_cohomologyOverField_add_of_shortExact k p hs
    fin (finite_acyclic p hg ag) (finite_acyclic p hh ah) 2 high
    (fun n hn => ModuleCat.isZero_iff_subsingleton.mpr (vanishes p G ag n (by omega)))
    (fun n hn => ModuleCat.isZero_iff_subsingleton.mpr (vanishes p H ah n (by omega)))
  change chi p (X.modFunctor.obj G) = chi p (X.modFunctor.obj F) + chi p (X.modFunctor.obj H) at e
  rw [chi_acyclic p ag, chi_acyclic p ah] at e
  exact eq_sub_of_add_eq e.symm

end MSPN.KV.Euler
end
end

/-! ## DegreeFormula -/
section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry Geometry.Numerical ModSh Function
open Geometry.Bridge (sheaf)
namespace MSPN.KV.Euler
variable {k : Type} [Field k] {X Y : Scheme.{0}}
set_option maxHeartbeats 1600000

open Filter
open scoped RingSh.Realization

/- Serre vanishing for a high twist, as in OAI Numerical.CurveDegree, lines 23–44. -/
variable {A B L : X.Line}

private theorem acyclic_of_iso (e : A.Isomorphic B) (ha : A.toMod.Acyclic) :
    B.toMod.Acyclic := by
  obtain ⟨u, hu⟩ := e
  let g := LineBundle.equivOfPrincipal u hu
  intro n hn
  have := ha n hn
  exact (g.toHom.bijective_H (fun x => (g.stalk x).bijective) n).surjective.subsingleton

variable {π : X ⟶ Sp k} [IsProjective π]

private theorem vanishing_high (ha : A.IsVeryAmple π) (L : X.Line) :
    ∀ᶠ n : ℤ in atTop, (A ^ n * L).toMod.Acyclic := by
  have := IsProjective.isProper π
  obtain ⟨ι, _, g, _, e⟩ := ha.exists_closed
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (PeriodRelations.Proper.Twists.vanishing_affine π g L.fp)
  filter_upwards [eventually_ge_atTop (m : ℤ)] with n hn
  rw [← Int.toNat_of_nonneg (show 0 ≤ n by omega), zpow_natCast]
  exact acyclic_of_iso ((e.pow _).mul (.refl L)) (hm _ (by omega))

variable [IsAlgClosed k] (p : X ⟶ Sp k) [IsProjective p] (dim : topologicalKrullDim X = 1)
include dim

theorem cut_formula {j : Y ⟶ X} [IsClosedImmersion j] {s : X.Raw} (hc : Cut j B s)
    (T : X.Line) (ht : T.toMod.Acyclic) :
    chi p (sheaf (T / B)) = hd p T - zeros s := by
  have := IsProjective.isProper p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨u,hu⟩ := ses hc T
  have h := shift p hu (T / B).fp T.fp ((j.lineMap T).fp.pushMod j) ht
    (push_acyclic hc p dim T)
  have hz : h0 p (j.map𝒪.pushMod (j.lineMap T).toMod) = zeros s :=
    (h0_push p j _).trans (hc.hd_eq_zeros p dim.le _)
  exact h.trans (congrArg (h0 p T.toMod - ·) hz)

/-- On an integral projective curve the Euler-difference degree is the
degree by zeros. Cut both large twists by the same section and cancel the length. -/
theorem degree_formula [IsIntegral X] (J : X.Line) :
    chi p (sheaf J) - chi p (SheafOfModules.unit X.ringCatSheaf) = degree J := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple p
  obtain ⟨n,hn,hj,h1,he⟩ := ((eventually_ge_atTop (0 : ℤ)).and
    ((vanishing_high ha J).and ((vanishing_high ha 1).and
      (eventually_degree p dim ha 1 J)))).exists
  rw [mul_one] at h1 he
  have hb : Eff (A ^ n) := by
    rw [← Int.toNat_of_nonneg hn, zpow_natCast]
    exact ha.globallyGenerated.eff.pow _
  obtain ⟨s,hs,x,hx⟩ := hb
  obtain ⟨Y,j,_,hc⟩ := exists_cut_of_ne hs (fun e => hx.ne_zero (congrFun e x))
  have f := cut_formula p dim hc _ hj
  have g := cut_formula p dim hc _ h1
  rw [mul_div_cancel_left] at f
  rw [div_self'] at g
  have e : chi p (sheaf 1) = chi p (SheafOfModules.unit X.ringCatSheaf) :=
    chi_iso p Geometry.Line.realizeOne
  rw [← e, f, g, ← he]
  omega
end MSPN.KV.Euler
end
end

/-! ## Nef -/
section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)
namespace MSPN.KV.Exact
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [AlgebraicGeometry.IsNoetherian X]
open MMP.Mori (Divisor QDivisor)
open Geometry
set_option maxHeartbeats 1600000

section
variable [IsAlgClosed k]
omit [AlgebraicGeometry.IsNoetherian X] in
theorem degree_pow (p : X ⟶ sp k) [IsProjective p] (hd : topologicalKrullDim X = 1)
    (J : X.Line) (n : ℕ) :
    Numerical.degree (J ^ n) = (n : ℤ) * Numerical.degree J := by
  induction n with
  | zero =>
    have e := Numerical.degree_mul p hd 1 1
    rw [one_mul] at e
    rw [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, Numerical.degree_mul p hd, ih, Nat.cast_succ, add_mul, one_mul]

variable [IsNormal X] (p : X ⟶ sp k) [IsProjective p] [QuasiCompact p]

/- Unfold both intermediate definitions of degree. The original
invertibility witnesses have no occurrence in the resulting formula. -/
omit [IsIntegral X] [IsAlgClosed k] [IsProjective p] in
theorem degreeOn_eq {C : Scheme.{0}} (i : C ⟶ X) [IsProper (i ≫ p)]
    (hd : topologicalKrullDim C ≤ 1) (D : Divisor X) (hD : D.IsCartier) :
    D.degreeOn k p i hd hD =
      Euler.chi (i ≫ p) ((Scheme.Modules.pullback i).obj D.divisorialSheaf) -
      Euler.chi (i ≫ p) (SheafOfModules.unit C.ringCatSheaf) := rfl

omit [IsIntegral X] in
theorem nonnegative {N : X.Line} (gen : N.GloballyGenerated)
    {E : Divisor X} (hc : E.IsCartier) {J : X.Line} (e : E.divisorialSheaf ≅ sheaf J)
    {m r : ℕ} (hm : 0 < m) (hpow : (J ^ m).Isomorphic (N ^ r))
    {C : Scheme.{0}} (i : C ⟶ X) [IsProper (i ≫ p)] [IsIntegral C] [IsClosedImmersion i]
    (hd : topologicalKrullDim C = 1) :
    0 ≤ E.degreeOn k p i hd.le hc := by
  have := IsProjective.of_isClosedImmersion i
  obtain ⟨b,_⟩ := lineMeaning.pullback i J
  have ei : (Scheme.Modules.pullback i).obj E.divisorialSheaf ≅ sheaf (i.lineMap J) :=
    (Scheme.Modules.pullback i).mapIso e ≪≫ b
  rw [degreeOn_eq p, Euler.chi_iso (i ≫ p) ei, Euler.degree_formula (i ≫ p) hd]
  have hp := Numerical.degree_congr (i ≫ p) hd (hpow.pull i)
  rw [map_pow, map_pow, degree_pow (i ≫ p) hd, degree_pow (i ≫ p) hd] at hp
  have hh : 0 ≤ (m : ℤ) * Numerical.degree (i.lineMap J) := by
    rw [hp]
    exact mul_nonneg (Int.natCast_nonneg _) (degree_nonneg p gen i hd)
  exact nonneg_of_mul_nonneg_right hh (Int.natCast_pos.mpr hm)

/-- Test precisely the multiple selected by the Cartier index in the MMP definition. -/
theorem nef {L N : X.Line} (a : SectionPair L) (d : Correction L N)
    (hq : MMP.Mori.QDivisor.IsQCartier (a.nefPart d)) :
    MMP.Mori.QDivisor.IsNef k p (a.nefPart d) := by
  refine ⟨hq, ?_⟩
  intro C i hi hiC hp hd
  let M : QDivisor X := a.nefPart d
  let r := M.cartierIndex hq
  let h := QDivisor.isCartierDivisor_cartierIndex_smul hq
  let E := h.toDivisor
  have he : rational E = (r : ℤ) • M := h.toQDivisor_toDivisor
  have rel := clear_cross he (a.clear_denominator d)
  obtain ⟨J,⟨e⟩,powers⟩ := index_line (fun x => IsNormal.stalk_normal x)
    (a.corrected d) h.isCartier_toDivisor rel
  have hn := nonnegative p d.generated h.isCartier_toDivisor e d.pos powers i hd
  change 0 ≤ (E.degreeOn k p i hd.le h.isCartier_toDivisor : ℚ) / (r : ℚ)
  exact div_nonneg (by exact_mod_cast hn) (Nat.cast_nonneg r)

end
end MSPN.KV.Exact
end
end

/-! ## Connect -/
section
/-! The only mathematical premise of the final implication is the pinned
round-up statement. No instance providing it is registered. -/
noncomputable section
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)
set_option maxHeartbeats 2000000

theorem closedField_of_axiomMath {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (van : MMP.Mori.RoundUpStatement) : ClosedFieldVanishing k := by
  intro X hX p sm proj L N data hb
  have : IsProper p := IsProjective.isProper p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : AlgebraicGeometry.IsNoetherian X := {}
  have : IsProjectiveVariety k p :=
    { toIsVariety := {}
      isProjective := stacks_projective p }
  let hn := Geometry.normal_of_smooth p
  have : IsNormal X := ⟨fun _ => inferInstance, hn⟩
  obtain ⟨a⟩ := SectionPair.exists_pair p L
  obtain ⟨d⟩ := data.correction
  obtain ⟨n,hd,pos⟩ := a.positive p d hn hb
  let M : MMP.Mori.QDivisor X := a.nefPart d
  have nef := Exact.nef p a d (Exact.qCartier pos)
  have v := Exact.derived van hd nef (Exact.big pos hd) (a.primeSNC p d)
  let D := MMP.Mori.DivisorWithCoeffs.roundUp M
  have pr : DivisorPresentation (up (a.nefPart d)) D.divisorialSheaf := Exact.present D
  have pl : DivisorPresentation (up (a.nefPart d)) (sheaf L) := by
    rw [a.roundUp d]
    exact a.presentation hn
  obtain ⟨e⟩ := adjoint_iso p hd pr pl
  exact field_of_derived p e v

theorem kawamata_of_axiomMath (van : MMP.Mori.RoundUpStatement) :
    MSPN.KawamataViehweg :=
  kawamata_of_Qbar (closedField_of_axiomMath van)

theorem uniform_of_axiomMath (van : MMP.Mori.RoundUpStatement)
    (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) : MSPN.Uniform N d D :=
  MSPN.uniform_of_kawamata_viehweg N d D hd hD (kawamata_of_axiomMath van)

end MSPN.KV
end
end

#check MSPN.KV.uniform_of_axiomMath

/-- info: 'MSPN.KV.uniform_of_axiomMath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSPN.KV.uniform_of_axiomMath

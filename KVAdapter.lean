import KVStacks
import MSPN.AdjointVanishing
import MSPN.SectionCut
import MSPN.SheafCuts
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.Data.ENat.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.OrderOfVanishing.Basic
import MortonSilvermanPN.Uniform
import OAI.NumberTheory.Transcendence.Geo.Point.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.QC.Comparison
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Transcendence.Geo.Topos.AbExactOn
import OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.TopSite.Coverage
import OAI.NumberTheory.Transcendence.ToposInterop.ExactStalks
import OAI.NumberTheory.Vojta.Comparison.GeneralType
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion
import OAI.NumberTheory.Vojta.Geometry.Comparison.TensorProduct
import OAI.NumberTheory.Vojta.Geometry.Comparison.VolumeGrowth
import OAI.NumberTheory.Vojta.Geometry.LineBundle.InvertibleSheaves
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.RegularParameters
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Vojta.Statements
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraBundleStalk
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorSingleRightDerived
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.Divisors.PrimeDivisor
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen

/-! ## Exterior -/
section
noncomputable section
namespace MSPN.KV.Wedge
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Vojta

variable {X : Scheme.{0}} (M : X.Modules) (n : ℕ)

abbrev P : PresheafOfModules.{0} X.ringCatSheaf.obj :=
  PresheafOfModules.extPow.{0,0,0,0} (O := X.presheaf) n M.val

abbrev wedge (U : X.Opens) :=
  exteriorPower.ιMulti Γ(X,U) n (M := Γ(M,U))

theorem restriction {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M,U)) :
    (P M n).map i.op (wedge M n U v) =
    wedge M n V (fun j => M.presheaf.map i.op (v j)) := by
  exact ExteriorAlgebra.powMapₛₗ_ιMulti (R := Γ(X,U)) (S := Γ(X,V)) (M := Γ(M,U)) (N := Γ(M,V))
    n (X.presheaf.map i.op).hom (M.val.restrictₛₗ i.op) v

private theorem ext_aux {R : Type} [CommRing R] (A : Type) [AddCommGroup A] [Module R A]
    (B : ModuleCat.{0} R) (k : ℕ)
    (f g : ModuleCat.of R (⋀[R]^k A) ⟶ B)
    (h : ∀ v, f (exteriorPower.ιMulti R k v) = g (exteriorPower.ιMulti R k v)) : f = g := by
  apply ModuleCat.hom_ext
  exact exteriorPower.linearMap_ext (AlternatingMap.ext h)

theorem wedge_ext {U : X.Opens} {G : ModuleCat.{0} (X.ringCatSheaf.obj.obj (op U))}
    {f g : (P M n).obj (op U) ⟶ G}
    (h : ∀ v, f (wedge M n U v) = g (wedge M n U v)) : f = g := by
  exact @ext_aux Γ(X,U) _ Γ(M,U) _ (M.val.obj (.op U)).isModule G n f g h

variable {n M} {N : X.Modules}

set_option maxHeartbeats 1000000 in
def lift (b : Alt M N n) : P M n ⟶ N.val where
  app U := ModuleCat.ofHom (exteriorPower.alternatingMapLinearEquiv (b.app U.unop))
  naturality {U V} i := by
    refine wedge_ext M n (U := U.unop) ?_
    intro v
    change exteriorPower.alternatingMapLinearEquiv (b.app V.unop)
      ((P M n).map i (wedge M n U.unop v)) = N.presheaf.map i
        (exteriorPower.alternatingMapLinearEquiv (b.app U.unop) (wedge M n U.unop v))
    erw [restriction M n i.unop v]
    exact (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (b.app V.unop) _).trans
      ((b.natural i.unop v).symm.trans (congrArg (N.presheaf.map i)
        (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (b.app U.unop) v).symm))

theorem lift_apply (b : Alt M N n) (U : X.Opens) (v : Fin n → Γ(M,U)) :
    (lift b).app (op U) (wedge M n U v) = b.app U v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (b.app U) v

abbrev power (M : X.Modules) (n : ℕ) : X.Modules :=
  (SheafOfModules.algebras _ (Osharp := X.toRingedSpace.sheaf) M).exteriorPower n

abbrev adj (X : Scheme.{0}) :=
  PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)

abbrev sheafP (M : X.Modules) (n : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj (P M n)

def iso (M : X.Modules) (n : ℕ) : power M n ≅ sheafP M n :=
  SheafOfModules.exteriorPowerSheafifyIso _ (SheafOfModules.algebras _ (Osharp := X.toRingedSpace.sheaf) M) n

def eqv (M N : X.Modules) (n : ℕ) : (power M n ⟶ N) ≃ (P M n ⟶ N.val) :=
  (Iso.homCongr (iso M n) (Iso.refl N)).trans ((adj X).homEquiv (P M n) N)

def gen (M : X.Modules) (n : ℕ) : P M n ⟶ (power M n).val :=
  (adj X).homEquiv (P M n) (power M n) (iso M n).inv

theorem eqv_app (f : power M n ⟶ N) (U : X.Opens) (y : (P M n).obj (.op U)) :
    (eqv M N n f).app (.op U) y = f.app U ((gen M n).app (.op U) y) := by
  have e : eqv M N n f = gen M n ≫ f.val := by
    have aux := (adj X).homEquiv_naturality_right (X := P M n) (iso M n).inv f
    have h : (Iso.homCongr (iso M n) (Iso.refl N)) f = (iso M n).inv ≫ f := by
      simp only [Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
    exact (congrArg ((adj X).homEquiv (P M n) N) h).trans aux
  rw [e]
  rfl

def generator (M : X.Modules) (n : ℕ) : Alt M (power M n) n where
  app U :=
    let a : (⋀[Γ(X,U)]^n Γ(M,U)) →ₗ[Γ(X,U)] Γ(power M n,U) := ((gen M n).app (op U)).hom
    a.compAlternatingMap (wedge M n U)
  natural {U V} i v := by
    have e := ConcreteCategory.congr_hom ((gen M n).naturality i.op) (wedge M n U v)
    exact e.symm.trans (congrArg (fun y => ((gen M n).app (op V)) y) (restriction M n i v))

theorem universal (M : X.Modules) (n : ℕ) : IsExteriorPower M (power M n) n := by
  refine ⟨generator M n, fun F b => ?_⟩
  have iff (f : power M n ⟶ F) :
      (∀ U v, f.app U ((generator M n).app U v) = b.app U v) ↔ eqv M F n f = lift b := by
    constructor
    · intro h
      ext U : 1
      refine wedge_ext M n (U := U.unop) ?_
      intro v
      exact (eqv_app f U.unop (wedge M n U.unop v)).trans ((h _ _).trans (lift_apply b U.unop v).symm)
    · intro he U v
      have e := eqv_app f U (wedge M n U v)
      rw [he, lift_apply] at e
      exact e.symm
  exact ⟨(eqv M F n).symm (lift b), (iff _).mpr (Equiv.apply_symm_apply _ _),
    fun f hf => (eqv M F n).injective (((iff f).mp hf).trans (Equiv.apply_symm_apply _ _).symm)⟩

end MSPN.KV.Wedge
end
end

/-! ## Tensor -/
section
/-! Compare the tensor functor used in the MMP vanishing statement
with the sheafified presheaf tensor used by OAI. -/
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}}

noncomputable def tensorIso (F G : X.Modules) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{0,0,0,0,0} X.toRingedSpace.sheaf).obj F).obj G ≅
      OAI.NumberTheory.Vojta.tensor F G :=
  eqToIso (Stacks.SheafOfModules.Tensor.sheafTensor_obj_obj X.toRingedSpace.sheaf F G)

theorem tensorLineIso (L M : X.Line) :
    Nonempty (((Stacks.SheafOfModules.Tensor.sheafTensor.{0,0,0,0,0}
      X.toRingedSpace.sheaf).obj (sheaf L)).obj (sheaf M) ≅ sheaf (L * M)) := by
  obtain ⟨e⟩ := Geometry.lineMeaning.tensor L M
  exact ⟨tensorIso _ _ ≪≫ e.symm⟩

/-- Change both representatives before applying the line-bundle comparison. -/
theorem tensorLineIso_of_iso {F G : X.Modules} {L M : X.Line}
    (e : F ≅ sheaf L) (d : G ≅ sheaf M) :
    Nonempty (((Stacks.SheafOfModules.Tensor.sheafTensor.{0,0,0,0,0}
      X.toRingedSpace.sheaf).obj F).obj G ≅ sheaf (L * M)) := by
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{0,0,0,0,0} X.toRingedSpace.sheaf
  obtain ⟨c⟩ := tensorLineIso L M
  exact ⟨(T.mapIso e).app G ≪≫ (T.obj (sheaf L)).mapIso d ≪≫ c⟩

end MSPN.KV

end

/-! ## Canonical -/
section
/-! Normalize the canonical-line quantifier in the vanishing premise.
No integrality or connectedness assumption on the scalar extension is used. -/

namespace MSPN.KV
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open SheafCuts
open scoped Classical nonZeroDivisors
noncomputable section

variable {X Y : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ sp k}

local instance extCanon (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives _

/-- A sheaf isomorphism induces an additive isomorphism for the actual
Zariski cohomology groups in the statement. -/
def congrH {F G : X.Modules} (e : F ≅ G) (j : ℕ) : H F j ≃+ H G j where
  toFun := Sheaf.H.map ((underlying X).map e.hom) j
  invFun := Sheaf.H.map ((underlying X).map e.inv) j
  left_inv x := by rw [← Sheaf.H.map_comp_apply, ← (underlying X).map_comp, e.hom_inv_id,
    (underlying X).map_id, Sheaf.H.map_id_apply]
  right_inv x := by rw [← Sheaf.H.map_comp_apply, ← (underlying X).map_comp, e.inv_hom_id,
    (underlying X).map_id, Sheaf.H.map_id_apply]
  map_add' := map_add _

theorem line_cohomology_iff {M N : X.Line} (e : M.Isomorphic N) (j : ℕ) :
    Subsingleton (H (sheaf M) j) ↔ Subsingleton (H (sheaf N) j) := by
  obtain ⟨f⟩ := (Geometry.lineMeaning.iso M N).mp e
  let i := congrH f j
  exact ⟨fun h => i.symm.injective.subsingleton, fun h => i.injective.subsingleton⟩

theorem canonical_iso [CharZero k] [IsIntegral X] [Smooth p] [IsProjective p]
    {ω : X.Line} (h : Canonical p (sheaf ω)) : ω.Isomorphic (Geometry.canonical p) := by
  have : IsProper p := IsProjective.isProper p
  exact (Geometry.lineMeaning.iso _ _).mpr (Comparison.canonical_unique h Comparison.canonical)

theorem twisted_canonical_iff [CharZero k] [IsIntegral X] [Smooth p] [IsProjective p]
    {ω : X.Line} (h : Canonical p (sheaf ω)) (L : X.Line) (g : Y ⟶ X) (j : ℕ) :
    Subsingleton (H (sheaf (g.lineMap (ω * L))) j) ↔
      Subsingleton (H (sheaf (g.lineMap (Geometry.canonical p * L))) j) :=
  line_cohomology_iff (((canonical_iso h).mul (.refl L)).pull g) j

/-- Even when the fiber splits into components, the fixed representative
agrees with the determinant of the relative differential sheaf on Y. -/
theorem canonical_after_pullback [IsIntegral X] [Smooth p] {K : Type} [Field K]
    {g : Y ⟶ X} {q : Y ⟶ sp K} {f : sp K ⟶ sp k} (bc : IsPullback g q p f)
    (L : X.Line) (j : ℕ) :
    Subsingleton (H (sheaf (g.lineMap (Geometry.canonical p * L))) j) ↔
      Subsingleton (H (sheaf (Geometry.canonical q * g.lineMap L)) j) := by
  rw [map_mul]
  exact line_cohomology_iff
    ((Geometry.canonicalSpec.canonical_baseChange bc (Geometry.constRdim p)).symm.mul (.refl _)) j

/-- Vanishing only for the distinguished canonical line, with projectivity
provided as a typeclass so that all geometric comparison lemmas apply. -/
def FixedCanonical : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ sp ℚ) [Smooth p] [IsProjective p],
    ∀ (L N : X.Line), N.GloballyGenerated → Geometry.Big N →
    ∀ (Q : ℕ), 0 < Q → ∀ (c : ℕ) (D : Fin c → X.Line) (s : Fin c → X.Raw)
      (a : Fin c → ℕ), (∀ i, (D i).Reg (s i)) → (∀ i, a i < Q) →
      (∀ x : X, (∏ i, s i x) ∈ (X.Os x)⁰) →
      (∀ x : X, Crossing (Ideal.span {∏ i, s i x})) →
      (L ^ Q).Isomorphic (N * ∏ i, D i ^ a i) →
      ∀ {K : Type} [Field K] {Y : Scheme.{0}} (g : Y ⟶ X)
        (q : Y ⟶ sp K) (f : sp K ⟶ sp ℚ), IsPullback g q p f →
        ∀ j : ℕ, 0 < j → Subsingleton (H (sheaf (g.lineMap (Geometry.canonical p * L))) j)

theorem fixedCanonical_iff : FixedCanonical ↔ MSPN.KawamataViehweg := by
  constructor
  · intro van X hX p sm hp ω L N hω gen big Q hQ c D s a reg lt nz cross eq K hK Y g q f bc j hj
    have : IsProjective p := (Comparison.projective_iff p).mp hp
    exact (twisted_canonical_iff hω L g j).mpr
      (van p L N gen big Q hQ c D s a reg lt nz cross eq g q f bc j hj)
  · intro van X hX p sm hp L N
    have : IsProper p := IsProjective.isProper p
    exact van p ((Comparison.projective_iff p).mpr hp) (Geometry.canonical p) L N
      Comparison.canonical

end
end MSPN.KV
end

/-! ## Annihilation -/
section
/-! A single generically invertible map killing every positive cohomology group.
The same construction works for any line bundle on the projective scheme. -/
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]

/-- A map to the twist by a positive power of N which is invertible
at the generic point should act injectively on positive cohomology. -/
def SectionInjective (J N : X.Line) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : J.toMod.Hom (N ^ n * J).toMod,
    Bijective (f (genericPoint X)) → ∀ i : ℤ, 0 < i → Injective (f.H i)

theorem annihilate (p : X ⟶ sp k) [IsProjective p] (J N : X.Line) (hN : Geometry.Big N) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : J.toMod.Hom (N ^ n * J).toMod,
      Bijective (f (genericPoint X)) ∧ ∀ i : ℤ, 0 < i → f.H i = 0 := by
  have : IsProper p := IsProjective.isProper p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := p)
  let A := g.lineMap (PSpace.O1 ι)
  have va : A.IsVeryAmple p := ⟨ι, inferInstance, g, inferInstance, .refl _⟩
  obtain ⟨m,hm⟩ := (PeriodRelations.Proper.Twists.vanishing_affine p g J.fp).exists
  obtain ⟨s, hs, us⟩ := va.globallyGenerated.pow m (genericPoint X)
  obtain ⟨n,hn,he⟩ := hN.exists_eff_div (A^m)
  obtain ⟨t,ht,ut⟩ := he.exists_section
  let a : J.toMod.Hom (A ^ m * J).toMod := J.toMod.smulMap s hs
  let B := N ^ n / A ^ m
  let b : (A ^ m * J).toMod.Hom (B * (A ^ m * J)).toMod :=
    (A ^ m * J).toMod.smulMap t ht
  refine ⟨n, hn, ?_⟩
  have hprod : N ^ n * J = B * (A ^ m * J) := by
    rw [← mul_assoc, show B * A ^ m = N ^ n from div_mul_cancel _ _]
  rw [hprod]
  refine ⟨b.comp a, ?_, fun i hi => ?_⟩
  · have ha : Bijective (a (genericPoint X)) := us.smul_bijective
    have hb : Bijective (b (genericPoint X)) := ut.smul_bijective
    exact hb.comp ha
  · have hz : Subsingleton ((A ^ m * J).toMod.H i) := hm i hi
    rw [ModSh.Hom.comp_H]
    ext x
    change b.H i (a.H i x) = 0
    rw [Subsingleton.elim (a.H i x) 0, map_zero]

theorem vanishing_of_sectionInjective (p : X ⟶ sp k) [IsProjective p]
    (J N : X.Line) (hN : Geometry.Big N) (inj : SectionInjective J N) :
    ∀ i : ℤ, 0 < i → Subsingleton (J.toMod.H i) := by
  obtain ⟨n,hn,f,hf,h⟩ := annihilate p J N hN
  exact fun i hi => ⟨fun x y => inj n hn f hf i hi (by rw [h i hi]; rfl)⟩

end
end MSPN.KV
end

/-! ## DirectComparison -/
section
open CategoryTheory CategoryTheory.Limits Opposite OAI.NumberTheory.Transcendence
open scoped OAI.NumberTheory.Transcendence.ToposInterop
noncomputable section
namespace MSPN

namespace Godement

variable {X : TopCat.{0}}

local instance localExt (X : TopCat.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives _

abbrev Sky (X : TopCat.{0}) := AbSh.{0,0} (TopSite X)
abbrev fullSite (X : TopCat.{0}) := (TopSite X).yon (⊤ : TopologicalSpace.Opens X)

local instance hasEnough (X : TopCat.{0}) : EnoughInjectives (Sky X) :=
  EnoughInjectives.of_equivalence (TopSite.abEquivTopCat.{0} X).functor

lemma skySplit (I : Sky X) [Injective I] : I.SkySplit := by
  have : Mono (show I ⟶ I.sky from I.coact) := by
    refine ⟨fun {Z} g h he => ?_⟩
    apply AbSh.Hom.ext
    funext p
    apply AddMonoidHom.ext
    intro x
    exact Function.LeftInverse.injective (I.sheets.extract_coact p)
      (congrArg (fun u : Z ⟶ I.sky => u.app p x) he)
  exact ⟨Injective.factorThru (𝟙 I) (show I ⟶ I.sky from I.coact),
    Injective.comp_factorThru (𝟙 I) (show I ⟶ I.sky from I.coact)⟩

variable {A B C : Sky X}

lemma shortExact (f : A ⟶ B) (g : B ⟶ C) (e : f ≫ g = 0)
    (h : (ShortComplex.mk f g e).ShortExact) : AbSh.ShortExact f g := by
  have he (p : (TopSite X).pt) := h.map_of_exact (AbSh.stalkFunctor.{0,0} p)
  exact ⟨fun p => (AddCommGrpCat.mono_iff_injective _).mp (he p).mono_f,
    fun p => (ShortComplex.ab_exact_iff_function_exact _).mp (he p).exact,
    fun p => (AddCommGrpCat.epi_iff_surjective _).mp (he p).epi_g⟩

lemma sky_zero (f : A ⟶ B) (g : B ⟶ C) (h : AbSh.ShortExact f g)
    (hB : B.AcyclicOn (fullSite X)) :
    Subsingleton (A.HOn (fullSite X) 1) ↔ Function.Surjective (g.onSection (fullSite X)) := by
  let U := fullSite X
  constructor
  · intro ha t
    have hsurj := Cx.surj_of_exact_zero ((h.lesOn U).right (show (0 : ℤ) + 1 = 1 from rfl)) ha
    obtain ⟨y,e⟩ := hsurj (C.hZeroOn U t)
    obtain ⟨u,rfl⟩ := (B.hZeroOn U).surjective y
    exact ⟨u,(C.hZeroOn U).injective (by rwa [← g.HOn_hZeroOn])⟩
  · intro hs
    suffices hf : Function.Injective (f.HOn U 1) from
      letI := hB 1 one_pos
      hf.subsingleton
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : (0 : ℤ) + 1 = 1 := rfl
    obtain ⟨y,rfl⟩ := ((h.lesOn U).left e x).mp hx
    obtain ⟨t,rfl⟩ := (C.hZeroOn U).surjective y
    obtain ⟨u,rfl⟩ := hs t
    exact ((h.lesOn U).right e _).mpr ⟨_,g.HOn_hZeroOn U u⟩

lemma sky_succ (f : A ⟶ B) (g : B ⟶ C) (h : AbSh.ShortExact f g)
    (hB : B.AcyclicOn (fullSite X)) (i : ℤ) (hi : 0 < i) :
    Subsingleton (A.HOn (fullSite X) (i+1)) ↔ Subsingleton (C.HOn (fullSite X) i) := by
  let U := fullSite X
  exact ⟨fun ha => Cx.zero_of_exact_zero ((h.lesOn U).right rfl) (hB i hi) ha,
    fun hc => Cx.zero_of_exact_zero ((h.lesOn U).left rfl) hc (hB (i+1) (by omega))⟩

variable {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}

lemma ext_zero (h : T.ShortExact) [Injective T.X₂] :
    Subsingleton (Sheaf.H.{0} T.X₁ 1) ↔
      Function.Surjective (T.g.hom.app (op (⊤ : TopologicalSpace.Opens X))) := by
  have ht := isTerminalTop (α := TopologicalSpace.Opens X)
  constructor
  · intro ha x
    exact Sheaf.H.longSequence_equiv₀_exact₃.{0} h ht x (ha.elim _ _)
  · intro hs
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₁.{0} h x (Subsingleton.elim _ _) (n₀:=0) rfl
    obtain ⟨t,rfl⟩ := (Sheaf.H.equiv₀ T.X₃ ht).symm.surjective y
    obtain ⟨u,rfl⟩ := hs t
    rw [← Sheaf.H.equiv₀_symm_naturality]
    exact (((ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₃'.{0} h 0 1 rfl)) _).mpr ⟨_,rfl⟩

lemma ext_succ (h : T.ShortExact) [Injective T.X₂] (i : ℕ) :
    Subsingleton (Sheaf.H.{0} T.X₁ (i+2)) ↔ Subsingleton (Sheaf.H.{0} T.X₃ (i+1)) := by
  constructor
  · intro ha
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₃.{0} h x rfl (ha.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]
  · intro hc
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₁.{0} h x (Subsingleton.elim _ _) (n₀:=i+1) rfl
    rw [hc.elim y 0, map_zero]

lemma compare_step (S : ShortComplex (Sky X)) (hS : S.ShortExact) (n : ℕ)
    [Injective S.X₂]
    (ih : Subsingleton (S.X₃.HOn (fullSite X) (↑n+1)) ↔
      Subsingleton (Sheaf.H.{0} ((TopSite.abEquivTopCat.{0} X).functor.obj S.X₃) (n+1))) :
    Subsingleton (S.X₁.HOn (fullSite X) (↑n+1+1)) ↔
      Subsingleton (Sheaf.H.{0} ((TopSite.abEquivTopCat.{0} X).functor.obj S.X₁) (n+2)) := by
    let F := TopSite.abEquivTopCat.{0} X
    have : Injective (S.map F.functor).X₂ := (F.map_injective_iff S.X₂).mpr inferInstance
    have h := shortExact S.f S.g S.zero hS
    have o := sky_succ S.f S.g h ((skySplit S.X₂).acyclicOn _) (↑n+1) (by omega)
    have m := ext_succ (T := S.map F.functor) (hS.map_of_exact F.functor) n
    exact o.trans (ih.trans m.symm)

lemma subsingleton_top_iff (A : Sky X) (n : ℕ) :
    Subsingleton (A.HOn (fullSite X) (↑n+1)) ↔
    Subsingleton (Sheaf.H.{0} ((TopSite.abEquivTopCat.{0} X).functor.obj A) (n+1)) := by
  induction n generalizing A with
  | zero =>
    let I : InjectivePresentation A := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    let F := TopSite.abEquivTopCat.{0} X
    have : Injective (S.map F.functor).X₂ := (F.map_injective_iff I.J).mpr I.injective
    exact (sky_zero _ _ (shortExact _ _ _ hS) ((skySplit I.J).acyclicOn _)).trans
      (ext_zero (hS.map_of_exact F.functor)).symm
  | succ n ih =>
    let I : InjectivePresentation A := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    rw [Nat.cast_succ]
    exact compare_step S hS n (ih S.X₃)

end Godement

open Godement
attribute [local instance] localExt in
theorem acyclic_iff_sheafH {X : TopCat.{0}} (A : AbSh.{0,0} (TopSite X)) :
    A.Acyclic ↔ ∀ i : ℕ, 0 < i →
      Subsingleton (Sheaf.H.{0} ((TopSite.abEquivTopCat.{0} X).functor.obj A) i) := by
  rw [← AbSh.acyclicOn_top_iff]
  constructor
  · rintro h (_|n) hn
    · omega
    exact (subsingleton_top_iff A n).mp (h _ (by omega))
  · intro h i hi
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = (n:ℤ)+1 := ⟨(i-1).toNat, by omega⟩
    exact (subsingleton_top_iff A n).mpr (h _ (by omega))

end MSPN
end
end

/-! ## BaseChangeMV -/
section
/-! Flat base change for Godement cohomology is local on the source. -/
noncomputable section
open TopologicalSpace
namespace OAI.NumberTheory.Transcendence
namespace CxSh.Arrow

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {A : CxSh.{0,0} (TopSite X)} {B : CxSh.{0,0} (TopSite Y)}
  [A.Scalar R] [B.Scalar S] {u : A.Arrow B}

def OpenBC (σ : R →+* S) (u : A.Arrow B) (P : Opens X) : Prop :=
  (u.onOpen (U := P) le_rfl).HBC σ

lemma OpenBC.sup (hu : u.Semilinear σ) (hs : σ.Flat) {P Q : Opens X}
    (hP : OpenBC σ u P) (hQ : OpenBC σ u Q) (hI : OpenBC σ u (P ⊓ Q)) :
    OpenBC σ u (P ⊔ Q) := by
  have hPQ := (Cx.MapDevissage.hbc hs).prodGood
    (hu.onOpen (U := P) le_rfl) (hu.onOpen (U := Q) le_rfl) hP hQ
  refine (A.shortExact_sup P Q).left_hbc
    (B.shortExact_sup (u.base.invOpen P) (u.base.invOpen Q)) hs
    (Cx.prod.linear_lift (A.linear_resOpen _) (A.linear_resOpen _))
    (Cx.MV.linear_diff (A.linear_resOpen _) (A.linear_resOpen _))
    (Cx.prod.linear_lift (B.linear_resOpen _) (B.linear_resOpen _))
    (Cx.MV.linear_diff (B.linear_resOpen _) (B.linear_resOpen _))
    ?_ ?_ (hu.onOpen (U := P ⊔ Q) le_rfl) hPQ hI
  · rfl
  · ext i x : 1
    exact (map_sub ((u.onOpen (U := P ⊓ Q) le_rfl).f i)
      ((A.resOpen (U' := P ⊓ Q) (U := P) inf_le_left).f i (Cx.prod.fst x))
      ((A.resOpen (U' := P ⊓ Q) (U := Q) inf_le_right).f i (Cx.prod.snd x))).symm

lemma OpenBC.global (hu : u.Semilinear σ) (h : OpenBC σ u ⊤) :
    u.rg.HBC σ := by
  apply (Cx.Hom.hbc_iff_square hu.rg (hu.onOpen (U := ⊤) le_rfl)
    (A.linear_topRes ⊤) (B.linear_topRes ⊤)
    A.topRes_qiso B.topRes_qiso (u.onOpen_topRes (U := ⊤) le_rfl).symm).mpr
  exact h

end CxSh.Arrow
end OAI.NumberTheory.Transcendence
end
end

/-! ## Projective -/
section
/-! Change homogeneous coordinates, change the coefficient ring by the canonical
universe equivalence, and transport a projective embedding to the Stacks model. -/
noncomputable section

namespace MSPN.KV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι κ : Type}

private def renameGrade (e : ι ≃ κ) :
    MvPolynomial.homogeneousSubmodule ι ℤ →+*ᵍ
      MvPolynomial.homogeneousSubmodule κ ℤ where
  toRingHom := (MvPolynomial.renameEquiv ℤ e).toRingEquiv.toRingHom
  map_mem := by
    intro n x hx
    exact hx.rename_isHomogeneous

private theorem renameIrrelevant (e : ι ≃ κ) :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule κ ℤ) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι ℤ)).map
        (renameGrade e) := by
  apply (HomogeneousIdeal.irrelevant_le _).2
  intro n hn x hx
  let y := (MvPolynomial.renameEquiv ℤ e).symm x
  have hy : y ∈ MvPolynomial.homogeneousSubmodule ι ℤ n := hx.rename_isHomogeneous
  have he : renameGrade e y = x := (MvPolynomial.renameEquiv ℤ e).apply_symm_apply x
  rw [← he]
  exact Ideal.mem_map_of_mem (renameGrade e) (HomogeneousIdeal.mem_irrelevant_of_mem _ hn hy)

def reindexPSpace (e : ι ≃ κ) : PSpace ι ≅ PSpace κ := by
  refine ⟨Proj.map (renameGrade e.symm) (renameIrrelevant e.symm),
    Proj.map (renameGrade e) (renameIrrelevant e), ?_, ?_⟩
  · have eq : (renameGrade e.symm).comp (renameGrade e) =
        GradedRingHom.id (MvPolynomial.homogeneousSubmodule ι ℤ) :=
      GradedRingHom.ext fun x => (MvPolynomial.renameEquiv ℤ e).symm_apply_apply x
    exact (Proj.map_comp _ _ (renameIrrelevant e) (renameIrrelevant e.symm)).symm.trans
      (by simp only [eq, Proj.map_id, PSpace])
  · have eq : (renameGrade e).comp (renameGrade e.symm) =
        GradedRingHom.id (MvPolynomial.homogeneousSubmodule κ ℤ) :=
      GradedRingHom.ext fun x => (MvPolynomial.renameEquiv ℤ e).apply_symm_apply x
    exact (Proj.map_comp _ _ (renameIrrelevant e.symm) (renameIrrelevant e)).symm.trans
      (by simp only [eq, Proj.map_id, PSpace])

variable {X S : Scheme.{0}} {n : ℕ}

def projectiveSpaceIso (S : Scheme.{0}) (e : ι ≃ Fin (n + 1)) :
    S ⨯ PSpace ι ≅ projectiveSpaceOver n S :=
  (prod.mapIso (Iso.refl S) (reindexPSpace e ≪≫ projectiveSpaceIntegralIso n)) ≪≫
    prodIsoPullback S (projectiveSpaceAtUniverse n)

theorem projectiveSpaceIso_over (S : Scheme.{0}) (e : ι ≃ Fin (n + 1)) :
    (projectiveSpaceIso S e).hom ≫ (projectiveSpaceOver n S ↘ S) = prod.fst := by
  change (projectiveSpaceIso S e).hom ≫ pullback.fst _ _ = _
  simp [projectiveSpaceIso]

/-- The conclusion is the unfolded Stacks H-projectivity predicate. -/
theorem stacks_projective [Nonempty X] (p : X ⟶ S) [IsProjective p] :
    ∃ n : ℕ, ∃ i : X ⟶ projectiveSpaceOver n S,
      IsClosedImmersion i ∧ i ≫ (projectiveSpaceOver n S ↘ S) = p := by
  obtain ⟨ι, fin, b, hb⟩ := IsProjective.embedding (f := p)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,_⟩ := PSpace.exists_mem_chart (b x)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := ι)).ne'
  let e : ι ≃ Fin (n+1) := (Finite.equivFin ι).trans (finCongr hn)
  refine ⟨n, prod.lift p b ≫ (projectiveSpaceIso S e).hom, inferInstance, ?_⟩
  rw [Category.assoc, projectiveSpaceIso_over, prod.lift_fst]

end MSPN.KV

end
end

/-! ## CanonicalBoundary -/
section
/-! Height-one calculation for the fractional boundary in MSPN.KawamataViehweg.
We use Mathlib's order of vanishing, the length of the local principal quotient. -/
namespace MSPN.KV
open OAI.NumberTheory.Vojta IsLocalRing
open scoped nonZeroDivisors
noncomputable section

variable {R : Type} [CommRing R] [IsLocalRing R] {c Q : ℕ}

theorem crossing_height_one {I : Ideal R} (hd : ringKrullDim R = 1)
    (h : Crossing I) : I = ⊤ ∨ I = maximalIdeal R := by
  obtain ⟨ι, hf, z, _, hz, hcard, n, i, hi, rfl⟩ := h
  rw [hd] at hcard
  have hc : Nat.card ι = 1 := by exact_mod_cast hcard.symm
  have hn : n ≤ 1 := by simpa [hc] using Nat.card_le_card_of_injective i hi
  have : Subsingleton ι := (Nat.card_eq_one_iff_unique.mp hc).1
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · left
    simp
  · right
    have he : Set.range z = {z (i 0)} := by
      ext r
      exact ⟨fun ⟨u, hu⟩ => hu ▸ congrArg z (Subsingleton.elim u (i 0)),
        fun hu => ⟨i 0, (Set.mem_singleton_iff.mp hu).symm⟩⟩
    rw [hz, he, Fin.prod_univ_one]

omit [IsLocalRing R] in
theorem ord_prod {ι : Type} (u : ι → R) (t : Finset ι) (nz : (∏ i ∈ t, u i) ∈ R⁰) :
    Ring.ord R (∏ i ∈ t, u i) = ∑ i ∈ t, Ring.ord R (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, mul_mem_nonZeroDivisors] at nz
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Ring.ord_mul R nz.2, ih nz.2]

theorem ord_sum_le_one {u : Fin c → R} (hd : ringKrullDim R = 1)
    (nz : (∏ i, u i) ∈ R⁰) (h : Crossing (Ideal.span {∏ i, u i})) :
    ∑ i, Ring.ord R (u i) ≤ 1 := by
  rw [← ord_prod u _ nz]
  rcases crossing_height_one hd h with e | e
  · rw [Ring.ord_of_isUnit (Ideal.span_singleton_eq_top.mp e)]
    exact zero_le_one
  · apply le_of_eq
    rw [Ring.ord, e, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom,
      ← Ideal.isMaximal_def]
    infer_instance

theorem ord_sum_nat_le_one {u : Fin c → R} (hd : ringKrullDim R = 1)
    (nz : (∏ i, u i) ∈ R⁰) (h : Crossing (Ideal.span {∏ i, u i})) :
    ∑ i, (Ring.ord R (u i)).toNat ≤ 1 := by
  have b := ord_sum_le_one hd nz h
  have ne : (∑ i, Ring.ord R (u i)) ≠ ⊤ := (lt_of_le_of_lt b (by simp)).ne
  rw [← ENat.toNat_sum (ENat.sum_ne_top.mp ne)]
  simpa using ENat.toNat_le_toNat b (by simp)

/-- Multiplicities are the true orders of the sections, including order zero
for units. The estimate is strict even if there are no sections. -/
theorem boundary_weight_lt {u : Fin c → R} (hd : ringKrullDim R = 1)
    (nz : (∏ i, u i) ∈ R⁰) (h : Crossing (Ideal.span {∏ i, u i}))
    (hQ : 0 < Q) {a : Fin c → ℕ} (ha : ∀ i, a i < Q) :
    ∑ i, a i * (Ring.ord R (u i)).toNat < Q := by
  calc
    _ ≤ ∑ i, (Q-1) * (Ring.ord R (u i)).toNat := by
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (ha i))
    _ = (Q-1) * ∑ i, (Ring.ord R (u i)).toNat := (Finset.mul_sum ..).symm
    _ ≤ (Q-1) * 1 := Nat.mul_le_mul_left _ (ord_sum_nat_le_one hd nz h)
    _ < Q := by omega

/-- At each height-one point, subtracting the fractional correction from
the coefficient A of the line divisor leaves A as the round-up. -/
theorem roundUp_at_height_one {u : Fin c → R} (hd : ringKrullDim R = 1)
    (nz : (∏ i, u i) ∈ R⁰) (h : Crossing (Ideal.span {∏ i, u i}))
    (hQ : 0 < Q) {a : Fin c → ℕ} (ha : ∀ i, a i < Q) (A : ℤ) :
    ⌈(A : ℚ) - ∑ i, ((a i : ℚ) / Q) * (Ring.ord R (u i)).toNat⌉ = A := by
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, Int.ceil_eq_iff]
  constructor
  · apply sub_lt_sub_left
    apply (div_lt_one (by exact_mod_cast hQ : (0 : ℚ) < Q)).mpr
    exact_mod_cast boundary_weight_lt hd nz h hQ ha
  · exact sub_le_self _ (by positivity)

/-- The single integral divisor cut out by the weighted product has
the sum of the expected multiplicities. -/
theorem ord_weighted_prod {u : Fin c → R} (hd : ringKrullDim R = 1)
    (nz : (∏ i, u i) ∈ R⁰) (h : Crossing (Ideal.span {∏ i, u i})) (a : Fin c → ℕ) :
    Ring.ord R (∏ i, u i ^ a i) = ↑(∑ i, a i * (Ring.ord R (u i)).toNat) := by
  have hu (i) : u i ∈ R⁰ := by
    have e := Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i)
    exact (mul_mem_nonZeroDivisors.mp (e.symm ▸ nz)).1
  have np : (∏ i, u i ^ a i) ∈ R⁰ :=
    Finset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _) (fun i _ => pow_mem (hu i) _)
  have hb : (∑ i, Ring.ord R (u i)) ≠ ⊤ :=
    (lt_of_le_of_lt (ord_sum_le_one hd nz h) (by simp)).ne
  rw [ord_prod _ _ np, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Ring.ord_pow (hu i), nsmul_eq_mul, Nat.cast_mul,
      ENat.natCast_toNat (ENat.sum_ne_top.mp hb i hi)]

open AlgebraicGeometry OAI.NumberTheory.Transcendence

/-- An arbitrary integral coefficient function A on the codimension-one points
is recovered by round-up after subtracting the fractional boundary. -/
theorem roundUp_stalks {X : Scheme.{0}} (s : Fin c → X.Raw)
    (nz : ∀ x : X, (∏ i, s i x) ∈ (X.Os x)⁰)
    (h : ∀ x : X, Crossing (Ideal.span {∏ i, s i x}))
    (hQ : 0 < Q) {a : Fin c → ℕ} (ha : ∀ i, a i < Q)
    (A : {x : X // ringKrullDim (X.Os x) = 1} → ℤ) :
    (fun x : {x : X // ringKrullDim (X.Os x) = 1} =>
      ⌈(A x : ℚ) - ∑ i, ((a i : ℚ) / Q) * (Ring.ord (X.Os x.val) (s i x.val)).toNat⌉) = A := by
  funext x
  exact roundUp_at_height_one (u := fun i => s i x.val) x.property
    (nz x.val) (h x.val) hQ ha (A x)

/-- The correction can be represented by one actual section of L^Q/N.
It is supported on the original reduced crossing divisor and has order
strictly less than Q at every prime divisor. -/
theorem exists_correction {X : Scheme.{0}} {L N : X.Line} {D : Fin c → X.Line}
    (s : Fin c → X.Raw) (reg : ∀ i, (D i).Reg (s i))
    (nz : ∀ x : X, (∏ i, s i x) ∈ (X.Os x)⁰)
    (h : ∀ x : X, Crossing (Ideal.span {∏ i, s i x}))
    (hQ : 0 < Q) {a : Fin c → ℕ} (ha : ∀ i, a i < Q)
    (iso : (L ^ Q).Isomorphic (N * ∏ i, D i ^ a i)) :
    ∃ t : X.Raw, (L ^ Q / N).Reg t ∧ (∀ x : X, t x ∈ (X.Os x)⁰) ∧
      (∀ x : X, IsUnit (∏ i, s i x) → IsUnit (t x)) ∧
      (∀ x : X, ringKrullDim (X.Os x) = 1 → Ring.ord (X.Os x) (t x) < Q) := by
  have e : (∏ i, D i ^ a i).Isomorphic (L ^ Q / N) := by
    have e := iso.symm.mul (LineBundle.Isomorphic.refl N⁻¹)
    rwa [mul_comm N, mul_assoc, mul_inv_cancel, mul_one, ← div_eq_mul_inv] at e
  obtain ⟨v, hv⟩ := LineBundle.isomorphic_iff.mp e
  have hvx (x : X) : IsUnit (v.val x) := Pi.isUnit_iff.mp v.isUnit x
  refine ⟨v.val * ∏ i, s i ^ a i, ?_, ?_, ?_, ?_⟩
  · rw [← hv, LineBundle.reg_principalLine_mul]
    exact LineBundle.reg_prod fun i _ => (reg i).pow _
  · intro x
    simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
    apply mul_mem (hvx x).mem_nonZeroDivisors
    refine Finset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _) (fun i _ => pow_mem ?_ _)
    have e := Finset.mul_prod_erase Finset.univ (fun i => s i x) (Finset.mem_univ i)
    exact (mul_mem_nonZeroDivisors.mp (e.symm ▸ nz x)).1
  · intro x hx
    simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
    refine (hvx x).mul (Finset.prod_induction _ _ (fun _ _ => IsUnit.mul)
      isUnit_one (fun i _ => ?_))
    exact (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun i => s i x) (Finset.mem_univ i)) hx).pow _
  · intro x hd
    simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
    rw [Ring.ord_mul_of_isUnit_left (hvx x),
      ord_weighted_prod (u := fun i => s i x) hd (nz x) (h x) a]
    exact_mod_cast boundary_weight_lt (u := fun i => s i x) hd (nz x) (h x) hQ ha

end
end MSPN.KV
end

/-! ## BaseChangeGodement -/
section
/-! Flat base change for quasi-coherent module cohomology. -/
noncomputable section
open TopologicalSpace CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
namespace ModSh.Map
variable {X Y : Scheme.{0}} {M : ModSh.{0,0,0} X.𝒪} {N : ModSh.{0,0,0} Y.𝒪}
  {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {f : X ⟶ Sp R} {g : Y ⟶ Sp S} {p : Y ⟶ X}

theorem isBC_H_flat [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsPullback p g f (Sp.map σ)) (u : Map p.map𝒪 M N)
    (hσ : σ.Flat) (hm : M.QC) (hn : N.QC) (hu : u.IsBC) (i : ℤ) :
    letI := M.scalar f.spSections
    letI := N.scalar g.spSections
    OAI.NumberTheory.Transcendence.IsBC σ (u.H i) := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have hs := u.semilinear_arrow (Scheme.Hom.liesOver_spSections h.w)
  have hd : CxSh.Arrow.OpenBC σ (u.arrow.single 0) ⊤ := by
    refine QC.mv_binary (CxSh.Arrow.OpenBC σ (u.arrow.single 0))
      isCompact_univ isQuasiSeparated_univ ?_ ?_
    · intro V _ hV
      apply AbSh.Arrow.hbc_singleOn hs (u.arrow.base.pieceInvOpen V)
      intro j
      by_cases hj : j = 0
      · subst j
        let := Module.compHom (M.Sec V) (f.spSec V)
        let := Module.compHom (N.Sec (p ⁻¹ᵁ V)) (g.spSec (p ⁻¹ᵁ V))
        have he := u.isBC_app_affine h hV (fun x _ => hm x) (fun y _ => hu y)
        exact IsBC.of_equiv_square he
          (M.ab.hZeroOnLinear R ((TopSite X).yon V))
          (N.ab.hZeroOnLinear S ((TopSite Y).yon (p ⁻¹ᵁ V)))
          (fun x => (u.HOn_hZeroOn (u.arrow.base.pieceInvOpen V) x).symm)
      have := (hm.acyclicOn hV).subsingleton hj
      have : Subsingleton (N.ab.HOn ((TopSite Y).yon (u.arrow.base.invOpen V)) j) :=
        (hn.acyclicOn (QC.affine_base_change h hV)).subsingleton hj
      exact IsBC.of_subsingleton ..
    · intro P Q hP hQ hPQ
      exact CxSh.Arrow.OpenBC.sup (hs.single 0) hσ hP hQ hPQ
  exact (CxSh.Arrow.OpenBC.global (hs.single 0) hd).isBC i

end ModSh.Map
end OAI.NumberTheory.Transcendence
end
end

/-! ## BaseChangeLine -/
section
/-! Vanishing of line-bundle cohomology both ascends and descends along a field extension. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta

namespace MSPN
variable {X Y : Scheme.{0}} {k K : Type} [Field k] [Field K]
  {p : X ⟶ sp k} {q : Y ⟶ sp K} {g : Y ⟶ X} {f : sp K ⟶ sp k}

private theorem isBC_iff_zero {σ : k →+* K} {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module K N] {u : M → N} (hu : IsBC σ u) :
    Subsingleton N ↔ Subsingleton M := by
  let := σ.toAlgebra
  constructor
  · intro hz
    exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right k K).mp
      hu.equiv.injective.subsingleton
  · intro hz
    exact hu.subsingleton_target

theorem line_baseChange_zero_iff (hp : Projective p) (bc : IsPullback g q p f)
    (L : X.Line) (j : ℤ) :
    Subsingleton ((g.lineMap L).toMod.H j) ↔ Subsingleton (L.toMod.H j) := by
  have := (Comparison.projective_iff p).mp hp
  have := IsProjective.isProper p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := quasiSeparatedSpace_of_quasiSeparated p
  let σ := Sp.pre f
  have hσ : σ.Flat := by
    let := σ.toAlgebra
    exact inferInstanceAs (Module.Flat k K)
  have hb : IsPullback g q p (Sp.map σ) := by rw [Sp.map_pre]; exact bc
  let := L.toMod.scalar p.spSections
  let := (g.lineMap L).toMod.scalar q.spSections
  exact isBC_iff_zero (ModSh.Map.isBC_H_flat hb (g.map𝒪.mapLine L) hσ
    L.qc (g.lineMap L).qc (g.map𝒪.isBC_mapLine L) j)

theorem line_baseChange_acyclic_iff (hp : Projective p) (bc : IsPullback g q p f)
    (L : X.Line) : (g.lineMap L).toMod.Acyclic ↔ L.toMod.Acyclic :=
  ⟨fun h j hj => (line_baseChange_zero_iff hp bc L j).mp (h _ hj),
    fun h j hj => (line_baseChange_zero_iff hp bc L j).mpr (h _ hj)⟩
end MSPN
end
end

/-! ## BaseChange -/
section
/-! Arbitrary-extension vanishing for the exact sheaf cohomology used in MSPN. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

namespace MSPN
open SheafCuts
variable {X Y : Scheme.{0}} {k K : Type} [Field k] [Field K]
  {p : X ⟶ sp k} {q : Y ⟶ sp K} {g : Y ⟶ X} {f : sp K ⟶ sp k}

theorem line_acyclic_iff (L : X.Line) :
    L.toMod.Acyclic ↔ ∀ j : ℕ, 0 < j → Subsingleton (H (sheaf L) j) :=
  acyclic_iff_sheafH (X := TopCat.of X) L.toMod.ab

theorem line_vanishing_baseChange_iff (hp : Projective p) (bc : IsPullback g q p f)
    (L : X.Line) :
    (∀ j : ℕ, 0 < j → Subsingleton (H (sheaf (g.lineMap L)) j)) ↔
    (∀ j : ℕ, 0 < j → Subsingleton (H (sheaf L) j)) := by
  rw [← line_acyclic_iff, ← line_acyclic_iff, line_baseChange_acyclic_iff hp bc]

end MSPN
end
end

/-! ## Reduction -/
section
/-! Reduction to a single multiplication map on the original scheme.
No extension field, choice of canonical sheaf, or derived category is needed
in the remaining injectivity problem. -/
noncomputable section
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors

variable {X : Scheme.{0}} [IsIntegral X]

/-- Positivity data separated from bigness. -/
structure RootData (L N : X.Line) where
  generated : N.GloballyGenerated
  Q : ℕ
  pos : 0 < Q
  c : ℕ
  D : Fin c → X.Line
  s : Fin c → X.Raw
  a : Fin c → ℕ
  reg : ∀ i, (D i).Reg (s i)
  lt : ∀ i, a i < Q
  nz : ∀ x : X, (∏ i, s i x) ∈ (X.Os x)⁰
  cross : ∀ x : X, Crossing (Ideal.span {∏ i, s i x})
  power : (L ^ Q).Isomorphic (N * ∏ i, D i ^ a i)

variable {L N : X.Line}

/-- Scaling the entire root presentation leaves the fractional boundary unchanged. -/
def RootData.scale (h : RootData L N) (n : ℕ) (hn : 0 < n) : RootData L (N ^ n) where
  generated := h.generated.pow n
  Q := h.Q * n
  pos := Nat.mul_pos h.pos hn
  c := h.c
  D := h.D
  s := h.s
  a i := h.a i * n
  reg := h.reg
  lt i := Nat.mul_lt_mul_of_pos_right (h.lt i) hn
  nz := h.nz
  cross := h.cross
  power := by
    have e := h.power.pow n
    rw [mul_pow, ← Finset.prod_pow] at e
    simpa only [pow_mul] using e

def SingleStep (J N : X.Line) : Prop :=
  ∀ f : J.toMod.Hom (N * J).toMod, Bijective (f (genericPoint X)) →
    ∀ i : ℤ, 0 < i → Injective (f.H i)

/-- A semiampleness injectivity statement without any bigness requirement. -/
def SemiampleInjectivity : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ sp ℚ) [Smooth p] [IsProjective p]
    {L N : X.Line}, RootData L N → SingleStep (Geometry.canonical p * L) N

/-- The part of injectivity sufficient for the application. -/
def BigInjectivity : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ sp ℚ) [Smooth p] [IsProjective p]
    {L N : X.Line}, RootData L N → Geometry.Big N → SingleStep (Geometry.canonical p * L) N

theorem kawamata_of_bigInjectivity (inj : BigInjectivity) : MSPN.KawamataViehweg := by
  apply fixedCanonical_iff.mp
  intro X hX p sm hp L N gen big Q hQ c D s a reg lt nz cross eq K hK Y g q f bc
  let h : RootData L N := ⟨gen,Q,hQ,c,D,s,a,reg,lt,nz,cross,eq⟩
  have hi : SectionInjective (Geometry.canonical p * L) N :=
    fun n hn => inj p (h.scale n hn) (big.pow hn)
  have hz := vanishing_of_sectionInjective p _ _ big hi
  exact (line_acyclic_iff _).mp
    ((line_baseChange_acyclic_iff ((Comparison.projective_iff p).mpr hp) bc _).mpr hz)

theorem kawamata_of_semiample (inj : SemiampleInjectivity) : MSPN.KawamataViehweg :=
  kawamata_of_bigInjectivity (by
    intro X hX p sm hp L N h _
    exact inj p h)

theorem bigInjectivity_iff : BigInjectivity ↔ MSPN.KawamataViehweg := by
  refine ⟨kawamata_of_bigInjectivity, ?_⟩
  intro kv X hX p sm hp L N h big f _ i hi
  have hv := fixedCanonical_iff.mpr kv p L N h.generated big h.Q h.pos h.c h.D h.s h.a
    h.reg h.lt h.nz h.cross h.power (𝟙 X) p (𝟙 _) (IsPullback.id_horiz p)
  have hz := (line_baseChange_acyclic_iff ((Comparison.projective_iff p).mpr hp)
    (IsPullback.id_horiz p) (Geometry.canonical p * L)).mp ((line_acyclic_iff _).mpr hv)
  have : Subsingleton ((Geometry.canonical p * L).toMod.H i) := hz i hi
  exact fun _ _ _ => Subsingleton.elim _ _

end MSPN.KV
end
end

/-! ## Components -/
section
/-! A smooth proper scheme over a field may split after base change.
Acyclicity of a line bundle can be checked on its integral clopen components. -/

noncomputable section
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence

theorem acyclic_disjoint_cover {T : Type} [TopologicalSpace T] (F : AbSh (TopSite T))
    {ι : Type} [Finite ι] (P : ι → Opens T) (cov : (⨆ j, P j) = ⊤)
    (disj : ∀ j k, j ≠ k → P j ⊓ P k = ⊥)
    (h : ∀ j, F.AcyclicOn ((TopSite T).yon (P j))) : F.Acyclic := by
  classical
  let := Fintype.ofFinite ι
  let A := F.single 0
  intro i hi
  have aux (s : Finset ι) : Subsingleton ((A.openCx (s.sup P)).H i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact A.vanishes_bot i
    | @insert j s hj ih =>
      rw [Finset.sup_insert]
      refine A.vanishes_sup _ _ _ (h j i hi) ih ?_
      have eq : P j ⊓ s.sup P = ⊥ := by
        rw [Finset.sup_inf_distrib_left, Finset.sup_eq_bot_iff]
        exact fun k hk => disj j k (fun e => hj (e.symm ▸ hk))
      rw [eq]
      exact A.vanishes_bot _
  have := aux Finset.univ
  rw [show Finset.univ.sup P = ⊤ by simpa [Finset.sup_eq_iSup] using cov] at this
  exact (A.topRes_qiso i).1.subsingleton

theorem acyclic_of_components {k : Type} [Field k] {Y : Scheme.{0}}
    (q : Y ⟶ Sp k) [Smooth q] [IsProper q] (L : Y.Line)
    (h : ∀ U : Y.Opens, IsClosedImmersion U.ι → IsIntegral U →
      (U.ι.lineMap L).toMod.Acyclic) : L.toMod.Acyclic := by
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := QuasiCompact.compactSpace_of_compactSpace q
  have : AlgebraicGeometry.IsNoetherian Y := {}
  have := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := Y)
  let I := irreducibleComponents Y
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have cl (c : I) := q.isClopen_component_of_smooth c.property
  let O (c : I) : Y.Opens := ⟨_, (cl c).isOpen⟩
  refine acyclic_disjoint_cover L.toMod.ab O ?_ ?_ ?_
  · refine top_unique (fun x _ => ?_)
    let c : I := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
    exact Opens.mem_iSup.mpr ⟨c, mem_irreducibleComponent⟩
  · intro c d ne
    refine bot_unique (fun x hx => ?_)
    exact (ne (Subtype.ext
      ((Scheme.connectedComponent_eq q.isDomain_os c.property hx.1).symm.trans
        (Scheme.connectedComponent_eq q.isDomain_os d.property hx.2)))).elim
  · intro c
    let U := O c
    have closed : IsClosedImmersion U.ι := .of_isPreimmersion _ (U.range_ι.symm ▸ (cl c).isClosed)
    have : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp c.property.1
    have integral : IsIntegral U := (U.ι ≫ q).isIntegral_of_smooth
    exact ((U.ι.map𝒪.mapLine L).acyclicOn_iff_open U.ι.isOpenEmbedding
      U.range_ι (fun x => U.ι.bijective_mapOs x)).mpr (h U closed integral)

end MSPN.KV

end
end

/-! ## Boundary -/
section
/-! Transport the actual equation of the reduced boundary through field extension
and smooth restriction. No integrality hypothesis is needed upstairs. -/
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry Scheme.IdealSheafData
open scoped Classical nonZeroDivisors

variable {X Y Z : Scheme.{0}} {K : Type} [Field K]
  {p : X ⟶ sp ℚ} [Smooth p] [IsProjective p]
  {g : Y ⟶ X} {q : Y ⟶ sp K} {f : sp K ⟶ sp ℚ}
  {L N : X.Line}

theorem RootData.smoothPull (d : RootData L N) (bc : IsPullback g q p f)
    (i : Z ⟶ Y) [Smooth i] :
    Nonempty (RootData ((i ≫ g).lineMap L) ((i ≫ g).lineMap N)) := by
  have : IsProper p := IsProjective.isProper p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have reg : (∏ j, d.D j).Reg (∏ j, d.s j) :=
    LineBundle.reg_prod (fun j _ => d.reg j)
  obtain ⟨I,hI⟩ := exists_ideal_line reg
  have c : Cuts I (∏ j, d.D j) (∏ j, d.s j) := ⟨reg,hI⟩
  have src : ParameterSNC I := by
    intro x
    rw [hI, Finset.prod_apply]
    exact d.cross x
  obtain ⟨snc, eq⟩ := (parameterSNC_iff p).mp src
  have tgt := (snc.baseChange bc).precomp i
  have ce := c.comap (i ≫ g)
  have e : I.comap (i ≫ g) = boundaryIdeal (i ⁻¹' (g ⁻¹' (I.support : Set X))) := by
    rw [boundaryIdeal_comap, snc.boundaryIdeal_baseChange bc, ← eq, comap_comp]
  simp only [e, map_prod] at ce
  refine ⟨⟨d.generated.pull (i ≫ g), d.Q, d.pos, d.c,
    fun j => (i ≫ g).lineMap (d.D j), fun j => (i ≫ g).rawMap (d.s j), d.a,
    fun j => (d.reg j).pull (i ≫ g), d.lt, ?_, ?_, ?_⟩⟩
  · intro z
    simpa only [Finset.prod_apply] using ce.regular tgt.isCartier z
  · intro z
    have hz := tgt.parameterSNC z
    rw [ce.stalk, Finset.prod_apply] at hz
    exact hz
  · simpa only [map_mul, map_pow, map_prod] using d.power.pull (i ≫ g)

theorem RootData.onOpen (d : RootData L N) (bc : IsPullback g q p f)
    (U : Y.Opens) :
    Nonempty (RootData ((U.ι ≫ g).lineMap L) ((U.ι ≫ g).lineMap N)) :=
  d.smoothPull bc U.ι

end MSPN.KV

end

/-! ## OrderSupport -/
section
/-! The divisor of an everywhere regular section. Its coefficients are the
orders in codimension one. The finite support proof uses only the irreducible
components of the zero scheme and applies without ambient integrality. -/

noncomputable section
namespace MSPN.KV
open AlgebraicGeometry TopologicalSpace
open Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

variable {X : Scheme.{0}}

theorem prime_coheight (P : PrimeDivisor X) : Order.coheight P.genericPoint = 1 :=
  (coheight_eq_codimension_closureSingleton _).trans P.codimension_closureSingleton_genericPoint

theorem prime_stalk_dimension (P : PrimeDivisor X) : ringKrullDim (X.Os P.genericPoint) = 1 := by
  have e : ringKrullDim (X.Os P.genericPoint) = Order.coheight P.genericPoint :=
    ringKrullDim_stalk_eq_coheight P.genericPoint
  rw [e, prime_coheight, WithBot.coe_one]

private theorem primeDeterminedByPoint :
    Function.Injective (PrimeDivisor.genericPoint (X := X)) := by
  have le (P Q : PrimeDivisor X) (eq : P.genericPoint = Q.genericPoint) :
      P.idealSheaf ≤ Q.idealSheaf := by
    have := P.integral
    have := Q.integral
    apply le_iff_support.mpr
    intro x hx
    obtain ⟨y, rfl⟩ := Q.idealSheaf.range_subschemeι.ge hx
    have mem : Q.genericPoint ∈ P.idealSheaf.support := by
      rw [← eq]
      exact P.idealSheaf.range_subschemeι.le (Set.mem_range_self _)
    exact ((genericPoint_specializes y).map Q.idealSheaf.subschemeι.continuous).mem_closed
      P.idealSheaf.support.isClosed mem
  intro P Q e
  have h := le_antisymm (le P Q e) (le Q P e.symm)
  cases P
  cases Q
  cases h
  rfl

/-- Every codimension-one point arises from a Stacks prime divisor. -/
theorem prime_of_coheight_one {x : X} (hx : Order.coheight x = 1) :
    ∃ P : PrimeDivisor X, P.genericPoint = x := by
  let I := vanishingIdeal (Closeds.closure {x})
  have hi : IsIntegral I.subscheme := inferInstanceAs
    (IsIntegral (vanishingIdeal (Closeds.closure {x})).subscheme)
  have mem (y : X) : y ∈ Set.range I.subschemeι ↔ x ⤳ y := by
    rw [range_subschemeι, show (I.support : Set X) = closure {x} from coe_support_vanishingIdeal _]
    exact specializes_iff_mem_closure.symm
  obtain ⟨y, hy⟩ := (mem x).mpr (specializes_refl x)
  have e : I.subschemeι (genericPoint I.subscheme) = x := by
    have h := (genericPoint_specializes y).map I.subschemeι.continuous
    rw [hy] at h
    exact (h.antisymm ((mem _).mp (Set.mem_range_self _))).eq
  refine ⟨⟨I, hi, ?_⟩, e⟩
  dsimp only
  rw [← coheight_eq_codimension_closureSingleton, e, hx]

variable [AlgebraicGeometry.IsNoetherian X] {B : X.Line} {u : X.Raw}

private theorem finiteMaximalPoints (I : X.IdealSheafData) :
    Set.Finite {x : X | Maximal (· ∈ I.support) x} := by
  have := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := X)
  obtain ⟨C, hc, closed, irr, cov⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible I.support.isClosed
  have := hc.fintype
  refine (Set.finite_range fun Z : C => (irr _ Z.property).genericPoint).subset ?_
  intro x hx
  have hx' : x ∈ (I.support : Set X) := hx.1
  rw [cov] at hx'
  obtain ⟨Z, hZ, hxZ⟩ := hx'
  have g := (irr Z hZ).isGenericPoint_genericPoint (closed Z hZ)
  have hη : _ ∈ (I.support : Set X) := cov.symm ▸ Set.mem_sUnion.mpr ⟨Z, hZ, g.mem⟩
  exact ⟨⟨Z,hZ⟩, ((g.specializes hxZ).antisymm (hx.2 hη (g.specializes hxZ))).eq⟩

theorem finite_sectionOrder (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰) :
    (Function.support fun P : PrimeDivisor X =>
      ((Ring.ord (X.Os P.genericPoint) (u P.genericPoint)).toNat : ℤ)).Finite := by
  obtain ⟨I, hI⟩ := exists_ideal_line hu
  have hc := isCartier_line hu hnz hI
  refine Set.Finite.of_finite_image ((finiteMaximalPoints I).subset ?_)
    primeDeterminedByPoint.injOn
  rintro _ ⟨P, hP, rfl⟩
  have hmem : P.genericPoint ∈ I.support := by
    rw [mem_support_iff_stalk_ne_top, hI]
    intro h
    apply hP
    simp only [Ring.ord_of_isUnit (Ideal.span_singleton_eq_top.mp h), ENat.toNat_zero,
      Nat.cast_zero]
  exact (hc.maximal_iff hmem).mpr (prime_coheight P)

/-- Integer coefficients on the Stacks prime divisors, with the same type
as the MMP library's divisor abbreviation. -/
def sectionOrder (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰) :
    PrimeDivisor X →₀ ℤ :=
  Finsupp.ofSupportFinite _ (finite_sectionOrder hu hnz)

@[simp] theorem sectionOrder_apply (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰)
    (P : PrimeDivisor X) :
    sectionOrder hu hnz P = ((Ring.ord (X.Os P.genericPoint) (u P.genericPoint)).toNat : ℤ) :=
  rfl

theorem section_ord_ne_top (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰)
    (P : PrimeDivisor X) :
    Ring.ord (X.Os P.genericPoint) (u P.genericPoint) ≠ ⊤ := by
  obtain ⟨I, hI⟩ := exists_ideal_line hu
  have h := (isCartier_line hu hnz hI).colength_lt_top (prime_coheight P)
  rw [colength, hI] at h
  exact h.ne

theorem sectionOrder_nonneg (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰) :
    0 ≤ sectionOrder hu hnz := by
  intro P
  rw [Finsupp.zero_apply, sectionOrder_apply]
  exact Int.natCast_nonneg _

theorem sectionOrder_pow (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰) (n : ℕ) :
    sectionOrder (hu.pow n) (fun x => by rw [Pi.pow_apply]; exact pow_mem (hnz x) n) =
      n • sectionOrder hu hnz := by
  ext P
  simp only [Finsupp.smul_apply, sectionOrder_apply, Pi.pow_apply, Ring.ord_pow (hnz _),
    nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_mul]

theorem sectionOrder_mul {C : X.Line} {v : X.Raw}
    (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰)
    (hv : C.Reg v) (hnv : ∀ x : X, v x ∈ (X.Os x)⁰) :
    sectionOrder (hu.mul hv) (fun x => mul_mem (hnz x) (hnv x)) =
      sectionOrder hu hnz + sectionOrder hv hnv := by
  ext P
  rw [Finsupp.add_apply, sectionOrder_apply, sectionOrder_apply, sectionOrder_apply,
    Pi.mul_apply, Ring.ord_mul _ (hnv _), ENat.toNat_add (section_ord_ne_top hu hnz P)
      (section_ord_ne_top hv hnv P), Nat.cast_add]

theorem sectionOrder_eq_zero_iff (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰)
    (P : PrimeDivisor X) :
    sectionOrder hu hnz P = 0 ↔ IsUnit (u P.genericPoint) := by
  obtain ⟨I, hI⟩ := exists_ideal_line hu
  have h : Ring.ord (X.Os P.genericPoint) (u P.genericPoint) = I.colength P.genericPoint := by
    rw [colength, hI]; rfl
  rw [sectionOrder_apply, Nat.cast_eq_zero, ENat.toNat_eq_zero,
    or_iff_left (section_ord_ne_top hu hnz P), h, colength_eq_zero,
    mem_support_iff_stalk_ne_top, hI, not_ne_iff, Ideal.span_singleton_eq_top]

/-- The support of the integral divisor, written in the convention of the MMP
library, is the actual closed zero locus of the section. -/
theorem sectionOrder_support (hu : B.Reg u) (hnz : ∀ x : X, u x ∈ (X.Os x)⁰)
    {I : X.IdealSheafData} (hI : ∀ x, I.stalk x = Ideal.span {u x}) :
    (sectionOrder hu hnz).support.sup (fun P => P.idealSheaf.support) = I.support := by
  have hc := isCartier_line hu hnz hI
  have iff_mem (P : PrimeDivisor X) :
      P ∈ (sectionOrder hu hnz).support ↔ P.genericPoint ∈ I.support := by
    rw [Finsupp.mem_support_iff, ne_eq, sectionOrder_eq_zero_iff,
      mem_support_iff_stalk_ne_top, hI, ne_eq, Ideal.span_singleton_eq_top]
  apply le_antisymm
  · refine Finset.sup_le fun P hP x hx => ?_
    have := P.integral
    obtain ⟨y, rfl⟩ := P.idealSheaf.range_subschemeι.ge hx
    exact ((genericPoint_specializes y).map P.idealSheaf.subschemeι.continuous).mem_closed
      I.support.isClosed ((iff_mem P).mp hP)
  · intro x hx
    obtain ⟨y,hxy,hy⟩ := exists_maximal_ge hx
    obtain ⟨P, rfl⟩ := prime_of_coheight_one (hc.coheight hy)
    have hP := (iff_mem P).mpr hy.1
    apply Finset.le_sup (f := fun E : PrimeDivisor X => E.idealSheaf.support) hP
    exact (show P.genericPoint ⤳ x from hxy).mem_closed P.idealSheaf.support.isClosed
      (P.idealSheaf.range_subschemeι.le (Set.mem_range_self _))

end MSPN.KV

end
end

/-! ## SingleCorrection -/
section
/-! Reduction to multiplication by one section, with one effective
correction and one reduced normal crossing envelope. -/
namespace MSPN.KV
open CategoryTheory AlgebraicGeometry Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
noncomputable section

variable {X : Scheme.{0}} {L N J : X.Line}

/-- Every map from J to J twisted by N is multiplication by a section
of N. The statement uses the actual map on stalks and hence on cohomology. -/
theorem multiplication_of_hom (f : J.toMod.Hom (N * J).toMod) :
    ∃ (s : X.Raw) (hs : N.Reg s), f = J.toMod.smulMap s hs := by
  let s : X.Raw := fun x => f x (1 : X.Os x)
  have hr : (J⁻¹ * (N * J)).RegOn Set.univ s :=
    ModSh.twRegOn_lineCoeff (L := J) (M := (N * J).toMod) (U := Set.univ) f
  rw [mul_comm N J, inv_mul_cancel_left, LineBundle.regOn_univ] at hr
  refine ⟨s, hr, ModSh.Hom.ext (funext fun x => LinearMap.ext fun z => ?_)⟩
  change X.Os x at z
  change f x z = (s x * z : X.Os x)
  rw [mul_comm (s x) z]
  exact (ModSh.lineCoeff_apply (L := J) (M := (N * J).toMod) f x z).symm

/-- A single fractional correction. The two sections below are sections
of L^Q/N and B, respectively. The section of B cuts out the SNC envelope. -/
structure Correction (L N : X.Line) where
  generated : N.GloballyGenerated
  Q : ℕ
  pos : 0 < Q
  B : X.Line
  u : X.Raw
  reduced : B.Reg u
  regular : ∀ x : X, u x ∈ (X.Os x)⁰
  crossing : ∀ x : X, Crossing (Ideal.span {u x})
  t : X.Raw
  section_reg : (L ^ Q / N).Reg t
  nonzero : ∀ x : X, t x ∈ (X.Os x)⁰
  support : ∀ x : X, IsUnit (u x) → IsUnit (t x)
  order : ∀ x : X, ringKrullDim (X.Os x) = 1 → Ring.ord (X.Os x) (t x) < Q

theorem RootData.correction (h : RootData L N) : Nonempty (Correction L N) := by
  obtain ⟨t,ht,tnz,hs,ho⟩ := exists_correction h.s h.reg h.nz h.cross h.pos h.lt h.power
  refine ⟨⟨h.generated, h.Q, h.pos, ∏ i, h.D i, ∏ i, h.s i,
    LineBundle.reg_prod (fun i _ => h.reg i), ?_, ?_, t, ht, tnz, ?_, ho⟩⟩
  · simpa only [Finset.prod_apply] using h.nz
  · simpa only [Finset.prod_apply] using h.cross
  · simpa only [Finset.prod_apply] using hs

variable [IsIntegral X]

/-- Injectivity for multiplication by every generically nonzero section of N. -/
def MultiplicationInjective (J N : X.Line) : Prop :=
  ∀ (s : X.Raw) (hs : N.Reg s), IsUnit (s (genericPoint X)) →
    ∀ i : ℤ, 0 < i → Injective ((J.toMod.smulMap s hs).H i)

theorem singleStep_iff : SingleStep J N ↔ MultiplicationInjective J N := by
  constructor
  · intro h s hs hgen
    exact h (J.toMod.smulMap s hs) hgen.smul_bijective
  · intro h f hf
    obtain ⟨s,hs,rfl⟩ := multiplication_of_hom (J := J) (N := N) f
    obtain ⟨z,hz⟩ := hf.surjective (1 : X.Os (genericPoint X))
    exact h s hs (IsUnit.of_mul_eq_one z hz)

/-- No choice of divisor coefficients or line-bundle morphism remains in
this injectivity statement. It is the geometric input in the next theorem. -/
def CorrectionInjectivity : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ sp ℚ) [Smooth p] [IsProjective p]
    {L N : X.Line}, Correction L N → MultiplicationInjective (Geometry.canonical p * L) N

theorem kawamata_of_correctionInjectivity (inj : CorrectionInjectivity) :
    MSPN.KawamataViehweg := by
  apply kawamata_of_semiample
  intro X hX p sm hp L N h
  obtain ⟨c⟩ := h.correction
  exact singleStep_iff.mpr (inj p c)

end
end MSPN.KV

end

/-! ## Closed -/
section
/-! Pass to the integral components over an algebraically closed field.
Use the Stacks field cohomology of the canonical twist on each actual component. -/
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open SheafCuts
noncomputable section

local instance extClosed (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives _

variable {k : Type} [Field k]

theorem field_line_iff {X : Scheme.{0}} (p : X ⟶ sp k) (J : X.Line) (i : ℕ) :
    Subsingleton (cohomologyOverField k p (sheaf J) i) ↔ Subsingleton (H (sheaf J) i) := by
  exact (ModuleCat.isZero_iff_subsingleton (M := cohomologyOverField k p (sheaf J) i)).symm.trans
    ((isZero_cohomologyOverField_iff_isZero_hgroup k p (sheaf J) i).trans
      (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH X i (sheaf J)))

theorem flat_dominant {X Y : Scheme.{0}} [IrreducibleSpace X] [Nonempty Y]
    (g : Y ⟶ X) [Flat g] : IsDominant g := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨z,_,hz⟩ := Flat.generalizingMap g (genericPoint_specializes (g y))
  refine ⟨fun x => ?_⟩
  exact (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure (show genericPoint X ∈ Set.range g from ⟨z,hz⟩))

variable {X Y : Scheme.{0}} [IsIntegral X] {p : X ⟶ sp ℚ} [Smooth p] [IsProjective p]
  {q : Y ⟶ sp k} {g : Y ⟶ X}

variable [CharZero k]

omit [IsProjective p] [Smooth p] in
theorem big_component (bc : IsPullback g q p (spMap (algebraMap ℚ k)))
    (U : Y.Opens) [IsClosedImmersion U.ι] [IsIntegral U] {N : X.Line}
    (b : Geometry.Big N) : Geometry.Big ((U.ι ≫ g).lineMap N) := by
  have hf : Flat (spMap (algebraMap ℚ k)) := Flat.SpecMap_iff.mpr
    (show (algebraMap ℚ k).Flat from RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat g := MorphismProperty.of_isPullback bc.flip hf
  have : IsAffineHom g := MorphismProperty.of_isPullback bc.flip inferInstance
  have := flat_dominant (U.ι ≫ g)
  exact b.pull_affine _

omit [IsProjective p] in
theorem canonical_component (bc : IsPullback g q p (spMap (algebraMap ℚ k)))
    (U : Y.Opens) (L : X.Line) :
    (Geometry.canonical (U.ι ≫ q) * (U.ι ≫ g).lineMap L).Isomorphic
      (U.ι.lineMap (g.lineMap (Geometry.canonical p * L))) := by
  have : Smooth q := MorphismProperty.of_isPullback bc inferInstance
  have e := Geometry.canonicalSpec.canonical_precomp U.ι
    ((Geometry.constRdim p).baseChange bc)
  have b := Geometry.canonicalSpec.canonical_baseChange bc (Geometry.constRdim p)
  rw [map_mul, map_mul, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  exact (e.trans (b.pull U.ι)).mul (.refl _)

/-- The algebraically closed field is fixed once. No geometric integrality
assumption is made on the input variety over the rationals. -/
def ClosedFieldVanishing (K : Type) [Field K] : Prop :=
  ∀ {Z : Scheme.{0}} [IsIntegral Z] (r : Z ⟶ sp K) [Smooth r] [IsProjective r]
    {L N : Z.Line}, RootData L N → Geometry.Big N →
    ∀ i : ℕ, 0 < i → Subsingleton (cohomologyOverField K r (sheaf (Geometry.canonical r * L)) i)

theorem component_vanishing (v : ClosedFieldVanishing k)
    (bc : IsPullback g q p (spMap (algebraMap ℚ k))) {L N : X.Line}
    (d : RootData L N) (b : Geometry.Big N) :
    (g.lineMap (Geometry.canonical p * L)).toMod.Acyclic := by
  have : Smooth q := MorphismProperty.of_isPullback bc inferInstance
  have : IsProjective q := MorphismProperty.of_isPullback bc inferInstance
  have : IsProper q := IsProjective.isProper q
  apply acyclic_of_components q
  intro U hU hI
  have := IsProjective.of_isClosedImmersion U.ι
  have := IsProjective.comp U.ι q
  obtain ⟨h⟩ := d.onOpen bc U
  have vb := v (U.ι ≫ q) h (big_component bc U b)
  apply (line_acyclic_iff _).mpr
  intro i hi
  exact (line_cohomology_iff (canonical_component bc U L) i).mp
    ((field_line_iff _ _ _).mp (vb i hi))

theorem kawamata_of_closedField (v : ClosedFieldVanishing k) :
    MSPN.KawamataViehweg := by
  apply fixedCanonical_iff.mp
  intro X hX p sm hp L N gen big Q hQ c D s a reg lt nz cross eq K hK Y g q f bc
  let d : RootData L N := ⟨gen,Q,hQ,c,D,s,a,reg,lt,nz,cross,eq⟩
  have hp' := (Comparison.projective_iff p).mpr hp
  have b := IsPullback.of_hasPullback p (spMap (algebraMap ℚ k))
  apply (line_acyclic_iff _).mp
  apply (line_baseChange_acyclic_iff hp' bc _).mpr
  exact (line_baseChange_acyclic_iff hp' b _).mp (component_vanishing v b d big)

theorem kawamata_of_Qbar (v : ClosedFieldVanishing (AlgebraicClosure ℚ)) :
    MSPN.KawamataViehweg := kawamata_of_closedField v

end
end MSPN.KV

end

/-! ## BoundaryPrimes -/
section
/-! Convert a crossing boundary to smooth prime divisors and an indexed regular
system of local parameters. The definitions below unfold the conditions in
MMP.AlgebraicGeometry.Divisor.SNC on the actual Stacks prime divisors. -/

noncomputable section
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry Scheme.IdealSheafData IsLocalRing Module
open MumfordTate.A.Boundary
open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K]

/-- The explicit smooth locus and parameter conditions on the prime support.
The stalk used here is definitionally the supremum of the images under the
germ maps in Stacks' ideal-sheaf construction. -/
def PrimeSNC (p : X ⟶ sp K) (S : Finset (PrimeDivisor X)) : Prop :=
  (∀ E ∈ S, sSup {U : E.idealSheaf.subscheme.Opens |
    Smooth (U.ι ≫ (E.idealSheaf.subschemeι ≫ p))} = ⊤) ∧
  ∀ x : X, ∃ (n : ℕ) (z : Fin n → X.Os x)
    (j : {E : PrimeDivisor X // E ∈ S ∧ x ∈ E.support} → Fin n),
    (Ideal.span (Set.range z) = maximalIdeal (X.Os x) ∧ ringKrullDim (X.Os x) = n) ∧
    Function.Injective j ∧ ∀ E, E.val.idealSheaf.stalk x = Ideal.span {z (j E)}

private theorem extend_parameters {R : Type} [CommRing R] [IsRegularLocalRing R]
    {ι : Type} (t : ι → maximalIdeal R)
    (h : LinearIndependent (ResidueField R) (fun i => jet R (t i))) :
    ∃ (n : ℕ) (z : Fin n → R) (j : ι → Fin n),
      (Ideal.span (Set.range z) = maximalIdeal R ∧ ringKrullDim R = n) ∧
      Function.Injective j ∧ ∀ i, z (j i) = (t i).val := by
  let κ := ι ⊕ Basis.sumExtendIndex h
  let b : Basis κ (ResidueField R) (CotangentSpace R) := Basis.sumExtend h
  have : Finite κ := b.linearIndependent.finite
  choose u hu using fun j => (maximalIdeal R).toCotangent_surjective (b (.inr j))
  let z : κ → maximalIdeal R := Sum.elim t u
  have hz : ∀ j, b j = jet R (z j) := by
    rintro (j|j)
    · unfold b
      rw [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
      rfl
    · exact (hu j).symm
  have li : LinearIndependent (ResidueField R) (fun j => jet R (z j)) := by
    rw [← funext hz]
    exact b.linearIndependent
  have top : (maximalIdeal R).cotangentImage = ⊤ := by
    refine top_unique ?_
    intro v _
    obtain ⟨a, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    exact Ideal.mem_cotangentImage.mpr ⟨a, a.property, rfl⟩
  have he : maximalIdeal R = Ideal.span (Set.range fun j => (z j).val) := by
    refine ker_residue.symm.trans (IsRegularLocalRing.ker_eq_span (residue R)
      residue_surjective z (fun i => ker_residue.ge (z i).property) li ?_)
    rw [ker_residue, Ideal.cotangentRank, top, finrank_top, finrank_eq_nat_card_basis b]
  let e := Finite.equivFin κ
  refine ⟨Nat.card κ, (fun j => (z j).val) ∘ e.symm, e ∘ Sum.inl, ⟨?_, ?_⟩,
    e.injective.comp Sum.inl_injective, fun i => ?_⟩
  · rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact he.symm
  · rw [IsRegularLocalRing.dim_eq, embeddingDim, finrank_eq_nat_card_basis b]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rfl

private theorem prime_label {p : X ⟶ sp K} [Smooth p] {n : ℕ}
    {D : Fin n → X.IdealSheafData} (hs : p.SNC D)
    (hir : ∀ i, IsIrreducible ((D i).support : Set X))
    (E : PrimeDivisor X) {i : Fin n} (hi : E.genericPoint ∈ (D i).support) :
    E.idealSheaf = D i := by
  have := E.integral
  have := hs.reduced_label i
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hc : Order.coheight E.genericPoint = 1 :=
    (coheight_eq_codimension_closureSingleton _).trans E.codimension_closureSingleton_genericPoint
  have hm := ((hs.isCartier i).maximal_iff hi).mpr hc
  have hg := (hir i).isGenericPoint_genericPoint (D i).support.isClosed
  apply le_antisymm
  · apply le_iff_support.mpr
    intro x hx
    exact (hg.specializes hx).mem_closed E.idealSheaf.support.isClosed
      ((hm.2 hg.mem (hg.specializes hi)).mem_closed E.idealSheaf.support.isClosed
        (E.idealSheaf.range_subschemeι.le (Set.mem_range_self _)))
  · apply le_iff_support.mpr
    intro x hx
    obtain ⟨y,rfl⟩ := E.idealSheaf.range_subschemeι.ge hx
    exact ((genericPoint_specializes y).map E.idealSheaf.subschemeι.continuous).mem_closed
      (D i).support.isClosed hi

/-- Any finite family of prime divisors supported on the crossing locus is SNC. -/
theorem primeSNC_of_snc [PerfectField K] [CompactSpace X] {p : X ⟶ sp K} [Smooth p]
    {B : Set X} (h : Geometry.SNC p B) (S : Finset (PrimeDivisor X))
    (hS : ∀ E ∈ S, E.genericPoint ∈ B) : PrimeSNC p S := by
  obtain ⟨ι,A,ha,e⟩ := h
  have := ha.finite
  let := Fintype.ofFinite ι
  obtain ⟨n,D,hs,hir,he⟩ := prod_unfold ha
  have pick (E : S) : ∃ i, E.val.idealSheaf = D i := by
    obtain ⟨a,hu⟩ := (e _).mp (hS E E.property)
    have mem : E.val.genericPoint ∈ (∏ i, A i).support :=
      mem_support_prod.mpr ⟨a,Finset.mem_univ _,hu⟩
    rw [he] at mem
    obtain ⟨i,_,hi⟩ := mem_support_prod.mp mem
    exact ⟨i, prime_label hs hir E hi⟩
  choose r hr using pick
  have ri : Function.Injective r := by
    rintro ⟨⟨I,hi,ci⟩,si⟩ ⟨⟨J,hj,cj⟩,sj⟩ eq
    have : I = J := (hr ⟨⟨I,hi,ci⟩,si⟩).trans ((congrArg D eq).trans (hr _).symm)
    cases this
    rfl
  constructor
  · intro E hE
    have sm := hs.smooth_label (r ⟨E,hE⟩)
    rw [← hr] at sm
    exact top_unique (le_sSup (s := {U : E.idealSheaf.subscheme.Opens |
      Smooth (U.ι ≫ (E.idealSheaf.subschemeι ≫ p))}) (a := ⊤) (by
        change Smooth ((⊤ : E.idealSheaf.subscheme.Opens).ι ≫ _)
        infer_instance))
  · intro x
    have := p.isRegularLocalRing x
    obtain ⟨t,ht,hz⟩ := snc_iff_jets.mp hs x
    obtain ⟨m,z,j,hz',hj,hjt⟩ := extend_parameters t ht
    let ρ : {E : PrimeDivisor X // E ∈ S ∧ x ∈ E.support} → Scheme.Hom.active x D :=
      fun E => ⟨r ⟨E,E.property.1⟩, by rw [← hr]; exact E.property.2⟩
    have inj : Function.Injective ρ :=
      fun _ _ hh => Subtype.ext (congrArg (fun i : S => i.val) (ri (congrArg Subtype.val hh)))
    refine ⟨m,z,j ∘ ρ,hz',hj.comp inj,fun E => ?_⟩
    rw [Function.comp_apply,hjt,← hz]
    exact hr ⟨E,E.property.1⟩ ▸ rfl

theorem primeSNC_of_crossing [PerfectField K] [CompactSpace X]
    (p : X ⟶ sp K) [Smooth p] {B : X.Line} {u : X.Raw}
    (hu : B.Reg u) (cross : ∀ x, Crossing (Ideal.span {u x}))
    (S : Finset (PrimeDivisor X)) (hS : ∀ E ∈ S, ¬ IsUnit (u E.genericPoint)) :
    PrimeSNC p S := by
  obtain ⟨I,hI⟩ := exists_ideal_line hu
  have hs : ParameterSNC I := by
    intro x
    rw [hI]
    exact cross x
  apply primeSNC_of_snc ((parameterSNC_iff p).mp hs).1
  intro E he
  change E.genericPoint ∈ I.support
  rw [mem_support_iff_stalk_ne_top,hI]
  exact fun e => hS E he (Ideal.span_singleton_eq_top.mp e)

end MSPN.KV

end
end

/-! ## Represent -/
section
/-! Present a line bundle as a difference of effective Cartier divisors.
The same pair gives a compatible integral representative for the nef multiple. -/
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open scoped nonZeroDivisors
noncomputable section

variable {X : Scheme.{0}} {L N : X.Line}

structure SectionPair (L : X.Line) where
  B : X.Line
  C : X.Line
  u : X.Raw
  v : X.Raw
  hu : B.Reg u
  hv : C.Reg v
  nu : ∀ x : X, u x ∈ (X.Os x)⁰
  nv : ∀ x : X, v x ∈ (X.Os x)⁰
  quot : B / C = L

namespace SectionPair

/-- The existence part of the degree presentation has no dimension assumption. -/
theorem exists_pair {k : Type} [Field k] [IsIntegral X]
    (p : X ⟶ Sp k) [IsProjective p] (L : X.Line) : Nonempty (SectionPair L) := by
  obtain ⟨C,u,v,hu,nu,hv,nv,_⟩ := Geometry.Numerical.degree_spec p L
  exact ⟨⟨L * C, C, u, v, hu, hv, fun x => mem_nonZeroDivisors_of_ne_zero (nu x),
    fun x => mem_nonZeroDivisors_of_ne_zero (nv x), mul_div_cancel_right L C⟩⟩

/-- If the first pair has divisor A and t has divisor E, this pair
has divisor Q A - E and represents N. -/
def corrected (a : SectionPair L) (d : Correction L N) : SectionPair N where
  B := a.B ^ d.Q
  C := a.C ^ d.Q * (L ^ d.Q / N)
  u := a.u ^ d.Q
  v := a.v ^ d.Q * d.t
  hu := a.hu.pow d.Q
  hv := (a.hv.pow d.Q).mul d.section_reg
  nu x := by rw [Pi.pow_apply]; exact pow_mem (a.nu x) _
  nv x := by
    rw [Pi.mul_apply, Pi.pow_apply]
    exact mul_mem (pow_mem (a.nv x) _) (d.nonzero x)
  quot := by rw [← div_div, ← div_pow, a.quot, div_div_cancel]

end SectionPair

theorem RootData.represent {k : Type} [Field k] [IsIntegral X]
    (h : RootData L N) (p : X ⟶ Sp k) [IsProjective p] :
    ∃ (a : SectionPair L) (d : Correction L N) (b : SectionPair N),
      b = a.corrected d := by
  obtain ⟨a⟩ := SectionPair.exists_pair p L
  obtain ⟨d⟩ := h.correction
  exact ⟨a, d, a.corrected d, rfl⟩

end
end MSPN.KV

end

/-! ## Derived -/
section
/-!
Adapted from AxiomMath/Stacks (Apache 2.0), revision ea58435651f8d008abd1b5ec5e534e75a56957bb.
Files DerivedGlobalSections, CohomologyHypercohomology and CechToCohomology.AcyclicCovering.
We retain the actual derived functor but allow arbitrary derived category models.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
universe w₁ w₂ w v u

namespace MSPN.KV.Derived
open CategoryTheory.Functor
theorem exists_quasiIso_isKInjective (X : Scheme.{u}) (K : CochainComplex X.Modules ℤ) :
    ∃ (I : CochainComplex X.Modules ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f :=
  ⟨_, (Stacks.Injectives.kInjectiveResolutionInclusion X.Modules).app K,
    inferInstance, inferInstance⟩

theorem hasRightDerivedFunctor (X : Scheme.{u}) {H : Type v} [Category.{w} H]
    (F : HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ H) :
    F.HasRightDerivedFunctor (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  have : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{u, w,
      0, u + 1, v, 0} F (exists_quasiIso_isKInjective X)).1
  inferInstance

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

abbrev globalSectionsOver : X.Modules ⥤ ModuleCat.{u} A :=
  SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
    ModuleCat.restrictScalars (((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom)

instance globalSectionsOver_additive : (globalSectionsOver f).Additive where
  map_add := rfl

abbrev homotopyGlobalSectionsOver :
    HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (globalSectionsOver f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

instance homotopyGlobalSectionsOver_hasRightDerivedFunctor :
    (homotopyGlobalSectionsOver f).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  MSPN.KV.Derived.hasRightDerivedFunctor X _

abbrev derivedGlobalSectionsOver :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (homotopyGlobalSectionsOver f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

abbrev derivedGlobalSectionsOverUnit :
    homotopyGlobalSectionsOver f ⟶ DerivedCategory.Qh ⋙ derivedGlobalSectionsOver f :=
  (homotopyGlobalSectionsOver f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

instance derivedGlobalSectionsOver_isRightDerivedFunctor :
    (derivedGlobalSectionsOver f).IsRightDerivedFunctor (derivedGlobalSectionsOverUnit f)
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  inferInstance

theorem preservesFiniteLimits_restrictScalars {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u} f) := by
  have heq : forget₂ (ModuleCat.{u} S) AddCommGrpCat =
      ModuleCat.restrictScalars.{u} f ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat := rfl
  have : PreservesFiniteLimits
      (ModuleCat.restrictScalars.{u} f ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat) :=
    preservesFiniteLimits_of_natIso (eqToIso heq)
  exact preservesFiniteLimits_of_reflects_of_preserves
    (ModuleCat.restrictScalars.{u} f) (forget₂ (ModuleCat.{u} R) AddCommGrpCat)

theorem preservesHomology_restrictScalars {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    (ModuleCat.restrictScalars.{u} f).PreservesHomology := by
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u} f) :=
    preservesFiniteLimits_restrictScalars f
  have : PreservesFiniteColimits (ModuleCat.restrictScalars.{u} f) := by
    constructor
    intro J _ _
    constructor
    intro G
    infer_instance
  exact Functor.preservesHomologyOfExact (ModuleCat.restrictScalars.{u} f)

def rightDerivedCompRestrictScalarsIso {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
    {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
    (E : C ⥤ ModuleCat.{u} S) [hE : E.Additive] (H : C ⥤ ModuleCat.{u} R) [hH : H.Additive]
    (e : E ⋙ ModuleCat.restrictScalars φ ≅ H) (n : ℕ) :
    E.rightDerived n ⋙ ModuleCat.restrictScalars φ ≅ H.rightDerived n :=
  letI : (ModuleCat.restrictScalars φ).PreservesHomology :=
    preservesHomology_restrictScalars φ
  Stacks.Cohomology.ModuleComparison.rightDerivedCompIso E (ModuleCat.restrictScalars φ) H e n

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

def rightDerivedGlobalSectionsIsoDerivedCohomology (f : X ⟶ Spec (.of A))
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] (n : ℕ) :
    (globalSectionsOver f).rightDerived n ≅
      DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} A) (n : ℤ) :=
  (Stacks.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived (globalSectionsOver f)
    (derivedGlobalSectionsOver f) (derivedGlobalSectionsOverUnit f)
    (MSPN.KV.Derived.exists_quasiIso_isKInjective X) n).symm

variable (k : Type u) [Field k] (p : X ⟶ Spec (.of k))
  [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} k)]
abbrev group (F : X.Modules) (i : ℤ) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
    ((derivedGlobalSectionsOver p).obj ((DerivedCategory.singleFunctor X.Modules 0).obj F))

def comparison (F : X.Modules) (n : ℕ) :
    cohomologyOverField k p F n ≅ group k p F n :=
  let φ := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom
  let E := _root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))
  let e : E ⋙ ModuleCat.restrictScalars φ ≅ globalSectionsOver p :=
    Functor.isoWhiskerLeft _ (eqToIso (congrArg
      (fun m => ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ m).hom)
      (Scheme.Hom.appLE_eq_app p (U := ⊤))))
  ((rightDerivedCompRestrictScalarsIso φ E (globalSectionsOver p) e n
    (hE := AlgebraicGeometry.evaluationAdditive X)
    (hH := globalSectionsOver_additive p)) ≪≫
      rightDerivedGlobalSectionsIsoDerivedCohomology p n).app F

theorem group_iff (F : X.Modules) (i : ℕ) :
    Subsingleton (group k p F i) ↔ Subsingleton (cohomologyOverField k p F i) := by
  let e := (comparison k p F i).toLinearEquiv.toEquiv
  exact ⟨fun _ => e.injective.subsingleton, fun _ => e.surjective.subsingleton⟩

end MSPN.KV.Derived
end
end

/-! ## RoundUp -/
section
/-! Rational and integral divisors using the actual Stacks prime divisor type.
The coefficient functions below are the definitions in MMP Divisor.Basic
and Divisor.Arithmetic with the intermediate abbreviations unfolded. -/
namespace MSPN.KV
open AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped Classical nonZeroDivisors
noncomputable section
variable {X : Scheme.{0}}

abbrev IntegralDiv (X : Scheme.{0}) := PrimeDivisor X →₀ ℤ
abbrev RationalDiv (X : Scheme.{0}) := PrimeDivisor X →₀ ℚ
def rational : IntegralDiv X →+ RationalDiv X := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
def up (M : RationalDiv X) : IntegralDiv X := Finsupp.mapRange Int.ceil Int.ceil_zero M
def fraction (M : RationalDiv X) : RationalDiv X := Finsupp.mapRange Int.fract Int.fract_zero M

variable [AlgebraicGeometry.IsNoetherian X] {L N : X.Line}

def SectionPair.weil (a : SectionPair L) : IntegralDiv X :=
  sectionOrder a.hu a.nu - sectionOrder a.hv a.nv

def Correction.errorDiv (d : Correction L N) : IntegralDiv X :=
  sectionOrder d.section_reg d.nonzero

theorem Correction.error_lt (d : Correction L N) (P : PrimeDivisor X) :
    d.errorDiv P < (d.Q : ℤ) := by
  have h := d.order P.genericPoint (prime_stalk_dimension P)
  rw [← ENat.natCast_toNat (section_ord_ne_top d.section_reg d.nonzero P)] at h
  unfold errorDiv
  rw [sectionOrder_apply]
  exact_mod_cast h

variable (a : SectionPair L) (d : Correction L N)

theorem SectionPair.corrected_weil :
    (a.corrected d).weil = d.Q • a.weil - d.errorDiv := by
  have hv : ∀ x : X, (a.v ^ d.Q) x ∈ (X.Os x)⁰ := by
    intro x
    rw [Pi.pow_apply]
    exact pow_mem (a.nv x) _
  have mul := sectionOrder_mul (a.hv.pow d.Q) hv d.section_reg d.nonzero
  unfold weil
  rw [show sectionOrder (a.corrected d).hu (a.corrected d).nu = d.Q • sectionOrder a.hu a.nu
      from sectionOrder_pow a.hu a.nu d.Q,
    show sectionOrder (a.corrected d).hv (a.corrected d).nv =
      sectionOrder (a.hv.pow d.Q) hv + d.errorDiv from mul,
    sectionOrder_pow a.hv a.nv, smul_sub, sub_add_eq_sub_sub]

def SectionPair.nefPart : RationalDiv X :=
  (d.Q : ℚ)⁻¹ • rational (a.corrected d).weil

theorem SectionPair.clear_denominator :
    rational (a.corrected d).weil = (d.Q : ℚ) • a.nefPart d := by
  have h : (d.Q : ℚ) ≠ 0 := by exact_mod_cast d.pos.ne'
  rw [nefPart, smul_inv_smul₀ h]

theorem SectionPair.nefPart_apply (P : PrimeDivisor X) :
    a.nefPart d P = (a.weil P : ℚ) - (d.errorDiv P : ℚ) / d.Q := by
  have h : (d.Q : ℚ) ≠ 0 := by exact_mod_cast d.pos.ne'
  rw [nefPart, corrected_weil, Finsupp.smul_apply, smul_eq_mul]
  change _ * (((d.Q • a.weil - d.errorDiv) P : ℤ) : ℚ) = _
  rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul]
  push_cast
  field_simp

theorem SectionPair.roundUp :
    up (a.nefPart d) = a.weil := by
  ext P
  change ⌈a.nefPart d P⌉ = _
  rw [nefPart_apply, Int.ceil_eq_iff]
  have hq : (0 : ℚ) < d.Q := by exact_mod_cast d.pos
  have h0 : (0 : ℤ) ≤ d.errorDiv P := sectionOrder_nonneg d.section_reg d.nonzero P
  exact ⟨sub_lt_sub_left ((div_lt_one hq).mpr (by exact_mod_cast d.error_lt P)) _,
    sub_le_self _ (div_nonneg (by exact_mod_cast h0) hq.le)⟩

theorem SectionPair.fraction_support :
    (fraction (a.nefPart d)).support ⊆ (sectionOrder d.reduced d.regular).support := by
  intro P hp
  contrapose hp
  rw [Finsupp.notMem_support_iff, sectionOrder_eq_zero_iff] at hp
  have e : d.errorDiv P = 0 := (sectionOrder_eq_zero_iff _ _ _).mpr (d.support _ hp)
  rw [Finsupp.notMem_support_iff]
  change Int.fract (a.nefPart d P) = 0
  rw [nefPart_apply, e, Int.cast_zero, zero_div, sub_zero]
  simp

end
end MSPN.KV
end

/-! ## Positivity -/
section
/-! The numerical positivity conditions for multiples of the nef and big bundle. -/
namespace MSPN.KV
open CategoryTheory AlgebraicGeometry Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry

variable {k : Type} [Field k] {X : Scheme.{0}}

private theorem strict_growth (n C : ℕ) (H : ℤ → ℕ)
    (hC : ∀ᶠ m : ℕ in atTop, m ^ n ≤ C * H m) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℤ, ∀ m : ℤ, k₀ ≤ m → c * (m : ℝ) ^ n < (H m : ℝ) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hC
  refine ⟨((C : ℝ) + 1)⁻¹, by positivity, (b : ℤ) + 1, ?_⟩
  intro m hm
  have hp : 0 < m.toNat := by omega
  have he := hb m.toNat (by omega)
  have hh : 0 < H m.toNat :=
    pos_of_mul_pos_right ((pow_pos hp _).trans_le he) (Nat.zero_le _)
  have hs : m.toNat ^ n < (C + 1) * H m.toNat := by
    rw [add_mul, one_mul]
    omega
  rw [← Int.toNat_of_nonneg (by omega : 0 ≤ m), inv_mul_lt_iff₀ (by positivity)]
  exact_mod_cast hs

/-- A bound on all sufficiently large integer twists in the strict real form
used for bigness in the MMP divisor conventions. -/
theorem volume_growth [CharZero k] [IsIntegral X] (p : X ⟶ Sp k) [IsProjective p]
    {N : X.Line} (big : Geometry.Big N) :
    ∃ n : ℕ, topologicalKrullDim X = n ∧ ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℤ,
      ∀ m : ℤ, k₀ ≤ m → c * (m : ℝ) ^ n < (Volume.h0 p (N ^ m) : ℝ) := by
  have : IsProper p := IsProjective.isProper p
  obtain ⟨C,hC⟩ := Volume.volume_of_big p N big
  refine ⟨_, (Volume.coe_dim p).symm,
    strict_growth (Volume.dim X) C (fun m => Volume.h0 p (N ^ m)) ?_⟩
  simpa only [zpow_natCast] using hC

theorem sheaf_growth [CharZero k] [IsIntegral X] (p : X ⟶ Sp k) [IsProjective p]
    {N : X.Line} (big : Geometry.Big N) :
    ∃ n : ℕ, topologicalKrullDim X = n ∧ ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℤ,
      ∀ m : ℤ, k₀ ≤ m → c * (m : ℝ) ^ n < (Geometry.h0 p (N ^ m) : ℝ) := by
  have : IsProper p := IsProjective.isProper p
  obtain ⟨n,hn,_,g⟩ := (volumeSpec p N).growth
  obtain ⟨C,hC⟩ := g big
  refine ⟨n, hn.symm, strict_growth n C (fun m => Geometry.h0 p (N ^ m)) ?_⟩
  simpa only [zpow_natCast] using hC

/-- Global sections with the scalar map from MMP's definition of h⁰. -/
noncomputable def sheafRank (p : X ⟶ Sp k) (M : X.Modules) : ℕ :=
  letI : Module k Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  Module.finrank k Γ(M, ⊤)

theorem sheafRank_congr (p : X ⟶ Sp k) {F G : X.Modules} (e : F ≅ G) :
    sheafRank p F = sheafRank p G := by
  let r := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  let : Module k Γ(F, ⊤) := Module.compHom _ r
  let : Module k Γ(G, ⊤) := Module.compHom _ r
  let h := e.hom.app ⊤
  let h' : Γ(F, ⊤) →ₗ[k] Γ(G, ⊤) :=
    { toFun := h
      map_add' := fun x y => map_add h.hom x y
      map_smul' := fun a x => (e.hom.val.app (.op ⊤)).hom.map_smul (r a) x }
  exact (LinearEquiv.ofBijective h' (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))).finrank_eq

theorem sheaf_growth_of_iso [CharZero k] [IsIntegral X] (p : X ⟶ Sp k) [IsProjective p]
    {N : X.Line} (big : Geometry.Big N) (M : ℤ → X.Modules)
    (e : ∀ m, Nonempty (M m ≅ Bridge.sheaf (N ^ m))) :
    ∃ n : ℕ, topologicalKrullDim X = n ∧ ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℤ,
      ∀ m : ℤ, k₀ ≤ m → c * (m : ℝ) ^ n < (sheafRank p (M m) : ℝ) := by
  obtain ⟨n,hn,c,hc,b,hb⟩ := sheaf_growth p big
  refine ⟨n,hn,c,hc,b,fun m hm => ?_⟩
  rw [sheafRank_congr p (e m).some]
  exact hb m hm

/-- The degree on every integral closed curve is the length of an effective
zero scheme, since the generating sections restrict to generators there. -/
theorem degree_nonneg [IsAlgClosed k] (p : X ⟶ Sp k) [IsProjective p]
    {N : X.Line} (gen : N.GloballyGenerated) {C : Scheme.{0}} [IsIntegral C]
    (i : C ⟶ X) [IsClosedImmersion i] (hd : topologicalKrullDim C = 1) :
    0 ≤ Numerical.degree (i.lineMap N) := by
  have := IsProjective.of_isClosedImmersion i
  obtain ⟨s,hs,x,hx⟩ := (gen.pull i).eff
  rw [Numerical.degree_eq_zeros (i ≫ p) hd hs (fun e => hx.ne_zero (congrFun e x))]
  exact Int.natCast_nonneg _

/-- The exact global-section condition in Stacks 0B40. It works for every
nonempty test scheme and every sheaf representative of the generated bundle. -/
theorem nonzero_pullback {N : X.Line} (gen : N.GloballyGenerated)
    {M : X.Modules} (e : M ≅ Bridge.sheaf N)
    {C : Scheme.{0}} [Nonempty C] (i : C ⟶ X) :
    ∃ s : ((Scheme.Modules.pullback i).obj M).sections, s.eval (.op ⊤) ≠ 0 := by
  obtain ⟨t,ht,x,hx⟩ := (gen.pull i).eff
  obtain ⟨u,hu⟩ := (Line.sections (i.lineMap N)).surjective ⟨t,ht⟩
  have hne : u ≠ 0 := by
    intro he
    apply hx.ne_zero
    have eq := (Line.sections_apply (i.lineMap N) u x)
    rw [hu, he, map_zero, map_zero] at eq
    exact eq
  obtain ⟨b,_⟩ := lineMeaning.pullback i N
  let a := (Scheme.Modules.pullback i).mapIso e ≪≫ b
  let v := a.inv.app ⊤ u
  have hv : v ≠ 0 := by
    intro h
    exact hne ((ConcreteCategory.bijective_of_isIso (a.inv.app ⊤)).injective
      (h.trans (map_zero (a.inv.app ⊤).hom).symm))
  let F := (Scheme.Modules.pullback i).obj M
  refine ⟨SheafCuts.sectionFamily (L := F) v, ?_⟩
  change F.presheaf.map (homOfLE (le_top : (⊤ : C.Opens) ≤ ⊤)).op v ≠ 0
  rw [show (homOfLE (le_top : (⊤ : C.Opens) ≤ ⊤)).op = 𝟙 _ from rfl, F.presheaf.map_id]
  exact hv

end MSPN.KV

end

/-! ## DivSections -/
section
/-! On a normal integral scheme, identify sections of a line bundle with
rational functions satisfying the divisorial pole bounds on every prime.
All orders are those of Mathlib, including the valuation on the function field. -/
noncomputable section
namespace MSPN.KV
open AlgebraicGeometry TopologicalSpace
open OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
  {L : X.Line}

def fnOrder (P : PrimeDivisor X) (f : X.Fn) : ℤ :=
  Scheme.ord (X := X) f P.genericPoint

theorem fnOrder_mul (P : PrimeDivisor X) {f g : X.Fn} (hf : f ≠ 0) (hg : g ≠ 0) :
    fnOrder P (f * g) = fnOrder P f + fnOrder P g :=
  Scheme.ord_mul (X := X) (x := P.genericPoint) (f := f) (g := g) hf hg

theorem fnOrder_div (P : PrimeDivisor X) {f g : X.Fn} (hf : f ≠ 0) (hg : g ≠ 0) :
    fnOrder P (f / g) = fnOrder P f - fnOrder P g :=
  Scheme.ord_div (X := X) P.genericPoint (f := f) (g := g) hf hg

theorem fnOrder_stalk (P : PrimeDivisor X) {r : X.Os P.genericPoint} (hr : r ≠ 0) :
    fnOrder P (X.toFn P.genericPoint r) =
      ((Ring.ord (X.Os P.genericPoint) r).toNat : ℤ) := by
  let x := P.genericPoint
  have hx := prime_coheight P
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have n : r ∈ (X.presheaf.stalk x)⁰ := mem_nonZeroDivisors_of_ne_zero (M₀ := ↑(X.presheaf.stalk x)) hr
  change Scheme.ord (X := X) (algebraMap (X.presheaf.stalk x) X.functionField r) x = _
  rw [Scheme.ord_eq_iff hx (Scheme.algebraMap_functionField_ne_zero hr), Scheme.ordHom]
  refine (Ring.ordFrac_eq_ord (X.presheaf.stalk x) (K := X.functionField) (x := r)).trans ?_
  exact (Ring.ordMonoidWithZeroHom_eq_ordMonoidHom
    (⟨r,n⟩ : (X.presheaf.stalk x)⁰)).symm

theorem prime_dvr (hn : ∀ x : X, IsIntegrallyClosed (X.Os x)) (P : PrimeDivisor X) :
    IsDiscreteValuationRing (X.Os P.genericPoint) := by
  let R := X.Os P.genericPoint
  have h : IsNoetherianRing R ∧ IsLocalRing R ∧ IsDomain R ∧
      IsIntegrallyClosed R ∧ ringKrullDim R = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, hn _, prime_stalk_dimension P⟩
  have nf : ¬ IsField R := fun hF => zero_ne_one
    ((ringKrullDim_eq_zero_of_isField hF).symm.trans h.2.2.2.2)
  have hdim : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [h.2.2.2.2]; simp)
  apply ((IsDiscreteValuationRing.TFAE R nf).out 4 1).mp
  refine ⟨h.2.2.2.1, IsLocalRing.maximalIdeal R,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp nf, inferInstance⟩, ?_⟩
  exact fun J hJ => IsLocalRing.eq_maximalIdeal
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim J hJ.1 hJ.2)

/-- Zero functions satisfy every bound. For other functions use the
order of the image in the fraction field of the height-one stalk. -/
def OrderBound (P : PrimeDivisor X) (n : ℤ) (f : X.Fn) : Prop :=
  f = 0 ∨ WithZero.exp n ≤ Scheme.ordHom P.genericPoint (prime_coheight P) f

theorem orderBound_iff (P : PrimeDivisor X) (n : ℤ) {f : X.Fn} (hf : f ≠ 0) :
    OrderBound P n f ↔ n ≤ fnOrder P f := by
  rw [OrderBound, or_iff_right hf, fnOrder,
    Scheme.le_ord_iff (prime_coheight P) (f := f) hf]
  rfl

namespace SectionPair

variable (a : SectionPair L)

omit [AlgebraicGeometry.IsNoetherian X] in
theorem coeff_generic (x : X) (f : X.Fn) :
    L.coeff x * (f * X.atGen a.u / X.atGen a.v) =
      f * X.toFn x (a.u x) / X.toFn x (a.v x) := by
  rw [← congrArg (fun M : X.Line => M.coeff x) a.quot, LineBundle.coeff_div, (a.hu x).toFn, (a.hv x).toFn]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

theorem regular_iff_bound (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (P : PrimeDivisor X) (f : X.Fn) :
    L.Regular P.genericPoint (f * X.atGen a.u / X.atGen a.v) ↔
      OrderBound P (-(a.weil P)) f := by
  let x := P.genericPoint
  have : IsDiscreteValuationRing (X.presheaf.stalk x) := prime_dvr hn P
  rw [LineBundle.Regular, a.coeff_generic]
  by_cases hf : f = 0
  · simp [hf, OrderBound]
  have hu := nonZeroDivisors.ne_zero (a.nu x)
  have hv := nonZeroDivisors.ne_zero (a.nv x)
  have nu : X.toFn x (a.u x) ≠ 0 := (map_ne_zero_iff _ (X.toFn_injective x)).mpr hu
  have nv : X.toFn x (a.v x) ≠ 0 := (map_ne_zero_iff _ (X.toFn_injective x)).mpr hv
  have h (g : X.Fn) : g ∈ X.fnLocal x ↔ 0 ≤ fnOrder P g :=
    Scheme.exists_algebraMap_eq_iff_ord_nonneg (X := X) (x := x) g
  rw [h, orderBound_iff P _ hf, fnOrder_div P (mul_ne_zero hf nu) nv,
    fnOrder_mul P hf nu, fnOrder_stalk P hu, fnOrder_stalk P hv,
    weil, Finsupp.sub_apply, sectionOrder_apply, sectionOrder_apply]
  dsimp only [x]
  omega

end SectionPair
/-- The pointwise condition of the divisorial sheaf over an arbitrary open. -/
def DivisorialOn (D : IntegralDiv X) (U : X.Opens) (f : X.Fn) : Prop :=
  ∀ P : PrimeDivisor X, (P.support ∩ U).Nonempty → OrderBound P (-(D P)) f

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem prime_meets_iff (P : PrimeDivisor X) (U : X.Opens) :
    (P.support ∩ U).Nonempty ↔ P.genericPoint ∈ U := by
  have := P.integral
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,rfl⟩ := P.idealSheaf.range_subschemeι.ge hx
    exact ((genericPoint_specializes y).map P.idealSheaf.subschemeι.continuous).mem_open U.isOpen h
  · exact fun h => ⟨_,P.idealSheaf.range_subschemeι.le (Set.mem_range_self _),h⟩

namespace SectionPair
variable (a : SectionPair L)

/-- Pointwise pole bounds on the Stacks prime divisors capture precisely the
sections over the chosen open, with generic coordinate multiplied by u/v. -/
theorem section_on_iff (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (U : X.Opens) (f : X.Fn) :
    (∃ s : X.Raw, L.RegOn U s ∧ X.atGen s = f * X.atGen a.u / X.atGen a.v) ↔
      DivisorialOn a.weil U f := by
  refine (LineBundle.regular_on_iff (X := X) (L := L) (U := (U : Set X))
    (f := f * X.atGen a.u / X.atGen a.v)).symm.trans ?_
  constructor
  · intro sec P meets
    exact (a.regular_iff_bound hn P f).mp (sec _ ((prime_meets_iff P U).mp meets))
  · intro ok x hx
    have : IsIntegrallyClosed (X.Os x) := hn x
    apply LineBundle.Regular.of_dvr
    intro y hy hd
    have : IsDiscreteValuationRing (X.presheaf.stalk y) := hd
    have hc : Order.coheight y = 1 := Scheme.coheight_eq_one_of_isDiscreteValuationRing
    obtain ⟨P,rfl⟩ := prime_of_coheight_one hc
    exact (a.regular_iff_bound hn P f).mpr
      (ok P ((prime_meets_iff P U).mpr (hy.mem_open U.isOpen hx)))

theorem section_iff (hn : ∀ x : X, IsIntegrallyClosed (X.Os x)) (f : X.Fn) :
    (∃ s : X.Raw, L.Reg s ∧ X.atGen s = f * X.atGen a.u / X.atGen a.v) ↔
      ∀ P : PrimeDivisor X, OrderBound P (-(a.weil P)) f := by
  have h := a.section_on_iff hn ⊤ f
  simp only [DivisorialOn, prime_meets_iff, Opens.mem_top, forall_true_left] at h
  simpa only [Opens.coe_top, LineBundle.regOn_univ] using h

end SectionPair
/-- A form of the pole bound involving only orders of elements of the stalk.
In particular the zero numerator always works, even for a negative divisor. -/
theorem orderBound_fraction (P : PrimeDivisor X) (n : ℤ) (f : X.Fn) :
    OrderBound P n f ↔
      ∃ r t : X.Os P.genericPoint, t ≠ 0 ∧
        f = X.toFn P.genericPoint r / X.toFn P.genericPoint t ∧
        (r = 0 ∨ n ≤ ((Ring.ord _ r).toNat : ℤ) - ((Ring.ord _ t).toNat : ℤ)) := by
  have criterion (r t : X.Os P.genericPoint) (ht : t ≠ 0) :
      OrderBound P n (X.toFn P.genericPoint r / X.toFn P.genericPoint t) ↔
        (r = 0 ∨ n ≤ ((Ring.ord _ r).toNat : ℤ) - ((Ring.ord _ t).toNat : ℤ)) := by
    by_cases hr : r = 0
    · simp [hr, OrderBound]
    have nr := (map_ne_zero_iff _ (X.toFn_injective P.genericPoint)).mpr hr
    have nt := (map_ne_zero_iff _ (X.toFn_injective P.genericPoint)).mpr ht
    rw [orderBound_iff _ _ (div_ne_zero nr nt), fnOrder_div _ nr nt, fnOrder_stalk P hr,
      fnOrder_stalk P ht, or_iff_right hr]
  constructor
  · intro ok
    obtain ⟨r,t,ht,e⟩ := IsFractionRing.div_surjective (X.Os P.genericPoint) f
    have nt := nonZeroDivisors.ne_zero ht
    exact ⟨r,t,nt,e.symm,(criterion r t nt).mp (e.symm ▸ ok)⟩
  · rintro ⟨r,t,ht,rfl,h⟩
    exact (criterion r t ht).mpr h

theorem SectionPair.section_iff_fraction (a : SectionPair L)
    (hn : ∀ x : X, IsIntegrallyClosed (X.Os x)) (f : X.Fn) :
    (∃ s : X.Raw, L.Reg s ∧ X.atGen s = f * X.atGen a.u / X.atGen a.v) ↔
      ∀ P : PrimeDivisor X, ∃ r t : X.Os P.genericPoint, t ≠ 0 ∧
        f = X.toFn P.genericPoint r / X.toFn P.genericPoint t ∧
        (r = 0 ∨ -a.weil P ≤ ((Ring.ord _ r).toNat : ℤ) - ((Ring.ord _ t).toNat : ℤ)) := by
  rw [a.section_iff hn]
  exact forall_congr' fun P => orderBound_fraction P _ f
variable {k : Type} [Field k]

theorem OrderBound.add (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    {P : PrimeDivisor X} {z : ℤ} {f g : X.Fn}
    (hf : OrderBound P z f) (hg : OrderBound P z g) : OrderBound P z (f + g) := by
  by_cases e : f + g = 0
  · exact Or.inl e
  by_cases h : f = 0
  · simpa [h] using hg
  by_cases j : g = 0
  · simpa [j] using hf
  have : IsDiscreteValuationRing (X.presheaf.stalk P.genericPoint) := prime_dvr hn P
  apply (orderBound_iff P z e).mpr
  exact (le_min ((orderBound_iff P z h).mp hf) ((orderBound_iff P z j).mp hg)).trans
    (Scheme.ord_add (X := X) (x := P.genericPoint) (f := f) (g := g) e)

theorem OrderBound.const_mul (p : X ⟶ Sp k) (c : k)
    {P : PrimeDivisor X} {z : ℤ} {f : X.Fn} (hf : OrderBound P z f) :
    OrderBound P z (p.spFn c * f) := by
  by_cases h : f = 0
  · simp [h, OrderBound]
  by_cases j : p.spFn c = 0
  · simp [j, OrderBound]
  apply (orderBound_iff P z (mul_ne_zero j h)).mpr
  rw [fnOrder_mul P j h]
  refine le_add_of_nonneg_of_le ?_ ((orderBound_iff P z h).mp hf)
  have hx : p.spOs P.genericPoint c ≠ 0 := by
    intro he
    apply j
    rw [← p.toFn_spOs P.genericPoint, he, map_zero]
  rw [← p.toFn_spOs P.genericPoint, fnOrder_stalk P hx]
  exact Int.natCast_nonneg _

/-- The space of rational functions with prescribed lower bounds at the prime
divisors. Neither a presentation nor a choice of line bundle enters the definition. -/
def divisorSpace (p : X ⟶ Sp k) (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (D : IntegralDiv X) : letI := p.spFn.toAlgebra; Submodule k X.Fn :=
  letI := p.spFn.toAlgebra
  { carrier := {f | ∀ P : PrimeDivisor X, OrderBound P (-(D P)) f}
    zero_mem' := fun _ => Or.inl rfl
    add_mem' := by
      intro f g h j P
      exact OrderBound.add hn (h P) (j P)
    smul_mem' := by
      intro c f h P
      exact OrderBound.const_mul p c (h P) }

def divisorH0 (p : X ⟶ Sp k) (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (D : IntegralDiv X) : ℕ :=
  letI := p.spFn.toAlgebra
  Module.finrank k (divisorSpace p hn D)

namespace SectionPair
open OAI.NumberTheory.Vojta.Geometry
variable (a : SectionPair L) (p : X ⟶ Sp k) (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))

def sectionEquiv : letI := p.spFn.toAlgebra
    ↥(divisorSpace p hn a.weil) ≃ₗ[k] ↥(Volume.sections p L) := by
  letI := p.spFn.toAlgebra
  let r := X.atGen a.u / X.atGen a.v
  have hr : r ≠ 0 :=
    div_ne_zero (nonZeroDivisors.ne_zero (a.nu _)) (nonZeroDivisors.ne_zero (a.nv _))
  let e : X.Fn ≃ₗ[k] X.Fn :=
    LinearEquiv.ofBijective (LinearMap.mulRight k r) (Equiv.mulRight₀ r hr).bijective
  have eq : divisorSpace p hn a.weil = (Volume.sections p L).comap e.toLinearMap := by
    ext f
    change (∀ P : PrimeDivisor X, OrderBound P (-(a.weil P)) f) ↔
      ∃ s : X.Raw, L.Reg s ∧ X.atGen s = f * (X.atGen a.u / X.atGen a.v)
    rw [← mul_div_assoc]
    exact (a.section_iff hn f).symm
  exact (LinearEquiv.ofEq _ _ eq).trans (e.ofSubmodule' (Volume.sections p L))

theorem h0_eq : divisorH0 p hn a.weil = Volume.h0 p L :=
  letI := p.spFn.toAlgebra
  (a.sectionEquiv p hn).finrank_eq

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
def power (n : ℕ) : SectionPair (L ^ n) where
  B := a.B ^ n
  C := a.C ^ n
  u := a.u ^ n
  v := a.v ^ n
  hu := a.hu.pow n
  hv := a.hv.pow n
  nu x := by rw [Pi.pow_apply]; exact pow_mem (a.nu x) n
  nv x := by rw [Pi.pow_apply]; exact pow_mem (a.nv x) n
  quot := by rw [← div_pow, a.quot]

omit [IsIntegral X] in
theorem power_weil (n : ℕ) : (a.power n).weil = n • a.weil := by
  unfold weil
  rw [smul_sub, ← sectionOrder_pow a.hu a.nu n, ← sectionOrder_pow a.hv a.nv n]
  rfl

theorem h0_multiple (n : ℕ) :
    divisorH0 p hn (n • a.weil) = Volume.h0 p (L ^ n) := by
  rw [← a.power_weil n]
  exact (a.power n).h0_eq p hn

/-- Strict growth for the integer multiples of the Weil divisor, using the
rational-function space cut out by its orders along the Stacks prime divisors. -/
theorem divisor_growth [CharZero k] [IsProjective p] (big : Big L) :
    ∃ n : ℕ, topologicalKrullDim X = n ∧ ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℤ, ∀ m : ℤ, k₀ ≤ m →
      c * (m : ℝ) ^ n < (divisorH0 p hn (m • a.weil) : ℝ) := by
  obtain ⟨n,hn',c,hc,b,hb⟩ := volume_growth p big
  refine ⟨n,hn',c,hc,max b 0, fun m hm => ?_⟩
  have h := hb m ((le_max_left b 0).trans hm)
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, m = (r : ℤ) :=
    ⟨m.toNat, (Int.toNat_of_nonneg ((le_max_right b 0).trans hm)).symm⟩
  rw [natCast_zsmul, a.h0_multiple p hn]
  rwa [zpow_natCast] at h

end SectionPair
end MSPN.KV
end
end

/-! ## DivisorIso -/
section
/-! Sheaves presented by allowed rational functions on nonempty open sets.
The generic point belongs to precisely these opens. Sections of the empty
open are compared separately using the sheaf property. -/
noncomputable section
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)
open scoped nonZeroDivisors

variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

structure DivisorPresentation (D : IntegralDiv X) (F : X.Modules) where
  value : ∀ (U : X.Opens), genericPoint X ∈ U → (Γ(F, U) →+ X.Fn)
  injective : ∀ U hU, Function.Injective (value U hU)
  smul : ∀ (U : X.Opens) (hU : genericPoint X ∈ U) (r : Γ(X, U)) (s : Γ(F, U)),
    value U hU (r • s) = (show X.Fn from X.germOs U (genericPoint X) hU r) * value U hU s
  natural : ∀ {U V : X.Opens} (i : V ⟶ U) (hV : genericPoint X ∈ V) (s : Γ(F, U)),
    value V hV (F.presheaf.map i.op s) = value U (leOfHom i hV) s
  range_iff : ∀ U hU f, (∃ s, value U hU s = f) ↔ DivisorialOn D U f

namespace DivisorPresentation

variable {D : IntegralDiv X} {F G : X.Modules}
  (a : DivisorPresentation D F) (b : DivisorPresentation D G)

theorem ext_value {U : X.Opens} {s t : Γ(F, U)}
    (e : ∀ hU, a.value U hU s = a.value U hU t) : s = t := by
  by_cases hu : genericPoint X ∈ U
  · exact a.injective U hu (e hu)
  exact TopCat.Presheaf.IsSheaf.section_ext F.isSheaf (U := op U) (s := s) (t := t)
    (fun x hx => (hu ((genericPoint_specializes x).mem_open U.isOpen hx)).elim)

include a b in
private theorem exists_section (U : X.Opens) (s : Γ(F,U)) :
    ∃ t : Γ(G,U), ∀ hU, b.value U hU t = a.value U hU s := by
  by_cases hu : genericPoint X ∈ U
  · obtain ⟨t,ht⟩ := (b.range_iff U hu (a.value U hu s)).mpr ((a.range_iff U hu (a.value U hu s)).mp ⟨s,rfl⟩)
    exact ⟨t, fun _ => ht⟩
  · exact ⟨0,fun h => (hu h).elim⟩

def transfer (U : X.Opens) : Γ(F,U) →ₗ[Γ(X,U)] Γ(G,U) where
  toFun s := (a.exists_section b U s).choose
  map_add' s t := by
    apply b.ext_value
    intro hU
    rw [(a.exists_section b U _).choose_spec hU, map_add, map_add,
      (a.exists_section b U s).choose_spec hU, (a.exists_section b U t).choose_spec hU]
  map_smul' r s := by
    apply b.ext_value
    intro hU
    rw [(a.exists_section b U _).choose_spec hU, a.smul, b.smul,
      (a.exists_section b U s).choose_spec hU]
    rfl

theorem transfer_value (U : X.Opens) (hU : genericPoint X ∈ U) (s : Γ(F,U)) :
    b.value U hU (a.transfer b U s) = a.value U hU s :=
  (a.exists_section b U s).choose_spec hU

def hom : F ⟶ G :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (a.transfer b U.unop).toAddMonoidHom
      naturality U V i := by
        ext s
        change a.transfer b V.unop (F.presheaf.map i s) =
          G.presheaf.map i (a.transfer b U.unop s)
        apply b.ext_value
        intro hV
        exact (a.transfer_value b _ hV _).trans ((a.natural i.unop hV s).trans
          ((b.natural i.unop hV _).trans (a.transfer_value b _ _ _)).symm) }
    (fun U r s => (a.transfer b U.unop).map_smul r s)⟩

theorem hom_inv : a.hom b ≫ b.hom a = 𝟙 F := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  change b.transfer a U (a.transfer b U s) = s
  apply a.ext_value
  intro hU
  rw [b.transfer_value, a.transfer_value]

def iso : F ≅ G := ⟨a.hom b, b.hom a, a.hom_inv b, b.hom_inv a⟩

end DivisorPresentation

namespace SectionPair
variable {L : X.Line} (a : SectionPair L)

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

private def coord : X.Fn := X.atGen a.u / X.atGen a.v

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem coord_ne : a.coord ≠ 0 :=
  div_ne_zero (nonZeroDivisors.ne_zero (a.nu _)) (nonZeroDivisors.ne_zero (a.nv _))

private def rationalValue (U : X.Opens) (hU : genericPoint X ∈ U) :
    Γ(sheaf L,U) →+ X.Fn where
  toFun s := genericValue L U hU s / a.coord
  map_zero' := zero_div _
  map_add' _ _ := add_div _ _ _

/-- Read a regular section in the rational frame given by the two sections
of the presentation. Its poles are controlled exactly by the Weil divisor. -/
def presentation (hn : ∀ x : X, IsIntegrallyClosed (X.Os x)) :
    DivisorPresentation a.weil (sheaf L) where
  value := a.rationalValue
  injective U hU := fun _ _ e =>
    genericValue_injective U hU ((div_left_inj₀ a.coord_ne).mp e)
  smul U hU r s := (mul_div_assoc _ _ _)
  natural _ _ _ := rfl
  range_iff U hU f := by
    change (∃ s, genericValue L U hU s / a.coord = f) ↔ _
    simp only [div_eq_iff a.coord_ne]
    rw [genericValue_range, coord, ← mul_div_assoc]
    exact a.section_on_iff hn U f

/-- The divisorial sheaf presented by the pole inequalities represents L. -/
def divisorIso (hn : ∀ x : X, IsIntegrallyClosed (X.Os x)) {F : X.Modules}
    (h : DivisorPresentation a.weil F) : F ≅ sheaf L :=
  h.iso (a.presentation hn)

theorem divisorIso_value (hn : ∀ x : X, IsIntegrallyClosed (X.Os x)) {F : X.Modules}
    (h : DivisorPresentation a.weil F) (U : X.Opens) (hU : genericPoint X ∈ U) (s : Γ(F,U)) :
    (a.presentation hn).value U hU ((a.divisorIso hn h).hom.app U s) = h.value U hU s :=
  h.transfer_value (a.presentation hn) U hU s

end SectionPair
end MSPN.KV
end
end

/-! ## Cartier -/
section
/-! Local equations for the Weil divisor associated with a presentation of
a line bundle. Work over the single function field of an integral scheme. -/
noncomputable section
namespace MSPN.KV
open AlgebraicGeometry TopologicalSpace
open OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {L : X.Line}

/-- A rational local equation on each member of an open cover.
The condition uses every Stacks prime divisor that meets the open. -/
def LocallyPrincipal (D : IntegralDiv X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ f : X.Fn, f ≠ 0 ∧
    ∀ P : PrimeDivisor X, (P.support ∩ U).Nonempty → D P = fnOrder P f

/-- The valuation used by the MMP divisorial sheaf transports to the one
used for pole bounds, independently of which fraction field is chosen. -/
theorem ordFrac_transport {R K K' : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Field K] [Field K'] [Algebra R K] [Algebra R K']
    [IsFractionRing R K] [IsFractionRing R K'] (e : K ≃ₐ[R] K') (f : K) :
    Ring.ordFrac R (e f) = Ring.ordFrac R f := by
  obtain ⟨r,t,_,rfl⟩ := IsFractionRing.div_surjective R f
  rw [map_div₀, AlgEquiv.commutes, AlgEquiv.commutes, map_div₀, map_div₀,
    Ring.ordFrac_eq_ord, Ring.ordFrac_eq_ord, Ring.ordFrac_eq_ord, Ring.ordFrac_eq_ord]

/-- Evaluate at a height-one stalk using its abstract fraction field,
as in the MMP construction of the order homomorphism. -/
theorem valuation_eq_order (P : PrimeDivisor X) {f : X.Fn} (hf : f ≠ 0) :
    let R := X.presheaf.stalk P.genericPoint
    letI : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le (prime_coheight P).le
    Ring.ordFrac R (IsLocalization.algEquiv (nonZeroDivisors R) X.functionField
      (FractionRing R) f) = WithZero.exp (fnOrder P f) := by
  let R := X.presheaf.stalk P.genericPoint
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le (prime_coheight P).le
  let e := IsLocalization.algEquiv (nonZeroDivisors R) X.functionField (FractionRing R)
  refine (ordFrac_transport e f).trans ?_
  exact (Scheme.ord_eq_iff (prime_coheight P) (f := f) hf).mp rfl

namespace SectionPair
variable (a : SectionPair L)

def generator : X.Fn := X.atGen a.u / X.atGen a.v

omit [AlgebraicGeometry.IsNoetherian X] in
theorem generator_ne : a.generator ≠ 0 :=
  div_ne_zero (nonZeroDivisors.ne_zero (a.nu _)) (nonZeroDivisors.ne_zero (a.nv _))

def equation (w : X.Rawˣ) : X.Fn := a.generator / X.atGen w

omit [AlgebraicGeometry.IsNoetherian X] in
theorem equation_ne (w : X.Rawˣ) : a.equation w ≠ 0 :=
  div_ne_zero a.generator_ne (X.atGen_unit_ne_zero w)

omit [AlgebraicGeometry.IsNoetherian X] in
/-- Compute the rational function in the chosen local frame. -/
theorem equation_at {x : X} {w : X.Rawˣ} (hw : L.RegAt x w.val) :
    a.equation w = X.toFn x (a.u x) / X.toFn x (a.v x) / X.toFn x (w.val x) := by
  have hc := a.coeff_generic x 1
  rw [one_mul, one_mul] at hc
  rw [← hc, hw.toFn, mul_div_mul_left _ _ (L.coeff_ne_zero x)]
  rfl

theorem equation_order (P : PrimeDivisor X) {w : X.Rawˣ}
    (hw : L.RegAt P.genericPoint w.val) :
    a.weil P = fnOrder P (a.equation w) := by
  have unit := Pi.isUnit_iff.mp w.isUnit P.genericPoint
  have nu := nonZeroDivisors.ne_zero (a.nu P.genericPoint)
  have nv := nonZeroDivisors.ne_zero (a.nv P.genericPoint)
  have i := X.toFn_injective P.genericPoint
  have u := (map_ne_zero_iff _ i).mpr nu
  have v := (map_ne_zero_iff _ i).mpr nv
  have z := (map_ne_zero_iff _ i).mpr unit.ne_zero
  rw [a.equation_at hw, fnOrder_div P (div_ne_zero u v) z,
    fnOrder_div P u v, fnOrder_stalk P nu, fnOrder_stalk P nv,
    fnOrder_stalk P unit.ne_zero, Ring.ord_of_isUnit unit, ENat.toNat_zero,
    Nat.cast_zero, sub_zero, weil, Finsupp.sub_apply, sectionOrder_apply, sectionOrder_apply]

theorem cartier : LocallyPrincipal a.weil := by
  intro x
  obtain ⟨w,hw⟩ := L.exists_frame' x
  obtain ⟨V,hV,oV,hx⟩ := mem_nhds_iff.mp hw.eventually
  let U : X.Opens := ⟨V,oV⟩
  refine ⟨U,hx,a.equation w,a.equation_ne w, fun P hP => ?_⟩
  exact a.equation_order P (hV ((prime_meets_iff P U).mp hP))

/-- Changing the presentation of one line bundle changes its divisor by
the principal divisor of a single nonzero rational function. -/
theorem difference_principal (b : SectionPair L) :
    ∃ f : X.Fn, f ≠ 0 ∧ ∀ P : PrimeDivisor X, (a.weil - b.weil) P = fnOrder P f := by
  refine ⟨a.generator / b.generator, div_ne_zero a.generator_ne b.generator_ne, fun P => ?_⟩
  obtain ⟨w,hw⟩ := L.exists_frame' P.genericPoint
  rw [Finsupp.sub_apply, a.equation_order P hw, b.equation_order P hw,
    ← fnOrder_div P (a.equation_ne w) (b.equation_ne w),
    equation, equation, div_div_div_cancel_right₀ (X.atGen_unit_ne_zero w)]

omit [AlgebraicGeometry.IsNoetherian X] in
/-- Local equations attached to two frames differ by a unit of each
stalk where both frames are regular. -/
theorem equation_transition {x : X} {w v : X.Rawˣ} (hw : L.RegAt x w.val)
    (hv : L.RegAt x v.val) :
    ∃ z : X.Os x, IsUnit z ∧ X.toFn x z = a.equation w / a.equation v := by
  have wu := Pi.isUnit_iff.mp w.isUnit x
  obtain ⟨r,hr⟩ := wu.exists_right_inv
  refine ⟨v.val x * r, (Pi.isUnit_iff.mp v.isUnit x).mul
    (IsUnit.of_mul_eq_one (w.val x) ((mul_comm _ _).trans hr)), ?_⟩
  have er : X.toFn x r = (X.toFn x (w.val x))⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← map_mul,hr,map_one])).symm
  rw [map_mul, er, ← div_eq_mul_inv, hv.toFn, hw.toFn,
      mul_div_mul_left _ _ (L.coeff_ne_zero x), equation, equation,
      div_div_div_cancel_left₀ _ _ a.generator_ne]

end SectionPair
end MSPN.KV

end
end

/-! ## Model -/
section
/-! Explicit divisorial data over an algebraically closed field. The positivity
hypotheses are stated entirely in terms of the divisor and its spaces of sections. -/
noncomputable section
namespace MSPN.KV
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)
open scoped Classical

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [AlgebraicGeometry.IsNoetherian X]

/-- A positive multiple is Cartier. It has sections on every test curve
and its space of rational functions grows in the dimension of the scheme. -/
def PositiveMultiple (p : X ⟶ sp k) (normal : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (n : ℕ) (M : RationalDiv X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ D : IntegralDiv X, rational D = (m : ℚ) • M ∧ LocallyPrincipal D ∧
    (∃ G : X.Modules, Nonempty (DivisorPresentation D G) ∧
      ∀ {C : Scheme.{0}} [IsIntegral C] (i : C ⟶ X) [IsClosedImmersion i],
        topologicalKrullDim C = 1 →
        ∃ s : ((Scheme.Modules.pullback i).obj G).sections, s.eval (.op ⊤) ≠ 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℤ, ∀ z : ℤ, b ≤ z →
      c * (z : ℝ)^n < (divisorH0 p normal (z • D) : ℝ)

omit [IsIntegral X] in
theorem SectionPair.primeSNC [CharZero k] (p : X ⟶ sp k) [Smooth p]
    {L N : X.Line} (a : SectionPair L) (d : Correction L N) :
    PrimeSNC p (fraction (a.nefPart d)).support :=
  primeSNC_of_crossing p d.reduced d.crossing _ fun E he hu =>
    Finsupp.mem_support_iff.mp (a.fraction_support d he) ((sectionOrder_eq_zero_iff _ _ E).mpr hu)

theorem SectionPair.positive [CharZero k] (p : X ⟶ sp k) [IsProjective p]
    {L N : X.Line} (a : SectionPair L) (d : Correction L N)
    (normal : ∀ x : X, IsIntegrallyClosed (X.Os x)) (b : Geometry.Big N) :
    ∃ n : ℕ, topologicalKrullDim X = n ∧ PositiveMultiple p normal n (a.nefPart d) := by
  let t := a.corrected d
  obtain ⟨n,hd,growth⟩ := t.divisor_growth p normal b
  refine ⟨n,hd,d.Q,d.pos,t.weil,a.clear_denominator d,t.cartier,?_,growth⟩
  exact ⟨sheaf N,⟨t.presentation normal⟩,fun i _ _ => nonzero_pullback d.generated (Iso.refl _) i⟩

theorem SectionPair.roundUpIso {L N : X.Line} (a : SectionPair L) (d : Correction L N)
    (normal : ∀ x : X, IsIntegrallyClosed (X.Os x)) {F : X.Modules}
    (pr : DivisorPresentation (up (a.nefPart d)) F) :
    Nonempty (F ≅ sheaf L) := by
  rw [a.roundUp d] at pr
  exact ⟨a.divisorIso normal pr⟩

theorem realize [CharZero k] (p : X ⟶ sp k) [IsProjective p] [Smooth p]
    {L N : X.Line} (h : RootData L N) (b : Geometry.Big N) :
    ∃ (n : ℕ) (M : RationalDiv X), topologicalKrullDim X = n ∧
      PositiveMultiple p (Geometry.normal_of_smooth p) n M ∧
      PrimeSNC p (fraction M).support ∧ LocallyPrincipal (up M) ∧
      Nonempty (DivisorPresentation (up M) (sheaf L)) := by
  obtain ⟨a⟩ := SectionPair.exists_pair p L
  obtain ⟨d⟩ := h.correction
  obtain ⟨n,hd,v⟩ := a.positive p d (Geometry.normal_of_smooth p) b
  refine ⟨n,a.nefPart d,hd,v,a.primeSNC p d,?_⟩
  rw [a.roundUp d]
  exact ⟨a.cartier,⟨a.presentation (Geometry.normal_of_smooth p)⟩⟩

end MSPN.KV

end
end

/-! ## Factors -/
section
/-! Rational functions on irreducible components.
Adapted to arbitrary choices of the component and the fraction field proof,
from AxiomMath/MMP (Apache 2.0), revision 53e5ba1a99cff54a19cae10b910942ef991710e2,
Divisor/Basic, Divisor/Principal and MMP/Threefold/AffineBaseLogTerminalModel.
No MMP instance or declaration is imported here. -/
noncomputable section
namespace MSPN.KV.Factors
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

variable {X : Scheme.{0}} [IsIntegral X]

abbrev point (Z : irreducibleComponents X) : X := Z.2.1.genericPoint

theorem point_eq (Z : irreducibleComponents X) : point Z = genericPoint X := by
  have h : IsGenericPoint (point Z) Z.1 :=
    Z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.2)
  have e : Z.1 = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using Z.2
  rw [e] at h
  exact h.eq (genericPoint_spec X)

abbrev Idx (U : X.Opens) := {Z : irreducibleComponents X // point Z ∈ U}
abbrev Product (U : X.Opens) := ∀ Z : Idx U, X.presheaf.stalk (point Z.1)

def idx (U : X.Opens) (h : genericPoint X ∈ U) : Idx U :=
  ⟨⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩, by rw [point_eq]; exact h⟩

/-- An integral scheme has exactly one irreducible component. -/
theorem irreducibleComponents_eq (Z Z' : irreducibleComponents X) : Z = Z' := by
  have h : ∀ Z : irreducibleComponents X, (Z : Set X) = Set.univ := fun Z => by
    have h1 : (Z : Set X) ∈ ({Set.univ} : Set (Set X)) := by
      rw [← irreducibleComponents_eq_singleton]; exact Z.2
    exact h1
  exact Subtype.ext ((h Z).trans (h Z').symm)

/-- Generization from the generic point of a component to the function field. -/
noncomputable abbrev toFF (Z : irreducibleComponents X) :
    X.presheaf.stalk (point Z) →+* X.functionField :=
  (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial :
    genericPoint X ⤳ point Z)).hom

omit [IsIntegral X] in
theorem stalkSpecializes_bijective_of_eq {x y : X} (h : x ⤳ y) (e : x = y) :
    Function.Bijective (X.presheaf.stalkSpecializes h).hom := by
  subst e
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact ⟨fun _ _ h => h, fun a => ⟨a, rfl⟩⟩

theorem toFF_bijective (Z : irreducibleComponents X) : Function.Bijective (toFF Z) :=
  stalkSpecializes_bijective_of_eq _ (point_eq Z).symm

/-- The value in the function field of a section of `𝒦_X` over a nonempty open. -/
noncomputable def sectionValue {W : X.Opens}
    (Z : {Z : irreducibleComponents X // point Z ∈ W}) :
    Product W →+* X.functionField :=
  (toFF Z.1).comp (Pi.evalRingHom _ Z)

theorem sectionValue_eq {W : X.Opens}
    (Z Z' : {Z : irreducibleComponents X // point Z ∈ W}) :
    sectionValue Z = sectionValue Z' := by
  obtain rfl : Z = Z' := Subtype.ext (irreducibleComponents_eq _ _)
  rfl

theorem sectionValue_bijective {W : X.Opens}
    (Z : {Z : irreducibleComponents X // point Z ∈ W}) :
    Function.Bijective (sectionValue Z) := by
  refine ⟨fun φ ψ h => ?_, fun t => ?_⟩
  · have h' : φ Z = ψ Z := (toFF_bijective Z.1).1 h
    funext Z'
    obtain rfl : Z' = Z := Subtype.ext (irreducibleComponents_eq _ _)
    exact h'
  · obtain ⟨s, hs⟩ := (toFF_bijective Z.1).2 t
    refine ⟨fun Z' => ?_, ?_⟩
    · obtain ⟨Z', hZ'⟩ := Z'
      obtain rfl : Z' = Z.1 := irreducibleComponents_eq _ _
      exact s
    · exact hs

variable [AlgebraicGeometry.IsNoetherian X]

theorem valuation_compat (P : PrimeDivisor X) (y : X) (e : y = genericPoint X)
    (h : y ⤳ P.genericPoint)
    (hf : letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
          IsFractionRing (X.presheaf.stalk P.genericPoint) (X.presheaf.stalk y))
    (s : X.presheaf.stalk y) :
    let R := X.presheaf.stalk P.genericPoint
    letI : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le (prime_coheight P).le
    letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    letI := hf
    Ring.ordFrac R (IsLocalization.algEquiv (nonZeroDivisors R) (X.presheaf.stalk y)
      (FractionRing R) s) = Scheme.ordHom P.genericPoint (prime_coheight P)
        ((X.presheaf.stalkSpecializes (genericPoint_specializes y)).hom s) := by
  subst y
  let R := X.presheaf.stalk P.genericPoint
  let : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le (prime_coheight P).le
  change Ring.ordFrac R (IsLocalization.algEquiv (nonZeroDivisors R) X.functionField
    (FractionRing R) s) = _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact ordFrac_transport _ (show X.functionField from s)

omit [AlgebraicGeometry.IsNoetherian X] in
theorem fraction (P : PrimeDivisor X) (y : X) (e : y = genericPoint X)
    (h : y ⤳ P.genericPoint) :
    letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsFractionRing (X.presheaf.stalk P.genericPoint) (X.presheaf.stalk y) := by
  subst y
  exact inferInstanceAs (IsFractionRing (X.presheaf.stalk P.genericPoint) X.functionField)

variable (c : PrimeDivisor X → irreducibleComponents X)

def componentVal (P : PrimeDivisor X) (s : X.presheaf.stalk (point (c P))) : WithZero (Multiplicative ℤ) :=
  let R := X.presheaf.stalk P.genericPoint
  let h : point (c P) ⤳ P.genericPoint := by rw [point_eq]; exact genericPoint_specializes _
  letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  letI := fraction P _ (point_eq _) h
  letI : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le (prime_coheight P).le
  Ring.ordFrac R (IsLocalization.algEquiv (nonZeroDivisors R) (X.presheaf.stalk (point (c P)))
    (FractionRing R) s)

def Allowed (D : IntegralDiv X) (U : X.Opens) (φ : Product U) : Prop :=
  ∀ (P : PrimeDivisor X) (h : (P.support ∩ U).Nonempty),
    let t : Idx U := ⟨c P, by
      rw [point_eq]
      exact (genericPoint_specializes _).mem_open U.isOpen ((prime_meets_iff _ _).mp h)⟩
    φ t = 0 ∨ WithZero.exp (-(D P)) ≤ componentVal c P (φ t)

theorem allowed_iff (D : IntegralDiv X) {U : X.Opens} (i : Idx U) (φ : Product U) :
    Allowed c D U φ ↔ DivisorialOn D U (sectionValue i φ) := by
  refine forall_congr' fun P => forall_congr' fun h => ?_
  let t : Idx U := ⟨c P, by
    rw [point_eq]
    exact (genericPoint_specializes _).mem_open U.isOpen ((prime_meets_iff _ _).mp h)⟩
  rw [sectionValue_eq i t]
  change (φ t = 0 ∨ WithZero.exp (-(D P)) ≤ componentVal c P (φ t)) ↔
    OrderBound P (-(D P)) (toFF (c P) (φ t))
  have e : componentVal c P (φ t) = Scheme.ordHom P.genericPoint (prime_coheight P)
      (toFF (c P) (φ t)) := by
    have hs : point (c P) ⤳ P.genericPoint := by rw [point_eq]; exact genericPoint_specializes _
    exact valuation_compat P _ (point_eq _) hs (fraction P _ (point_eq _) hs) _
  refine or_congr ?_ ?_
  · exact (map_eq_zero_iff (toFF (c P)) (toFF_bijective (c P)).1).symm
  · rw [e]

/-- If the inclusion of the divisorial sheaf is given by the standard
component formula, evaluation at its only factor gives a presentation. -/
def presentation (D : IntegralDiv X) (F : X.Modules)
    (inc : ∀ U : X.Opens, Γ(F, U) →+ Product U)
    (inj : ∀ U, Function.Injective (inc U))
    (scalar : ∀ (U : X.Opens) (r : Γ(X,U)) (s : Γ(F,U)) (i : Idx U),
      inc U (r • s) i = X.presheaf.germ U (point i.1) i.2 r * inc U s i)
    (res : ∀ {U V : X.Opens} (e : V ⟶ U) (s : Γ(F,U)) (i : Idx V),
      inc V (F.presheaf.map e.op s) i = inc U s ⟨i.1,e.le i.2⟩)
    (image : ∀ (U : X.Opens) (φ : Product U), (∃ s, inc U s = φ) ↔ Allowed c D U φ) :
    DivisorPresentation D F where
  value U hU := (sectionValue (idx U hU)).toAddMonoidHom.comp (inc U)
  injective U hU := (sectionValue_bijective (idx U hU)).1.comp (inj U)
  smul U hU r s := by
    let i := idx U hU
    change toFF i.1 (inc U (r • s) i) =
      (show X.functionField from X.germOs U (genericPoint X) hU r) * toFF i.1 (inc U s i)
    rw [scalar, map_mul]
    exact congrArg (· * toFF i.1 (inc U s i))
      (TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf i.2
        (genericPoint_specializes (point i.1)) r)
  natural {U V} e hV s := by
    let i := idx V hV
    change toFF i.1 (inc V (F.presheaf.map e.op s) i) =
      toFF i.1 (inc U s ⟨i.1,e.le i.2⟩)
    rw [res]
  range_iff U hU f := by
    let i := idx U hU
    obtain ⟨φ,rfl⟩ := (sectionValue_bijective i).2 f
    change (∃ s, sectionValue i (inc U s) = sectionValue i φ) ↔ _
    simp only [(sectionValue_bijective i).1.eq_iff, image, allowed_iff c D i φ]

abbrev Functions (Y : Scheme.{0}) :=
  ∀ Z : irreducibleComponents Y, Y.presheaf.stalk (point Z)

omit [AlgebraicGeometry.IsNoetherian X] in
theorem unit_lift (f : X.Fn) (hf : f ≠ 0) :
    ∃ φ : (Functions X)ˣ, ∀ Z : irreducibleComponents X, toFF Z (φ.val Z) = f := by
  let e (Z : irreducibleComponents X) := RingEquiv.ofBijective (toFF Z) (toFF_bijective Z)
  let g : X.functionField →+* Functions X :=
    RingHom.pi fun Z => (e Z).symm.toRingHom
  refine ⟨Units.map g.toMonoidHom (Units.mk0 (show X.functionField from f) hf), fun Z => ?_⟩
  exact (e Z).apply_symm_apply f

/-- The MMP local equation criterion, for any choice of component.
Use the lemma valuation_component to identify the supplied additive orders. -/
theorem cartier (ord : PrimeDivisor X → (Functions X)ˣ → ℤ)
    (hv : ∀ P φ, componentVal c P (φ.val (c P)) = WithZero.exp (ord P φ))
    (D : IntegralDiv X) (hD : LocallyPrincipal D) :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ φ : (Functions X)ˣ,
      ∀ P : PrimeDivisor X, (P.support ∩ U).Nonempty → D P = ord P φ := by
  intro x
  obtain ⟨U,hU,f,hf,h⟩ := hD x
  obtain ⟨φ,hφ⟩ := unit_lift f hf
  refine ⟨U,hU,φ,fun P hp => ?_⟩
  rw [h P hp]
  apply (Scheme.ord_eq_iff (prime_coheight P) (f := f) hf).mpr
  have hs : point (c P) ⤳ P.genericPoint := by rw [point_eq]; exact genericPoint_specializes _
  have e : componentVal c P (φ.val (c P)) = Scheme.ordHom P.genericPoint (prime_coheight P)
      (toFF (c P) (φ.val (c P))) :=
    valuation_compat P _ (point_eq _) hs (fraction P _ (point_eq _) hs) _
  rw [hφ, hv] at e
  exact e.symm

end MSPN.KV.Factors

end
end

/-! ## Rank -/
section
/-! Section ranks and asymptotic growth are independent of the chosen
divisorial sheaves representing the multiples of the divisor. -/
noncomputable section
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [AlgebraicGeometry.IsNoetherian X]

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem generic_constant (p : X ⟶ Sp k) (c : k) :
    (show X.Fn from X.germOs ⊤ (genericPoint X) trivial
      (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom c)) = p.spFn c := by
  rw [p.spFn_apply, X.atGen_apply, p.spCoord_def, p.rawMap_apply, Sp.raw_eq_germ]
  erw [p.mapOs_germOs]
  rfl

namespace DivisorPresentation
variable {D : IntegralDiv X} {F : X.Modules}
    (a : DivisorPresentation D F) (p : X ⟶ Sp k)
    (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))

def globalEquiv :
    letI : Module k Γ(F, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
    letI := p.spFn.toAlgebra
    Γ(F, ⊤) ≃ₗ[k] ↥(divisorSpace p hn D) := by
  let r := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  letI : Module k Γ(F, ⊤) := Module.compHom _ r
  letI := p.spFn.toAlgebra
  let v : Γ(F, ⊤) →ₗ[k] X.Fn :=
    { toFun := a.value ⊤ trivial
      map_add' := map_add _
      map_smul' := by
        intro c s
        change a.value ⊤ trivial (r c • s) = p.spFn c * _
        exact (a.smul ⊤ trivial (r c) s).trans
          (congrArg (fun x : X.Fn => x * a.value ⊤ trivial s) (generic_constant p c)) }
  have hr : LinearMap.range v = divisorSpace p hn D := by
    ext f
    change (∃ s, a.value ⊤ trivial s = f) ↔ ∀ P : PrimeDivisor X, OrderBound P (-(D P)) f
    refine (a.range_iff ⊤ trivial f).trans ?_
    simp only [DivisorialOn, prime_meets_iff, Opens.mem_top, forall_true_left]
  exact (LinearEquiv.ofInjective v (a.injective ⊤ trivial)).trans (LinearEquiv.ofEq _ _ hr)

include a in
theorem rank_eq : sheafRank p F = divisorH0 p hn D :=
  letI : Module k Γ(F, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  letI := p.spFn.toAlgebra
  (a.globalEquiv p hn).finrank_eq

end DivisorPresentation

theorem growth_of_presentations {p : X ⟶ Sp k}
    {hn : ∀ x : X, IsIntegrallyClosed (X.Os x)} {n : ℕ} {D : IntegralDiv X}
    (growth : ∃ c : ℝ, 0 < c ∧ ∃ b : ℤ, ∀ z : ℤ, b ≤ z →
      c * (z : ℝ)^n < (divisorH0 p hn (z • D) : ℝ))
    (G : ℤ → X.Modules) (hG : ∀ z, Nonempty (DivisorPresentation (z • D) (G z))) :
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℤ, ∀ z : ℤ, b ≤ z →
      c * (z : ℝ)^n < (sheafRank p (G z) : ℝ) := by
  obtain ⟨c,hc,b,hb⟩ := growth
  refine ⟨c,hc,b,fun z hz => ?_⟩
  rw [(hG z).some.rank_eq p hn]
  exact hb z hz

end MSPN.KV
end
end

/-! ## Curve -/
section
/-! Transport of test-curve sections through the choice of divisorial sheaf.
The section is detected by its component at the top open, as in Stacks 0B40. -/
namespace MSPN.KV
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- Sections with nonzero evaluation are invariant under sheaf isomorphisms. -/
theorem nonzero_section_of_iso {F G : X.Modules} (e : F ≅ G)
    (s : F.sections) (hs : s.eval (.op ⊤) ≠ 0) :
    ∃ t : G.sections, t.eval (.op ⊤) ≠ 0 := by
  let v := e.hom.app ⊤ (s.eval (.op ⊤))
  have hv : v ≠ 0 := by
    intro h
    exact hs ((ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
      (h.trans (map_zero (e.hom.app ⊤).hom).symm))
  refine ⟨SheafCuts.sectionFamily (L := G) v, ?_⟩
  change G.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op v ≠ 0
  rw [show (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ from rfl, G.presheaf.map_id]
  exact hv

variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

/-- The same prime-divisor inequalities give the same test on every curve. -/
theorem DivisorPresentation.curve_sections {D : IntegralDiv X} {F G : X.Modules}
    (a : DivisorPresentation D F) (b : DivisorPresentation D G)
    {C : Scheme.{0}} (i : C ⟶ X)
    (h : ∃ s : ((Scheme.Modules.pullback i).obj F).sections, s.eval (.op ⊤) ≠ 0) :
    ∃ t : ((Scheme.Modules.pullback i).obj G).sections, t.eval (.op ⊤) ≠ 0 := by
  obtain ⟨s,hs⟩ := h
  exact nonzero_section_of_iso ((Scheme.Modules.pullback i).mapIso (a.iso b)) s hs

/-- One and the same integral multiple works for the section-growth condition
and for the test-curve sections of any chosen divisorial representative.
The scalar identity uses the integer convention of intersectionNumber_eq_of_smul. -/
theorem PositiveMultiple.curve_sections {p : X ⟶ sp k}
    {normal : ∀ x : X, IsIntegrallyClosed (X.Os x)}
    {n : ℕ} {M : RationalDiv X} (h : PositiveMultiple p normal n M) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : IntegralDiv X, rational D = (m : ℤ) • M ∧ LocallyPrincipal D ∧
    (∃ G : X.Modules, Nonempty (DivisorPresentation D G)) ∧
    (∀ F : X.Modules, DivisorPresentation D F →
      ∀ (C : Scheme.{0}) (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C] [IsProper (i ≫ p)],
        topologicalKrullDim C = 1 →
        ∃ s : ((Scheme.Modules.pullback i).obj F).sections, s.eval (.op ⊤) ≠ 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℤ, ∀ z : ℤ, b ≤ z →
      c * (z : ℝ)^n < (divisorH0 p normal (z • D) : ℝ) := by
  obtain ⟨m,hm,D,he,hc,⟨G,⟨a⟩,hg⟩,big⟩ := h
  refine ⟨m,hm,D,?_,hc,⟨G,⟨a⟩⟩,?_,big⟩
  · rw [he, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  · intro F b C i _ _ _ hd
    exact a.curve_sections b i (hg i hd)

end MSPN.KV
end

/-! ## Numerical -/
section
/-! Growth and intersection tests in a chosen divisorial sheaf model.
The last lemma uses the rules of Stacks 0B40 and
MMP.Mori.QDivisor.intersectionNumber_eq_of_smul as explicit arguments. -/
namespace MSPN.KV.PositiveMultiple
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [AlgebraicGeometry.IsNoetherian X] {p : X ⟶ sp k}
  {normal : ∀ x : X, IsIntegrallyClosed (X.Os x)} {n : ℕ} {M : RationalDiv X}
  (h : PositiveMultiple p normal n M)
  (F : IntegralDiv X → X.Modules) (reprF : ∀ D, DivisorPresentation D (F D))
  (cart : IntegralDiv X → Prop) (hc : ∀ D, LocallyPrincipal D → cart D)

include h hc reprF in
theorem big (hd : topologicalKrullDim X = n) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : IntegralDiv X, rational D = (m : ℚ) • M ∧ cart D ∧
      ∃ r : ℕ, topologicalKrullDim X = r ∧ ∃ c : ℝ, 0 < c ∧ ∃ b : ℤ, ∀ z : ℤ, b ≤ z →
        c * (z : ℝ)^r < (sheafRank p (F (z • D)) : ℝ) := by
  obtain ⟨m,hm,D,he,hD,_,g⟩ := h
  exact ⟨m,hm,D,he,hc D hD,n,hd,
    growth_of_presentations g (fun z => F (z • D)) (fun _ => ⟨reprF _⟩)⟩

include h hc in
theorem qCartier :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ D : IntegralDiv X, rational D = m • M ∧ cart D := by
  obtain ⟨m,hm,D,he,hD,_⟩ := h.curve_sections
  exact ⟨m,by omega,D,he,hc D hD⟩

include h hc reprF in
theorem nonnegative {C : Scheme.{0}} (i : C ⟶ X) [IsClosedImmersion i]
    [IsIntegral C] [IsProper (i ≫ p)] (dim : topologicalKrullDim C = 1)
    (inter : ℚ) (deg : ∀ D, cart D → ℤ)
    (sect : ∀ D (hD : cart D) (s : ((Scheme.Modules.pullback i).obj (F D)).sections),
      s.eval (.op ⊤) ≠ 0 → 0 ≤ deg D hD)
    (scale : ∀ {m : ℕ}, 0 < m → ∀ D (hD : cart D), rational D = (m : ℤ) • M →
      inter = (deg D hD : ℚ) / m) :
    0 ≤ inter := by
  obtain ⟨m,hm,D,he,hD,_,curves,_⟩ := h.curve_sections
  obtain ⟨s,hs⟩ := curves _ (reprF D) C i dim
  rw [scale hm D (hc D hD) he]
  exact div_nonneg (by exact_mod_cast sect D (hc D hD) s hs) (Nat.cast_nonneg _)

end MSPN.KV.PositiveMultiple

end

/-! ## Apply -/
section
/-!
From round-up vanishing over the algebraic closure of the rationals
to the original all-extensions statement.
RoundUpVanishing remains an explicit hypothesis.
-/
noncomputable section
namespace MSPN.KV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open Geometry.Bridge (sheaf)

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- The same tensor and exterior constructions used by the MMP statement,
with the exterior-algebra abbreviation expanded. -/
abbrev adjoint (p : X ⟶ sp K) (n : ℕ) (F : X.Modules) : X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor.{0,0,0,0,0} X.toRingedSpace.sheaf).obj
      (Wedge.power p.relativeDifferentials n)).obj F

theorem adjoint_iso [CharZero K] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (p : X ⟶ sp K) [Smooth p] [IsProper p] {n : ℕ} (hd : topologicalKrullDim X = n)
    {L : X.Line} {D : IntegralDiv X} {F : X.Modules}
    (a : DivisorPresentation D F) (b : DivisorPresentation D (sheaf L)) :
    Nonempty (adjoint p n F ≅ sheaf (Geometry.canonical p * L)) := by
  obtain ⟨e⟩ := canonical_iso_of_exterior p hd (Wedge.universal p.relativeDifferentials n)
  exact tensorLineIso_of_iso e (a.iso b)

/-- No particular choice of a small derived category is required. -/
def DerivedVanishes (p : X ⟶ sp K) (F : X.Modules) : Prop :=
  ∃ (_ : HasDerivedCategory.{0} X.Modules) (_ : HasDerivedCategory.{0} (ModuleCat.{0} K)),
    ∀ i : ℤ, 0 < i → Subsingleton (Derived.group K p F i)

theorem field_of_derived (p : X ⟶ sp K) {F G : X.Modules} (e : F ≅ G)
    (v : DerivedVanishes p F) (j : ℕ) (hj : 0 < j) :
    Subsingleton (cohomologyOverField K p G j) := by
  obtain ⟨dX,dK,h⟩ := v
  have hF := (Derived.group_iff K p F j).mp (h j (by exact_mod_cast hj))
  let T := (SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).rightDerived j
  have : Subsingleton (T.obj F) := hF
  exact (T.mapIso e).symm.toLinearEquiv.toEquiv.subsingleton

/-- Vanishing for a rational divisor, expressed on the actual Stacks prime
divisors and using pole inequalities to specify a divisorial sheaf.
This formulation requires only one such representative of the round-up. -/
def RoundUpVanishing (k : Type) [Field k] : Prop :=
  ∀ {Z : Scheme.{0}} [IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z]
    (p : Z ⟶ sp k) [Smooth p] [IsProper p],
    (∃ d : ℕ, ∃ i : Z ⟶ projectiveSpaceOver d (sp k),
      IsClosedImmersion i ∧ i ≫ (projectiveSpaceOver d (sp k) ↘ sp k) = p) →
    ∀ (n : ℕ), topologicalKrullDim Z = n →
    ∀ M : RationalDiv Z, PositiveMultiple p (Geometry.normal_of_smooth p) n M →
    PrimeSNC p (fraction M).support → LocallyPrincipal (up M) →
    ∃ F : Z.Modules, Nonempty (DivisorPresentation (up M) F) ∧ DerivedVanishes p (adjoint p n F)

theorem closedField_of_roundUp [CharZero K] (van : RoundUpVanishing K) :
    ClosedFieldVanishing K := by
  intro Z hZ p sm hp L N d b
  have : IsProper p := IsProjective.isProper p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : AlgebraicGeometry.IsNoetherian Z := {}
  obtain ⟨n,M,hd,hpos,hsnc,hcart,⟨hL⟩⟩ := realize p d b
  obtain ⟨F,⟨hF⟩,v⟩ := van p (stacks_projective p) n hd M hpos hsnc hcart
  obtain ⟨e⟩ := adjoint_iso p hd hF hL
  exact field_of_derived p e v

theorem kawamata_of_roundUp (van : RoundUpVanishing (AlgebraicClosure ℚ)) :
    MSPN.KawamataViehweg :=
  kawamata_of_Qbar (closedField_of_roundUp van)

theorem uniform_of_roundUp (van : RoundUpVanishing (AlgebraicClosure ℚ))
    (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) : MSPN.Uniform N d D :=
  MSPN.uniform_of_kawamata_viehweg N d D hd hD (kawamata_of_roundUp van)

end MSPN.KV
end
end

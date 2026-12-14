import MSPN.ResolvedProduct
import MSPN.OpenPolarization

/-! # Triviality of all vertical corrections over the generic base point -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open SheafCuts SectionHeight
open scoped Classical nonZeroDivisors
noncomputable section

variable {X B : Scheme.{0}} {H A Δ : B.Line} {b n a q Q j : ℕ}

structure OpenProduct (H A Δ : B.Line) (n a q Q j : ℕ) where
  Y : TotalSpace
  [compact : CompactSpace Y.X]
  [diag : IsAffineHom (pullback.diagonal (terminal.from Y.X))]
  proj : Projective Y.π
  p : Y.X ⟶ B
  [noeth : AlgebraicGeometry.IsNoetherian Y.X]
  [sep : QuasiSeparatedSpace Y.X]
  orig : Y.X.Line
  ω : Y.X.Line
  canonical : Canonical Y.π (sheaf ω)
  emptyK : Represents ω (logCanonicalBundle Y.π Y.boundary)
  base : System Y.X (Fin (a+1))
  P : Fin n → System Y.X (Fin (q+1))
  G : Fin n → System Y.X (Fin (q+1))
  original : Fin n → Y.X.Line
  image : Fin n → Y.X.Line
  baseGen : base.Generated
  pGen : ∀ i, (P i).Generated
  gGen : ∀ i, (G i).Generated
  baseRep : Represents (p.lineMap H) base.L
  origRep : ∀ i, Represents (original i) (P i).L
  imgRep : ∀ i, Represents (image i) (G i).L
  vLine : Represents (p.lineMap H * ∏ i, original i) Y.A
  big : Geometry.Big ((∏ i, image i ^ j) * p.lineMap A)
  line : OpenPolarization p Δ orig (∏ i, image i ^ j) Q

attribute [instance] OpenProduct.noeth OpenProduct.sep OpenProduct.compact OpenProduct.diag

theorem unit_isomorphism {L : X.Line} {u : X.Raw} (hu : L.Reg u)
    (h : ∀ x : X, IsUnit (u x)) : (1 : X.Line).Isomorphic L := by
  have h' : IsUnit u := Pi.isUnit_iff.mpr h
  refine ⟨h'.unit,?_⟩
  rw [mul_one]
  exact (LineBundle.Reg.eq_principalLine (u := h'.unit) hu).symm

theorem base_constant {Z : Scheme.{0}} (p : Z ⟶ B) (x : B) (h : ∀ z, p z = x) (A : B.Line) :
    (1 : Z.Line).Isomorphic (p.lineMap A) := by
  obtain ⟨u,hu⟩ := A.exists_frame' x
  have hr : (p.lineMap A).Reg (p.rawMap u.val) := by
    intro z
    apply LineBundle.RegAt.pull
    rw [h z]
    exact hu
  exact unit_isomorphism hr (Pi.isUnit_iff.mp (u.isUnit.map p.rawMap))

theorem iso_prod_one {ι : Type} (I : Finset ι) (M : ι → X.Line)
    (h : ∀ i, (1 : X.Line).Isomorphic (M i)) : (1 : X.Line).Isomorphic (∏ i ∈ I, M i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.prod_empty]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa only [one_mul] using (h i).mul ih

namespace OpenProduct
variable (R : OpenProduct H A Δ n a q Q j) (C : BaseCharge H A Δ b)

def raise (M : B.Line) (h : M.GloballyGenerated) : OpenProduct H (A*M) Δ n a q Q j where
  Y := R.Y
  proj := R.proj
  p := R.p
  orig := R.orig
  ω := R.ω
  canonical := R.canonical
  emptyK := R.emptyK
  base := R.base
  P := R.P
  G := R.G
  original := R.original
  image := R.image
  baseGen := R.baseGen
  pGen := R.pGen
  gGen := R.gGen
  baseRep := R.baseRep
  origRep := R.origRep
  imgRep := R.imgRep
  vLine := R.vLine
  line := R.line
  big := by
    rw [map_mul,← mul_assoc]
    obtain ⟨s,hs,hu⟩ := (h.pull R.p) (genericPoint R.Y.X)
    exact R.big.mul_eff ⟨s,hs,_,hu⟩

abbrev resolve : ResolvedProduct C n a q Q j where
  Y := R.Y
  proj := R.proj
  p := R.p
  V := R.line.vertical
  orig := R.orig
  ω := R.ω
  canonical := R.canonical
  emptyK := R.emptyK
  base := R.base
  P := R.P
  G := R.G
  original := R.original
  image := R.image
  baseGen := R.baseGen
  pGen := R.pGen
  gGen := R.gGen
  baseRep := R.baseRep
  origRep := R.origRep
  imgRep := R.imgRep
  vLine := R.vLine
  power := R.line.build.choose_spec.1
  big := R.big
  regular := R.line.build.choose_spec.2.1
  crossing := R.line.build.choose_spec.2.2.1

variable [IsIntegral B]

theorem generic_outside (x : R.Y.X) (hx : R.p x = genericPoint B) :
    (R.resolve C).W.outside x :=
  R.line.outside C x hx

theorem fiber_line {Y Z : Scheme.{0}} (g : Y ⟶ R.Y.X) (l : Z ⟶ Y)
    (h : ∀ z, R.p (g (l z)) = genericPoint B) :
    (l.lineMap (g.lineMap (R.ω * R.orig))).Isomorphic
      (l.lineMap (twistBy (g.lineMap ((R.resolve C).W.uncut R.ω)) (g.lineMap (R.resolve C).axis) b 0)) := by
  let W := (R.resolve C).W
  let f := l ≫ g
  have hv (i : Fin W.count) : (1 : Z.Line).Isomorphic (f.lineMap (W.P i)) := by
    apply unit_isomorphism ((W.generated i).pull f)
    intro z
    exact (f.isUnit_rawMap _ z).mpr ((R.generic_outside C (f z) (h z)).2 i)
  have hr : (1 : Z.Line).Isomorphic (f.lineMap W.rounding) := by
    rw [BoundaryPresentation.rounding,map_prod]
    apply iso_prod_one
    intro i
    rw [map_zpow]
    simpa only [one_zpow] using (hv i).zpow (ceilDivisor Q (W.f i))
  have ha : (1 : Z.Line).Isomorphic (f.lineMap (R.resolve C).axis) := by
    have e := base_constant (f ≫ R.p) (genericPoint B) h A
    rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at e
    exact e
  have htot := ((LineBundle.Isomorphic.refl (f.lineMap (R.ω * R.orig))).mul hr).mul
    (ha.pow (b+1))
  rw [one_pow,mul_one,mul_one] at htot
  have comp (M : R.Y.X.Line) : l.lineMap (g.lineMap M) = f.lineMap M := by
    simp only [f,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
  rw [twist_pos _ _ (Nat.zero_le b),Nat.sub_zero,← map_pow,← map_mul,comp,comp]
  rw [BoundaryPresentation.uncut,map_mul f.lineMap _ (_ ^ (b+1)),map_mul f.lineMap
    (R.ω * (R.resolve C).W.original),map_pow]
  exact htot

end OpenProduct
end
end MSPN

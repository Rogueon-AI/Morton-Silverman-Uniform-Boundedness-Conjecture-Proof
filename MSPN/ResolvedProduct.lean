import MSPN.BaseCharge
import MSPN.FiberValues
import MSPN.IncidenceChart

/-!
# The divisor and section systems of one resolved product

The base charge is an input shared across the products. Only one
polarization error on the product is used. Its coefficients are rounded
once. No heights, prices, restriction maps or cohomology groups are
fields of the product data.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open SheafCuts SectionHeight
open scoped Classical nonZeroDivisors
noncomputable section

variable {X B : Scheme.{0}} {H A Δ : B.Line} {b n a q Q j : ℕ}

theorem generated_of_system {α : Type} {R : X.Line} (S : System X α)
    (hs : S.Generated) (e : Represents R S.L) : R.GloballyGenerated := by
  obtain ⟨e⟩ := e
  intro x
  obtain ⟨i,hi⟩ := hs x
  exact ⟨_,raw_reg e (S.s i),(raw_generates e _ _ _).mp hi⟩

theorem generated_product (I : Fin n → X.Line) (h : ∀ i, (I i).GloballyGenerated)
    (j : ℕ) : (∏ i, I i ^ j).GloballyGenerated := by
  suffices ∀ T : Finset (Fin n), (∏ i ∈ T, I i ^ j).GloballyGenerated from this _
  intro T
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact LineBundle.globallyGenerated_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact ((h i).pow j).mul ih

structure ResolvedProduct (C : BaseCharge H A Δ b) (n a q Q j : ℕ) where
  Y : TotalSpace
  [compact : CompactSpace Y.X]
  [diag : IsAffineHom (pullback.diagonal (terminal.from Y.X))]
  proj : Projective Y.π
  p : Y.X ⟶ B
  V : Vertical p Δ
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
  power : (orig ^ Q * ∏ i, V.P i ^ (V.f i)).Isomorphic (∏ i, image i ^ j)
  big : Geometry.Big ((∏ i, image i ^ j) * p.lineMap A)
  regular : ∀ x : Y.X, (∏ i, V.s i x) ∈ (Y.X.Os x)⁰
  crossing : ∀ x : Y.X, Crossing (Ideal.span {∏ i, V.s i x})

attribute [instance] ResolvedProduct.compact ResolvedProduct.diag

namespace ResolvedProduct
variable {C : BaseCharge H A Δ b} (R : ResolvedProduct C n a q Q j)

abbrev W := C.present R.V R.orig Q
abbrev axis := R.p.lineMap A
abbrev J := R.W.rounded R.ω

theorem positive (hA : A.GloballyGenerated) :
    R.W.Positive R.Y.π R.ω R.axis (∏ i, R.image i ^ j) :=
  ⟨R.proj,R.canonical,hA.pull R.p,
    generated_product _ (fun i => generated_of_system _ (R.gGen i) (R.imgRep i)) j,
    R.big,R.power,R.regular,R.crossing⟩

theorem decompose (hQ : 0 < Q) :
    ∃ D : Decomposition R.Y n a q Q j Γ(sheaf R.J,⊤),
      D.base = R.base ∧ D.P = R.P ∧ D.G = R.G ∧ D.J = allSections R.J ∧
      D.rA = 1 ∧ D.rK = Q * C.r ∧
      ∀ x, R.W.outside x → Generates D.D D.effective x trivial :=
  R.W.decompose hQ j R.base R.P R.G (allSections R.J) R.baseGen R.pGen R.gGen
    R.ω (R.p.lineMap H) R.original R.image R.emptyK R.baseRep R.origRep R.imgRep
    R.vLine (represents_sheaf _) R.power (C.fixed_price R.V R.orig Q)

theorem compare {Y : Scheme.{0}} (g : Y ⟶ R.Y.X) :
    ∃ e : pb g (sheaf R.J) ≅ sheaf (twistBy (g.lineMap (R.W.uncut R.ω))
        (g.lineMap R.axis) b 0),
      Compatible g R.J _ e := by
  apply exists_compatible
  rw [twist_pos _ _ (Nat.zero_le b),Nat.sub_zero,← map_pow,← map_mul]
  rfl

end ResolvedProduct
end
end MSPN

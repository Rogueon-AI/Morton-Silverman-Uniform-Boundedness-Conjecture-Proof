import MSPN.VojtaBridge
import MSPN.Target
import MSPN.UniformCount

/-!
# Recovering the point field from a projective tuple
-/
namespace MSPN
open OAI.NumberTheory.Vojta CategoryTheory AlgebraicGeometry
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R]

namespace PointField
variable {ι : Type} [Fintype ι] {n : ι → ℕ}

/-- All ratios on the affine charts containing one of the tuple entries.
Each factor can have its own dimension. -/
def ratios (t : ∀ i, MSPN.Pt K (n i)) : Finset K :=
  Finset.univ.biUnion fun i =>
    ((Finset.univ : Finset (Fin (n i + 1) × Fin (n i + 1))).filter
      (fun p => (t i).rep p.2 ≠ 0)).image (fun p => (t i).rep p.1 / (t i).rep p.2)

omit [NumberField K] in
theorem mem_ratios {t : ∀ i, MSPN.Pt K (n i)} {z : K} :
    z ∈ ratios t ↔ ∃ i a b, (t i).rep b ≠ 0 ∧ (t i).rep a / (t i).rep b = z := by
  simp only [ratios, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]

theorem ratioBound {t : ∀ i, MSPN.Pt K (n i)} {X : ℝ}
    (h : ∀ i, normalizedProjectiveHeight (t i) ≤ X) :
    ∀ z ∈ ratios t, RatioBound X z := by
  intro z hz
  obtain ⟨i,a,b,hb,rfl⟩ := mem_ratios.mp hz
  refine ⟨_, (t i).rep, a, b, hb, rfl, le_trans ?_ (h i)⟩
  rw [ht, normalizedProjectiveHeight, ← Projectivization.logHeight_mk (t i).rep_nonzero,
    Projectivization.mk_rep, NumberField.totalWeight_eq_finrank]

/-- Evaluation of a rational formula at a point in its domain. -/
def RationalAt {K : Type} [Field K] [CharZero K] {α : Type} (v : α → K) (z : K) : Prop :=
  ∃ p q : MvPolynomial α ℚ, MvPolynomial.aeval v q ≠ 0 ∧
    z = MvPolynomial.aeval v p / MvPolynomial.aeval v q

theorem RationalAt.mem {K : Type} [Field K] [CharZero K] {α : Type}
    {v : α → K} {z : K} (h : RationalAt v z)
    {L : IntermediateField ℚ K} (hv : ∀ i, v i ∈ L) : z ∈ L := by
  let g : α → L := fun i => ⟨v i,hv i⟩
  have eq : L.val.comp (MvPolynomial.aeval g) = MvPolynomial.aeval v := by
    ext i
    simp [g]
  have mem (p : MvPolynomial α ℚ) : MvPolynomial.aeval v p ∈ L := by
    rw [← eq]
    exact (MvPolynomial.aeval g p).property
  obtain ⟨p,q,_,rfl⟩ := h
  exact div_mem (mem p) (mem q)

omit [NumberField K] in
private theorem over_rat {L : Type} [Field L] [CharZero L] [Algebra ℚ L]
    (v : sp L ⟶ sp ℚ) : v = spMap (algebraMap ℚ L) := by
  obtain ⟨w,rfl⟩ := Spec.map_surjective v
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (Subsingleton.elim _ _)

variable {X : Scheme.{0}} {π : X ⟶ sp ℚ} {x : AlgPt π}

/-- If an algebraic point factors through an affine open and descends to E,
then every regular function on that affine open evaluates in E. -/
theorem affine_values_descend (j : sp R ⟶ X) [IsOpenImmersion j]
    (v : R →+* AlgebraicClosure ℚ) (hv : spMap v ≫ j = x.val)
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (y : OAI.NumberTheory.Vojta.Pt π E)
    (hy : spMap E.val.toRingHom ≫ y.val = x.val) (r : R) : v r ∈ E := by
  have hs : Set.range y.val ⊆ Set.range j := by
    rintro _ ⟨t,rfl⟩
    let b : sp (AlgebraicClosure ℚ) := IsLocalRing.closedPoint (AlgebraicClosure ℚ)
    refine ⟨spMap v b, ?_⟩
    rw [← Scheme.Hom.comp_apply, hv, ← hy, Scheme.Hom.comp_apply]
    exact congrArg y.val (Subsingleton.elim _ _)
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j y.val hs)
  have he : spMap E.val.toRingHom ≫ Spec.map a = spMap v := by
    apply (cancel_mono j).mp
    rw [ha,Category.assoc,IsOpenImmersion.lift_fac,hy,hv]
  unfold spMap at he
  rw [← Spec.map_comp] at he
  have hmap := Spec.map_injective he
  have hr : E.val (a.hom r) = v r := congrArg (fun h => h.hom r) hmap
  rw [← hr]
  exact (a.hom r).property

/-- The image of the coordinate algebra generates the minimal field of
definition. This constructs the descent and proves its minimality, using
the actual scheme-valued point of the Vojta statement. -/
theorem field_of_affine (j : sp R ⟶ X) [IsOpenImmersion j]
    (r : R →+* K) (φ : K →ₐ[ℚ] AlgebraicClosure ℚ)
    (hv : spMap (φ.toRingHom.comp r) ≫ j = x.val) :
    ∃ P : FieldOfDefinition x, P.F =
      (IntermediateField.adjoin ℚ (Set.range r)).map φ := by
  let L := IntermediateField.adjoin ℚ (Set.range r)
  let E := L.map φ
  let e : L ≃ₐ[ℚ] E := L.equivMap φ
  have fin : Module.Finite ℚ E := Module.Finite.equiv e.toLinearEquiv
  have num : NumberField E := NumberField.of_module_finite ℚ E
  let v := φ.toRingHom.comp r
  have hv' (a : R) : v a ∈ E :=
    (L.mem_map).mpr ⟨r a, IntermediateField.subset_adjoin _ _ (Set.mem_range_self a), rfl⟩
  let vE := v.codRestrict E hv'
  let y : OAI.NumberTheory.Vojta.Pt π E := ⟨spMap vE ≫ j, over_rat _⟩
  have hy : spMap E.val.toRingHom ≫ y.val = x.val := by
    change spMap E.val.toRingHom ≫ spMap vE ≫ j = _
    unfold spMap
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    exact hv
  refine ⟨⟨E,num,fin,y,hy,?_⟩,rfl⟩
  intro T w hw
  apply IntermediateField.map_le_iff_le_comap.mpr
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a,rfl⟩
  exact affine_values_descend j v hv T w hw a

/-- Any presentation in the Vojta theorem has this same minimal field. -/
theorem field_unique (P Q : FieldOfDefinition x) : P.F = Q.F :=
  le_antisymm (P.minimal _ Q.desc Q.extends_eq) (Q.minimal _ P.desc P.extends_eq)

/-- Two rational coordinate expressions on an affine chart. The forward
and inverse formulas are only required at this point, with nonvanishing
denominators there. The set of ratios is finite across all factors. -/
structure Chart (x : AlgPt π) (t : ∀ i, MSPN.Pt K (n i)) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra ℚ A]
  j : sp A ⟶ X
  [open_chart : IsOpenImmersion j]
  φ : K →ₐ[ℚ] AlgebraicClosure ℚ
  r : A →ₐ[ℚ] K
  point : spMap (φ.toRingHom.comp r.toRingHom) ≫ j = x.val
  m : ℕ
  a : Fin m → A
  gen : Algebra.adjoin ℚ (Set.range a) = ⊤
  forward : ∀ z ∈ ratios t, RationalAt (fun i => r (a i)) z
  inverse : ∀ i, RationalAt (fun z : ↥(ratios t) => z.val) (r (a i))

attribute [instance] Chart.ring Chart.algebra Chart.open_chart

variable {t : ∀ i, MSPN.Pt K (n i)}

/-- The inverse formula on the affine algebra generators suffices for
every element of the chart's coordinate ring. -/
theorem Chart.field_eq (C : Chart x t) :
    IntermediateField.adjoin ℚ (Set.range C.r.toRingHom) =
      IntermediateField.adjoin ℚ (ratios t : Set K) := by
  let L := IntermediateField.adjoin ℚ (ratios t : Set K)
  let M := IntermediateField.adjoin ℚ (Set.range C.r.toRingHom)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    have h : Algebra.adjoin ℚ (Set.range C.a) ≤ L.toSubalgebra.comap C.r := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact (C.inverse i).mem (L := L)
        (fun z => IntermediateField.subset_adjoin _ _ z.property)
    rw [C.gen] at h
    rintro _ ⟨b,rfl⟩
    exact h (show b ∈ (⊤ : Subalgebra ℚ C.A) from Algebra.mem_top)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    exact (C.forward z hz).mem (L := M)
      (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (C.a i)))

/-- The actual minimal field in the published Vojta statement is precisely
the image of the field generated by the ratios. -/
theorem Chart.has_definition (C : Chart x t) :
    ∃ P : FieldOfDefinition x, P.F =
      (IntermediateField.adjoin ℚ (ratios t : Set K)).map C.φ := by
  obtain ⟨P,hP⟩ := field_of_affine C.j C.r.toRingHom C.φ C.point
  exact ⟨P, hP.trans (congrArg _ C.field_eq)⟩

/-- The isomorphism is valid for any choice of the field-of-definition
record, without identifying an arbitrary containing field with that field. -/
def Chart.equiv (C : Chart x t) (P : FieldOfDefinition x) :
    P.F ≃ₐ[ℚ] IntermediateField.adjoin ℚ (ratios t : Set K) :=
  let L := IntermediateField.adjoin ℚ (ratios t : Set K)
  let h : P.F = L.map C.φ :=
    (field_unique P C.has_definition.choose).trans C.has_definition.choose_spec
  (IntermediateField.equivOfEq h).trans (L.equivMap C.φ).symm

end PointField

namespace TotalSpace
variable {Y : TotalSpace} {p : Rates} {n m : ℕ} {Z : Set Y.X} {H E : ℝ}
    {α : Type} [Finite α] {w : α → K}

/-- Data on an affine open of the total space. No field-of-definition
record, field isomorphism or generator-height bound occurs among the inputs. -/
def ChartEvaluation (Y : TotalSpace) (p : Rates) (n m : ℕ) (Z : Set Y.X) (H E : ℝ)
    {α : Type} [Finite α] (w : α → K) : Prop :=
  ∃ (x : AlgPt Y.π) (k : ℕ) (dims : Fin k → ℕ) (t : ∀ i, MSPN.Pt K (dims i)),
    supp x.val ∉ Z ∧ Nonempty (PointField.Chart x t) ∧
    (∀ i, normalizedProjectiveHeight (t i) ≤ p.X * H) ∧
    Y.hA x ≤ n * p.C * H + E ∧
    ht w ≤ Y.hK x + (p.A + n * (p.B / p.e^m)) * H + E

theorem evaluation_of_chart {ι : Type} [Fintype ι] {dims : ι → ℕ}
    {t : ∀ i, MSPN.Pt K (dims i)} {x : AlgPt Y.π}
    (chart : PointField.Chart x t) (hx : supp x.val ∉ Z)
    (htuple : ∀ i, normalizedProjectiveHeight (t i) ≤ p.X * H)
    (ha : Y.hA x ≤ n * p.C * H + E)
    (hw : ht w ≤ Y.hK x + (p.A + n * (p.B / p.e^m)) * H + E) :
    Y.Evaluation p n m Z H E w := by
  obtain ⟨P,_⟩ := chart.has_definition
  exact ⟨x,P,PointField.ratios t,hx,⟨chart.equiv P⟩,PointField.ratioBound htuple,ha,hw⟩

theorem ChartEvaluation.evaluation (h : Y.ChartEvaluation p n m Z H E w) :
    Y.Evaluation p n m Z H E w := by
  obtain ⟨x,_,dims,t,hx,⟨chart⟩,ht,ha,hw⟩ := h
  exact evaluation_of_chart chart hx ht ha hw

end TotalSpace

end
end MSPN

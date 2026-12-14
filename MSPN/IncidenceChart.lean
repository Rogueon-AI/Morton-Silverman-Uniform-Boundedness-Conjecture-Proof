import MSPN.Spread

/-!
# Intrinsic incidence via the residue field

The image of the residue field computes the field of definition of the
generic point. An affine model and both lists of rational expressions
can be recovered from this field. In the presence of the section systems
only one inclusion must be checked.
-/
namespace MSPN
open Filter AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

namespace PointField
open MvPolynomial
variable {K : Type} [Field K] [CharZero K] {ι : Type} {n : ι → ℕ}

/-- Each element of the generated field admits a formula whose
denominator is nonzero at the given coordinates. -/
theorem rationalAt_of_closure {v : ι → K} {z : K}
    (h : z ∈ Subfield.closure (Set.range v)) : RationalAt v z := by
  have hle : Subring.closure (Set.range v) ≤ (aeval (R := ℚ) v).range.toSubring := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨X i, aeval_X _ _⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Subfield.mem_closure_iff.mp h
  by_cases hz : b = 0
  · exact ⟨0,1,by simp,by simp [hz]⟩
  obtain ⟨p,rfl⟩ := hle ha
  obtain ⟨q,rfl⟩ := hle hb
  exact ⟨p,q,hz,rfl⟩

theorem birational_of_eq [Fintype ι] {m : ℕ}
    (t : ∀ j, MSPN.Pt K (n j)) (v : Fin m → K)
    (h : Subfield.closure (Set.range v) = Subfield.closure (ratios t : Set K)) :
    Birational t v := by
  constructor
  · intro a ha
    apply rationalAt_of_closure
    rw [h]
    exact Subfield.subset_closure ha
  · intro k
    apply rationalAt_of_closure
    rw [show Set.range (fun a : ↥(ratios t) => a.val) = (ratios t : Set K) by
      ext x; exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩,← h]
    exact Subfield.subset_closure (Set.mem_range_self k)

theorem closure_generators {R : Type} [CommRing R] [Algebra ℚ R]
    (v : ι → R) (gen : Algebra.adjoin ℚ (Set.range v) = ⊤) (r : R →ₐ[ℚ] K) :
    Subfield.closure (Set.range (fun j => r (v j))) = Subfield.closure (Set.range r) := by
  apply le_antisymm
  · exact Subfield.closure_mono (by rintro _ ⟨j,rfl⟩; exact ⟨v j,rfl⟩)
  let L := Subfield.closure (Set.range (fun j => r (v j)))
  have h : Algebra.adjoin ℚ (Set.range v) ≤ L.subtype.toRatAlgHom.range.comap r := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨r (v i),Subfield.subset_closure (Set.mem_range_self i)⟩,rfl⟩
  rw [gen] at h
  apply Subfield.closure_le.mpr
  rintro _ ⟨y,rfl⟩
  obtain ⟨z,hz⟩ := h (show y ∈ (⊤ : Subalgebra ℚ R) from trivial)
  change z.val = r y at hz
  rw [← hz]
  exact z.property

end PointField

namespace AffineModel
variable {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter I} {X : Scheme.{0}} {y : X}

/-- The value field of the affine generators is intrinsic. -/
theorem field_eq (M : AffineModel u F y) :
    Subfield.closure (Set.range (fun j => M.r (M.a j))) =
      (⟨spMap M.r.toRingHom ≫ M.j⟩ : X.pt (Ultrafield u F)).evalField := by
  rw [PointField.closure_generators M.a M.gen]
  let b := Sp.pt M.r.toRingHom
  change _ = (M.j.pt b).evalField
  apply SetLike.coe_injective
  rw [Scheme.pt.coe_evalField, Scheme.pt.range_eval_pt, ← Scheme.pt.coe_evalField,
    Scheme.pt.evalField_eq_sp, Sp.toRingHom_pt]
  rfl

set_option maxHeartbeats 480000 in
/-- A finite-type structure morphism supplies the affine data at
every ultrafield-valued point, with the given support. -/
theorem exists_of_point (π : X ⟶ sp ℚ) [LocallyOfFiniteType π]
    (p : X.pt (Ultrafield u F)) (hy : p.support = y) :
    ∃ M : AffineModel u F y, spMap M.r.toRingHom ≫ M.j = p.hom := by
  obtain ⟨U,hU,hp,_⟩ := exists_isAffineOpen_mem_and_subset
    (show p.support ∈ (⊤ : X.Opens) from trivial)
  let b := (π.pt hU.genericPt).toRingHom
  have hmap : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom b)) := by
    rw [show Spec.map (CommRingCat.ofHom b) = hU.fromSpec ≫ π from
      congrArg Scheme.pt.hom (Sp.pt_toRingHom (π.pt hU.genericPt))]
    infer_instance
  have hf : RingHom.FiniteType b := HasRingHomProperty.Spec_iff.mp hmap
  let := b.toAlgebra
  obtain ⟨m,φ,hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (show Algebra.FiniteType ℚ Γ(X,U) from hf)
  have gen : Algebra.adjoin ℚ (Set.range (φ ∘ MvPolynomial.X)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, ← MvPolynomial.aeval_unique φ]
    exact (AlgHom.range_eq_top φ).mpr hφ
  obtain ⟨r,hr⟩ := hU.exists_map_generic p
    (fun t => (p.specializes_support t).mem_open U.isOpen hp)
  have he : spMap r ≫ hU.fromSpec = p.hom := congrArg Scheme.pt.hom hr
  let e := (Fintype.equivFin ↥m).symm
  refine ⟨⟨Γ(X,U),hU.fromSpec,r.toRatAlgHom,
    (congrArg supp he).trans hy,_,(φ ∘ MvPolynomial.X) ∘ e,?_⟩,he⟩
  rw [e.surjective.range_comp]
  exact gen

end AffineModel

namespace SectionHeight
open OAI.NumberTheory.Vojta.Comparison

variable {K : Type} [Field K] {X : Scheme.{0}} {α : Type}
    {n b q Q j : ℕ} {Y : TotalSpace}

/-- Section ratios lie in the residue field even when the input
representative is scaled by an arbitrary element of a larger field. -/
theorem System.ratio_mem (S : System X α) {p : X.pt K} {v : α → K}
    (h : S.Realizes p.hom v) (i j : α) : v i / v j ∈ p.evalField := by
  obtain ⟨c,hc,he⟩ := h
  have mem (k : α) : c * v k ∈ p.evalField := by
    obtain ⟨L,e,hb⟩ := present_coords S.line S.b
    change (c • v) k ∈ (p.evalField : Set K)
    rw [← he,← hb,Scheme.pt.coe_evalField]
    exact ⟨raw e (S.s k),(value_eq e (S.s k) p trivial).symm⟩
  rw [← mul_div_mul_left _ _ hc]
  exact p.evalField.div_mem (mem i) (mem j)

theorem Decomposition.tuple_le (S : Decomposition Y n b q Q j α) {p : Y.X.pt K}
    {z : MSPN.Pt K b} {x g : Fin n → MSPN.Pt K q} {w : α → K}
    (h : S.Realizes p.hom z x g w) :
    Subfield.closure (PointField.ratios (joined z x) : Set K) ≤ p.evalField := by
  apply Subfield.closure_le.mpr
  intro v hv
  obtain ⟨i,r,t,_,rfl⟩ := PointField.mem_ratios.mp hv
  cases i with
  | none => exact S.base.ratio_mem h.base r t
  | some i => exact (S.P i).ratio_mem (h.original i) r t

end SectionHeight

namespace Incidence
variable {N d D k n m b Q j : ℕ} {s : ∀ i, Large N d D i}
    {C : Core s} {c : Fin k → LimitField s} {L : Normalized C c}
    {α : Type} {Y : TotalSpace} {e : Fin (b+1) ≃ Fin k} {hc : c ∘ e ≠ 0}
    {B : SectionHeight.Decomposition Y n b L.q Q j α}
    {w : α → LimitField s} {y : Y.X}

set_option maxHeartbeats 500000 in
/-- A point of the spread is enough. The inclusion in the opposite
direction, the finite-type chart and the rational formulas are automatic. -/
theorem of_point (z : Fin n → L.T) (p : Y.X.pt (LimitField s)) (hy : p.support = y)
    (hf : p.evalField ≤ Subfield.closure
      (PointField.ratios (joined (Projectivization.mk _ (c ∘ e) hc)
        (fun i => (z i).val)) : Set (LimitField s)))
    (hr : B.Realizes p.hom (Projectivization.mk _ _ hc)
      (fun i => (z i).val) (fun i => L.g^[m] (z i).val) w) :
    Incidence L m e hc B y w := by
  obtain ⟨M,hM⟩ := AffineModel.exists_of_point Y.π p hy
  refine ⟨z,M,PointField.birational_of_eq _ _ ?_,hM.symm ▸ hr⟩
  rw [M.field_eq,show (⟨spMap M.r.toRingHom ≫ M.j⟩ : Y.X.pt (LimitField s)) = p from
    Scheme.pt.ext hM]
  exact le_antisymm hf (B.tuple_le hr)

/-- Equivalent practical input when the point is constructed over
the field of the code and the marked points. -/
theorem of_descent (z : Fin n → L.T) (p : Y.X.pt (LimitField s)) (hy : p.support = y)
    (hd :
      let E := Subfield.closure (PointField.ratios (joined (Projectivization.mk _ (c ∘ e) hc)
        (fun i => (z i).val)) : Set (LimitField s))
      ∃ p₀ : Y.X.pt E, p₀.map E.subtype = p)
    (hr : B.Realizes p.hom (Projectivization.mk _ _ hc)
      (fun i => (z i).val) (fun i => L.g^[m] (z i).val) w) :
    Incidence L m e hc B y w := by
  refine of_point z p hy ?_ hr
  obtain ⟨p₀,hp⟩ := hd
  rw [← hp,Scheme.pt.evalField_map]
  rintro _ ⟨x,_,rfl⟩
  exact x.property

end Incidence

end
end MSPN

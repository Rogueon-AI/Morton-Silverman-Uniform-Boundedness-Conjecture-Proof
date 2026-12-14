import MSPN.ProjectiveRecovery
import MSPN.OpenProduct

/-!
# Spreading field recovery from one generic point

For a morphism out of an integral scheme locally of finite type over ℚ,
surjectivity of the residue map at the generic point spreads to a single
nonempty open of the source. The target need not itself be a ℚ-scheme.
-/
namespace MSPN
open Filter AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Classical Topology
noncomputable section

namespace PointField
variable {X Y : Scheme.{0}} {K : Type} [Field K]

/-- A finite chart detects the field of definition of a point. -/
theorem chart_field_le {π : X ⟶ Sp ℚ} (c : AChart π)
    (x : X.pt K) (hx : x.support ∈ c.U) (E : Subfield K)
    (h : ∀ i, c.ev x i ∈ E) : x.evalField ≤ E := by
  rw [Scheme.pt.evalField_eq_affine c.aff x hx]
  apply Subfield.closure_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨p,hp⟩ := c.exists_eval _ (X.regOn_rawOf c.U a)
  change x.eval (X.rawOf c.U a) ∈ E
  rw [← x.eval_congr (hp _ hx), c.eval_ev]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.eval₂_C]
    have e := map_ratCast (π.pt x).toRingHom r
    rw [Rat.cast_id] at e
    rw [e]
    exact SubfieldClass.ratCast_mem E r
  | add _ _ hi hj => rw [MvPolynomial.eval₂_add]; exact E.add_mem hi hj
  | mul_X _ i hi =>
    rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact E.mul_mem hi (h i)

variable [IsIntegral X]

/-- A generic residue lift of one germ gives lifts on a neighborhood. -/
theorem lift_germ (f : X ⟶ Y) (hs : Function.Surjective (f.mapRes (genericPoint X)))
    (a : X.Raw) (ha : X.RegAt (genericPoint X) a) :
    ∃ b : Y.Raw, ∀ᶠ x in 𝓝 (genericPoint X), a x = f.rawMap b x := by
  let η := genericPoint X
  obtain ⟨v,hv⟩ := hs (X.res η (a η))
  obtain ⟨u,rfl⟩ := Scheme.res_surjective (f η) v
  obtain ⟨b,hb,rfl⟩ := Y.exists_regAt u
  refine ⟨b, ha.eventuallyEq (hb.map f η) ?_⟩
  let : Field (X.Os (genericPoint X)) := inferInstanceAs (Field X.functionField)
  exact (X.res η).injective hv.symm

/-- A single residue-field computation suffices, independently of the
extension field in which marked points will later be taken. -/
theorem generic_residue_open (π : X ⟶ Sp ℚ) [LocallyOfFiniteType π]
    (f : X ⟶ Y) (hs : Function.Surjective (f.mapRes (genericPoint X))) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ ∀ x ∈ U, Function.Surjective (f.mapRes x) := by
  obtain ⟨U,hU,hη,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨c,rfl⟩ := AChart.exists_chart π hU
  choose b hb using fun i => lift_germ f hs _ (c.reg i _ hη)
  obtain ⟨W,hw,ho,hg⟩ := mem_nhds_iff.mp
    (inter_mem (c.U.isOpen.mem_nhds hη) (eventually_all.mpr hb))
  refine ⟨⟨W,ho⟩,hg,fun x hx => ?_⟩
  have hm : x ∈ c.U ∧ ∀ i, c.z i x = f.rawMap (b i) x := hw hx
  have hle : (X.ptRes x).evalField ≤ (f.pt (X.ptRes x)).evalField := by
    apply chart_field_le c _ (by simpa using hm.1)
    intro i
    change (X.ptRes x).eval (c.z i) ∈ ((f.pt (X.ptRes x)).evalField : Set _)
    rw [Scheme.pt.coe_evalField]
    refine ⟨b i,?_⟩
    rw [Scheme.pt.eval_pt]
    apply Scheme.pt.eval_congr
    rw [Scheme.pt.support_ptRes]
    exact (hm.2 i).symm
  rw [Scheme.pt.evalField_ptRes, Scheme.pt.evalField_pt_ptRes] at hle
  exact fun v => hle (show v ∈ (⊤ : Subfield _) from trivial)

end PointField

namespace OpenProduct
open SectionHeight
variable {Z B : Scheme.{0}} {n a q Q j : ℕ} {H A Δ : B.Line}
  (R : OpenProduct H A Δ n a q Q j)

/-- The graph code and original point projections, with no image coordinates. -/
def factors : ∀ i : Option (Fin n), System R.Y.X (Fin (tupleDim a q i + 1))
  | none => R.base
  | some i => R.P i

theorem factors_generated : ∀ i, (R.factors i).Generated
  | none => R.baseGen
  | some i => R.pGen i

def projection : R.Y.X ⟶ PSpace (∀ i : Option (Fin n), Fin (tupleDim a q i + 1)) :=
  segreProjection R.factors R.factors_generated

/-- At every point where the projection has the same residue field,
the code and original coordinates generate exactly the evaluation field. -/
theorem field_eq {K : Type} [Field K] (p : R.Y.X.pt K)
    (hs : Function.Surjective (R.projection.mapRes p.support))
    (base : MSPN.Pt K a) (v : Fin n → MSPN.Pt K q)
    (hb : R.base.Realizes p.hom base.rep)
    (hv : ∀ i, (R.P i).Realizes p.hom (v i).rep) :
    p.evalField = Subfield.closure (PointField.ratios (joined base v) : Set K) := by
  refine le_antisymm ?_ ?_
  · have he : (R.projection.pt p).evalField = p.evalField := by
      apply SetLike.coe_injective
      rw [Scheme.pt.coe_evalField,Scheme.pt.coe_evalField]
      exact (Scheme.pt.range_eval_pt_eq_iff R.projection p).mpr hs
    rw [← he]
    apply segre_field_le R.factors R.factors_generated
    rintro (_|i)
    · exact hb
    · exact hv i
  · apply Subfield.closure_le.mpr
    intro x hx
    obtain ⟨i,r,t,_,rfl⟩ := PointField.mem_ratios.mp hx
    cases i with
    | none => exact R.base.ratio_mem hb r t
    | some i => exact (R.P i).ratio_mem (hv i) r t

/-- For any dominant fiber, pull back a single open on which recovery
works for all markings over all extension fields at once. -/
theorem exists_marked_open (φ : Z ⟶ R.Y.X) [IsDominant φ]
    (hs : Function.Surjective (R.projection.mapRes (genericPoint R.Y.X))) :
    ∃ V : Z.Opens, (V : Set Z).Nonempty ∧
      ∀ {K : Type} [Field K] (p : R.Y.X.pt K) (y : Z), y ∈ V → p.support = φ y →
        ∀ (base : MSPN.Pt K a) (v : Fin n → MSPN.Pt K q),
        R.base.Realizes p.hom base.rep → (∀ i, (R.P i).Realizes p.hom (v i).rep) →
        p.evalField = Subfield.closure (PointField.ratios (joined base v) : Set K) := by
  obtain ⟨U,hU,h⟩ := PointField.generic_residue_open R.Y.π R.projection hs
  obtain ⟨z,hz⟩ := φ.denseRange.exists_mem_open U.isOpen ⟨_,hU⟩
  refine ⟨φ ⁻¹ᵁ U, ⟨z,hz⟩, ?_⟩
  intro K inst p y hy he
  exact R.field_eq p (h _ (he.symm ▸ (show φ y ∈ U from hy)))

end OpenProduct
end
end MSPN

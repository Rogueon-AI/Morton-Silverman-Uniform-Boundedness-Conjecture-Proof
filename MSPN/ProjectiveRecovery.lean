import MSPN.IncidenceChart
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
# Projective recovery of the incidence field

The base system and the systems of original projections produce a morphism
to projective space by the Segre construction. At every point where the
induced residue-field map is surjective, the tuple of projective coordinates
recovers the point field. This includes every point where the morphism is
locally an immersion.
-/
namespace MSPN
open Filter AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Comparison
open scoped Classical
noncomputable section

namespace PointField
variable {K : Type} [Field K] {β : Type}

/-- Homogeneous representatives may involve arbitrary scalars. -/
theorem projective_le {p : (PSpace β).pt K} {v : β → K}
    (h : PSpace.Rep p v) (E : Subfield K) (he : ∀ i j, v i / v j ∈ E) :
    p.evalField ≤ E := by
  obtain ⟨i,hi⟩ := PSpace.exists_inChart p
  have hn : v i ≠ 0 := (h.inChart_iff.mp hi).ne_zero
  have hm (j) : PSpace.normVec i p j ∈ E := by
    have eq : PSpace.normVec i p j = v j / v i :=
      (eq_div_iff hn).mpr ((mul_comm _ _).trans (h.mul_normVec hi j))
    rw [eq]
    exact he _ _
  let w : {j // j ≠ i} → E := fun j => ⟨_,hm j⟩
  have hd : (PSpace.ofChart i w).map E.subtype = p := by
    rw [PSpace.map_ofChart]
    exact hi.ofChart_normVec
  rw [← hd, Scheme.pt.evalField_map]
  rintro _ ⟨a,_,rfl⟩
  exact a.property

end PointField

namespace SectionHeight

variable {X : Scheme.{0}} {β : Type} {ι : Type} [Fintype ι] {n : ι → ℕ}
    {K : Type} [Field K]

def System.coords (S : System X β) (i : β) : X.Raw := rawCoord S.b (S.s i)

theorem System.coords_eval (S : System X β) (p : X.pt K) (i : β) :
    p.eval (S.coords i) = values S.b S.s p.hom i := by
  obtain ⟨L,e,hb⟩ := present_coords S.line S.b
  unfold coords
  rw [← hb]
  exact (value_eq e (S.s i) p trivial).symm

theorem System.coords_generated (S : System X β) (h : S.Generated) :
    ∃ L : X.Line, L.Generates S.coords := by
  obtain ⟨L,e,hb⟩ := present_coords S.line S.b
  refine ⟨L,?_,?_⟩
  · intro i
    unfold coords
    rw [← hb]
    exact raw_reg e (S.s i)
  · intro x
    obtain ⟨i,hi⟩ := h x
    refine ⟨i,?_⟩
    unfold coords
    rw [← hb]
    exact (raw_generates e (S.s i) x trivial).mp hi

variable (S : ∀ i, System X (Fin (n i + 1))) (h : ∀ i, (S i).Generated)

/-- Products of the regular sections in the chosen stalk frames. -/
def segreCoords (a : ∀ i, Fin (n i + 1)) : X.Raw := ∏ i, (S i).coords (a i)

include h in
theorem segre_generated : ∃ L : X.Line, L.Generates (segreCoords S) := by
  choose L hL using fun i => (S i).coords_generated (h i)
  refine ⟨∏ i, L i,?_,?_⟩
  · intro a
    exact LineBundle.reg_prod (fun i _ => (hL i).reg (a i))
  · intro x
    choose a ha using fun i => (hL i).exists_isUnit x
    refine ⟨a,?_⟩
    rw [segreCoords,Finset.prod_apply]
    exact IsUnit.prod_univ_iff.mpr ha

/-- The canonical morphism obtained by taking all products, over ℤ. -/
def segreProjection : X ⟶ PSpace (∀ i, Fin (n i + 1)) :=
  (segre_generated S h).choose_spec.hom

theorem segre_hasCoords : PSpace.HasCoords (segreProjection S h) (segreCoords S) :=
  (segre_generated S h).choose_spec.hasCoords

theorem segre_field_le (p : X.pt K) (z : ∀ i, MSPN.Pt K (n i))
    (hz : ∀ i, (S i).Realizes p.hom (z i).rep) :
    ((segreProjection S h).pt p).evalField ≤
      Subfield.closure (PointField.ratios z : Set K) := by
  apply PointField.projective_le ((segre_hasCoords S h).rep p)
  intro a b
  simp only [segreCoords, map_prod, ← Finset.prod_div_distrib]
  apply prod_mem
  intro i _
  obtain ⟨c,hc,he⟩ := hz i
  rw [System.coords_eval,System.coords_eval,he,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hc]
  by_cases hb : (z i).rep (b i) = 0
  · rw [hb,div_zero]
    exact zero_mem _
  exact Subfield.subset_closure (PointField.mem_ratios.mpr ⟨i,a i,b i,hb,rfl⟩)

namespace Decomposition
variable {Y : TotalSpace} {r b q Q j : ℕ} {α : Type} (B : Decomposition Y r b q Q j α)

def factors : ∀ i : Option (Fin r), System Y.X (Fin (tupleDim b q i + 1))
  | none => B.base
  | some i => B.P i

theorem factors_generated : ∀ i, (B.factors i).Generated
  | none => B.baseGen
  | some i => B.pGen i

/-- Projection onto the original tuple, followed by the Segre embedding. -/
def projection : Y.X ⟶ PSpace (∀ i : Option (Fin r), Fin (tupleDim b q i + 1)) :=
  segreProjection B.factors B.factors_generated

theorem field_eq_tuple {p : Y.X.pt K} {z : MSPN.Pt K b} {x g : Fin r → MSPN.Pt K q}
    {w : α → K} (h : B.Realizes p.hom z x g w)
    (hs : Function.Surjective (B.projection.mapRes p.support)) :
    p.evalField = Subfield.closure (PointField.ratios (joined z x) : Set K) := by
  have he : (B.projection.pt p).evalField = p.evalField := by
    apply SetLike.coe_injective
    rw [Scheme.pt.coe_evalField,Scheme.pt.coe_evalField]
    exact (Scheme.pt.range_eval_pt_eq_iff B.projection p).mpr hs
  refine le_antisymm ?_ (B.tuple_le h)
  rw [← he]
  refine segre_field_le B.factors B.factors_generated p _ ?_
  rintro (_|i)
  · exact h.base
  · exact h.original i

end Decomposition
end SectionHeight

namespace Incidence
variable {N d D k n m b Q j : ℕ} {s : ∀ i, Large N d D i}
    {C : Core s} {c : Fin k → LimitField s} {L : Normalized C c}
    {α : Type} {Y : TotalSpace} {e : Fin (b+1) ≃ Fin k} {hc : c ∘ e ≠ 0}
    {B : SectionHeight.Decomposition Y n b L.q Q j α}
    {w : α → LimitField s} {y : Y.X}

theorem of_projection (z : Fin n → L.T) (p : Y.X.pt (LimitField s)) (hy : p.support = y)
    (hs : Function.Surjective (B.projection.mapRes y))
    (hr : B.Realizes p.hom (Projectivization.mk _ _ hc)
      (fun i => (z i).val) (fun i => L.g^[m] (z i).val) w) :
    Incidence L m e hc B y w := by
  refine of_point z p hy ?_ hr
  exact (B.field_eq_tuple hr (hy.symm ▸ hs)).le

/-- It suffices that the projection onto the original tuple becomes
an immersion after restricting to a neighborhood of this point. -/
theorem of_local_projection (z : Fin n → L.T) (p : Y.X.pt (LimitField s))
    (hy : p.support = y) (U : Y.X.Opens) (hu : y ∈ U)
    [SurjectiveOnStalks (U.ι ≫ B.projection)]
    (hr : B.Realizes p.hom (Projectivization.mk _ _ hc)
      (fun i => (z i).val) (fun i => L.g^[m] (z i).val) w) :
    Incidence L m e hc B y w := by
  refine of_projection z p hy ?_ hr
  let a : U := ⟨y,hu⟩
  have h := ((U.ι ≫ B.projection).bijective_mapRes a).surjective
  intro x
  obtain ⟨r,hr⟩ := h (U.ι.mapRes a x)
  exact ⟨r,(U.ι.bijective_mapRes a).injective ((RingHom.congr_fun
    (Scheme.Hom.comp_mapRes U.ι B.projection a) r).symm.trans hr)⟩

end Incidence

end
end MSPN

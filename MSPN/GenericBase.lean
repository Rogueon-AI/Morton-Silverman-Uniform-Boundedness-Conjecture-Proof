import MSPN.GenericFlat
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# The fixed geometric point of a parameter scheme

Extend scalars to K and take the graph of the given K-point of B.
The ordinary fiber over this graph has the same Cartesian description
as the K-valued fiber over B. All comparison maps are actual scheme maps.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

structure GenericBase (B : Scheme.{0}) [IsIntegral B] (K : Type) [Field K] [CharZero K] where
  b : B ⟶ Sp ℚ
  [finite : LocallyOfFiniteType b]
  [qc : QuasiCompact b]
  f : Sp K ⟶ Sp ℚ
  w : B.pt K
  hw : w.support = genericPoint B
  comm : w.hom ≫ b = f

attribute [instance] GenericBase.finite GenericBase.qc

namespace GenericBase
variable {B : Scheme.{0}} [IsIntegral B] {K : Type} [Field K] [CharZero K]
  (G : GenericBase B K)

def T : Scheme.{0} := pullback G.b G.f
def π : G.T ⟶ B := pullback.fst G.b G.f
def p : G.T ⟶ Sp K := pullback.snd G.b G.f

theorem sq : IsPullback G.π G.p G.b G.f := IsPullback.of_hasPullback _ _

instance noeth : AlgebraicGeometry.IsNoetherian G.T := noetherian_of_pullback G.sq

instance affine : IsAffineHom G.π := affine_of_scalar_extension G.sq

def x : G.T.pt K :=
  ⟨G.sq.lift G.w.hom (𝟙 _) (by rw [G.comm, Category.id_comp])⟩

theorem xhom_proj : G.x.hom ≫ G.π = G.w.hom := G.sq.lift_fst _ _ _

theorem lift : G.π.pt G.x = G.w := Scheme.pt.ext G.xhom_proj

theorem xhom_section : G.x.hom ≫ G.p = 𝟙 _ := G.sq.lift_snd _ _ _

theorem rational : (G.p.pt G.x).toRingHom = RingHom.id K := by
  change Sp.pre (G.x.hom ≫ G.p) = _
  rw [G.xhom_section, ← Sp.map_id, Sp.pre_map]

theorem generic : G.π G.x.support = genericPoint B := by
  rw [← Scheme.pt.support_pt, G.lift, G.hw]

theorem closed : IsClosed ({G.x.support} : Set G.T) :=
  closed_of_section G.p G.x G.xhom_section

instance regular : IsRegularLocalRing (G.T.Os G.x.support) :=
  regular_of_generic G.b G.p G.sq G.generic

/-- Rationality identifies the residue field of the graph point with K. -/
theorem residue_iso : IsIso (Sp.map G.x.evalRes) := by
  have e : G.x.evalRes.comp (G.p.pt (G.T.ptRes G.x.support)).toRingHom = RingHom.id K := by
    rw [← Sp.toRingHom_map, ← Scheme.pt.pt_map, Scheme.pt.ptRes_map_evalRes, G.rational]
  have h : Function.Bijective G.x.evalRes :=
    ⟨G.x.evalRes.injective, fun a => ⟨_,DFunLike.congr_fun e a⟩⟩
  have : IsIso (CommRingCat.ofHom G.x.evalRes) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  unfold Sp.map
  infer_instance

/-- Transfer a given K-valued product fiber over the original base to
the residue-field square required by the cutting construction. -/
theorem exists_fiber {X Y Z : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ Sp K}
    {g : Y ⟶ X} {u : Y ⟶ G.T} {i : Z ⟶ X} {r : Z ⟶ Sp K}
    (s : IsPullback g u p G.π) (hq : u ≫ G.p = q) (fiber : IsPullback i r p G.w.hom) :
    ∃ (l : Z ⟶ Y) (h : Z ⟶ Spec (G.T.residueField G.x.support)),
      IsPullback l h u (G.T.fromSpecResidueField G.x.support) ∧ l ≫ g = i ∧ l ≫ q = r := by
  obtain ⟨l,hl,hu⟩ := s.exists_lift i (r ≫ G.x.hom)
    (by rw [Category.assoc,G.xhom_proj,fiber.w])
  have H : IsPullback l r u G.x.hom := by
    refine IsPullback.of_right ?_ hu s
    rw [hl,G.xhom_proj]
    exact fiber
  let e := @asIso _ _ _ _ (Sp.map G.x.evalRes) G.residue_iso
  refine ⟨l,r ≫ Sp.map G.x.evalRes,?_,hl,?_⟩
  · refine H.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl) (by simp) ?_
    rw [Iso.refl_hom,Category.comp_id]
    exact (congrArg Scheme.pt.hom (Scheme.pt.ptRes_map_evalRes G.x)).symm
  · rw [← hq,← Category.assoc,hu,Category.assoc,G.xhom_section,Category.comp_id]

end GenericBase
end
end MSPN

import MSPN.GenericBase
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials

/-!
# Canonical bundles on the geometric generic fiber

Use the open smooth loci on the base and total space, so the base need
not be nonsingular everywhere. The field of the geometric point can
be an arbitrary extension of the function field.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {B X Z : Scheme.{0}} {K : Type} [Field K]

private theorem spec_trivial (L : (Sp K).Line) : L.Isomorphic 1 := by
  let x : Sp K := Classical.ofNonempty
  obtain ⟨u,hu⟩ := L.exists_frame' x
  have reg : L.Reg (u : (Sp K).Raw) := fun y => (Subsingleton.elim x y) ▸ hu
  exact LineBundle.Isomorphic.symm ⟨u,(mul_one _).trans reg.eq_principal.symm⟩

/-- Restrict the absolute canonical bundle from a smooth total space
to the K-valued fiber over a point with generic support. -/
theorem canonical_of_generic [IsIntegral B] [IsIntegral X]
    (b : B ⟶ Sp ℚ) [LocallyOfFiniteType b] (p : X ⟶ B) [Smooth (p ≫ b)]
    {φ : Sp K ⟶ B} (hφ : ∀ t, φ t = genericPoint B)
    {i : Z ⟶ X} {r : Z ⟶ Sp K} (sq : IsPullback i r p φ) :
    (canonical r).Isomorphic (i.lineMap (canonical (p ≫ b))) := by
  have hm : IsMax (genericPoint B) := fun {z} _ => genericPoint_specializes z
  obtain ⟨V,hη,hV⟩ := (b.smoothAt_of_isMax hm).nhds
  have : Nonempty V := ⟨⟨_,hη⟩⟩
  obtain ⟨a,ha⟩ : ∃ a, a ≫ V.ι = φ :=
    ⟨_,IsOpenImmersion.lift_fac V.ι φ (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t,rfl⟩
      rw [hφ]
      exact hη)⟩
  let U : X.Opens := ⟨{x | p.SmoothAt x ∧ p x ∈ V},isOpen_iff_mem_nhds.mpr fun x hx =>
    Filter.inter_mem hx.1.eventually ((V.isOpen.preimage p.continuous).mem_nhds hx.2)⟩
  obtain ⟨q,hq⟩ : ∃ q : U.toScheme ⟶ V.toScheme, q ≫ V.ι = U.ι ≫ p :=
    ⟨_,IsOpenImmersion.lift_fac V.ι (U.ι ≫ p) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      exact x.property.2)⟩
  obtain ⟨j,hj⟩ : ∃ j : Z ⟶ U.toScheme, j ≫ U.ι = i :=
    ⟨_,IsOpenImmersion.lift_fac U.ι i (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z,rfl⟩
      have hz : p (i z) = genericPoint B := by
        rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,hφ]
      exact ⟨smoothAt_over_generic b hz,hz.symm ▸ hη⟩)⟩
  have hp : Smooth q := by
    have h : Smooth (q ≫ V.ι) := by
      rw [hq]
      exact Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x =>
        (U.ι.smoothAt x).comp x.property.1
    exact Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x =>
      ((q ≫ V.ι).smoothAt x).of_comp (V.ι.etaleAt _)
  have H : IsPullback j r q a := by
    have upper : IsPullback j (𝟙 Z) U.ι i := .of_vert_isIso_mono ⟨by simp [hj]⟩
    have lower : IsPullback a (𝟙 (Sp K)) V.ι φ := .of_vert_isIso_mono ⟨by simp [ha]⟩
    refine IsPullback.of_bot ?_ ?_ lower
    · rw [Category.comp_id,hq]
      simpa using upper.paste_vert sq
    · rw [← cancel_mono V.ι,Category.assoc,hq,← Category.assoc,hj,Category.assoc,ha,sq.w]
  have hd : ConstRdim q := by
    cases isEmpty_or_nonempty U with
    | inl h => exact ⟨0,fun x => (h.false x).elim⟩
    | inr h => exact constRdim _
  apply LineBundle.Isomorphic.symm
  rw [← hj,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
  apply ((canonical_precomp U.ι (constRdim (p ≫ b))).symm.pull j).trans
  rw [← Category.assoc,← hq,Category.assoc]
  apply ((canonical_comp hd (constRdim (V.ι ≫ b))).pull j).trans
  rw [map_mul,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,H.w,
    Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
  simpa using (canonical_baseChange H hd).symm.mul
    ((spec_trivial (a.lineMap (canonical (V.ι ≫ b)))).pull r)

theorem GenericBase.canonical_fiber [CharZero K] [IsIntegral B] [IsIntegral X]
    (G : GenericBase B K) {p : X ⟶ B} {f : X ⟶ Sp ℚ} [Smooth f]
    (e : p ≫ G.b = f) {i : Z ⟶ X} {r : Z ⟶ Sp K}
    (sq : IsPullback i r p G.w.hom) :
    (canonical r).Isomorphic (i.lineMap (canonical f)) := by
  subst f
  refine canonical_of_generic G.b p ?_ sq
  intro t
  exact (congrArg G.w.hom (Subsingleton.elim t _)).trans G.hw

end
end MSPN

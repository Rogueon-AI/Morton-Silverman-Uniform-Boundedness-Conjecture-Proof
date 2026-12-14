import MSPN.ClosedFactor
import MSPN.PointImage
import MSPN.GeometricEquations
import MSPN.RawForms

/-! # Finite equations for a closed embedding over every coefficient field

We choose finitely many homogeneous equations of the embedding itself.
Vanishing on these generators lifts a vector, as a projective point, through
the closed immersion. In particular this works over the algebraic closure.
-/
namespace MSPN.PointClosure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Projectivization
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski

variable {K L : Type} [Field K] [Field L] {q d : ℕ} {Y : Scheme.{0}}
  (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace (Fin (q+1)))
  {a : Fin (q+1) → Y.Raw} (ha : PSpace.HasCoords φ a)

private theorem polyRaw_map_raw (f : K →+* L) (x : Fin (q+1) → L)
    (p : MvPolynomial (Fin (q+1)) K) :
    (Sp.map f).polyRaw (fun i => Sp.raw (x i)) p = Sp.raw (eval₂Hom f x p) := by
  induction p using MvPolynomial.induction_on with
  | C k =>
    have e := Scheme.Hom.spCoord_comp_map (𝟙 (Sp L)) f k
    rw [Category.id_comp] at e
    simpa [Scheme.Hom.spCoord_def] using e
  | add => simp [*]
  | mul_X => simp [*]

include ha in
private theorem vanishes {n : ℕ} {p : MvPolynomial (Fin (q+1)) K}
    (hp : p.IsHomogeneous n) (h : π.polyRaw a p = 0)
    (f : K →+* L) (x : Fin (q+1) → L) (y : Y.pt L)
    (hy : (π.pt y).toRingHom = f) (hr : PSpace.Rep (φ.pt y) x) :
    eval₂Hom f x p = 0 := by
  obtain ⟨u,hu⟩ := hr.exists_unit_smul (ha.rep y)
  have he := congrArg y.eval h
  rw [map_zero,Scheme.pt.eval_polyRaw,hy,← hu] at he
  change eval₂ f (u.val • x) p = 0 at he
  rw [eval₂_homogeneous_smul hp] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ u.ne_zero)

include ha in
theorem finite_embedding_equations [IsClosedImmersion (prod.lift π φ)] :
    ∃ (t : ℕ) (b : Fin t → ℕ) (J : Fin t → MvPolynomial (Fin (q+1)) K),
      (∀ j, (J j).IsHomogeneous (b j)) ∧
      ∀ (L : Type) [Field L] (f : K →+* L) (x : Fin (q+1) → L), x ≠ 0 →
        ((∀ j, eval₂Hom f x (J j) = 0) ↔
          ∃ y : Y.pt L, (π.pt y).toRingHom = f ∧ PSpace.Rep (φ.pt y) x) := by
  let S := {p : MvPolynomial (Fin (q+1)) K | (∃ n, p.IsHomogeneous n) ∧ π.polyRaw a p = 0}
  obtain ⟨A,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial (Fin (q+1)) K) S).mp (IsNoetherian.noetherian (Ideal.span S))
  let e := (Fintype.equivFin A).symm
  let J := fun i => (e i).val
  have hj (i) : J i ∈ S := hs (e i).property
  choose b hb using fun i => (hj i).1
  refine ⟨_,b,J,hb,?_⟩
  intro L _ f x hx
  constructor
  · intro h
    have hi : Ideal.span (A : Set _) ≤ RingHom.ker (eval₂Hom f x) := by
      apply Ideal.span_le.mpr
      intro p hp
      obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
      have h0 := h i
      rw [show J i = p from congrArg Subtype.val hi] at h0
      exact h0
    have hs' : Ideal.span S ≤ RingHom.ker (eval₂Hom f x) := le_trans he.le hi
    obtain ⟨m,hπ,hφ⟩ := closed_factor_coords π φ (Sp.map f) (proj (mk L x hx)).hom
      ha (rep_mk hx).hasCoords (by
        intro n p hp hz
        have h0 : eval₂Hom f x p = 0 :=
          hs' (Ideal.subset_span (show p ∈ S from ⟨⟨n,hp⟩,hz⟩))
        rw [polyRaw_map_raw,h0,map_zero])
    refine ⟨⟨m⟩,?_,?_⟩
    · change Sp.pre (m ≫ π) = _
      rw [hπ,Sp.pre_map]
    · rw [show φ.pt (⟨m⟩ : Y.pt L) = proj (mk L x hx) from Scheme.pt.ext hφ]
      exact rep_mk hx
  · rintro ⟨y,hy,hr⟩ j
    exact vanishes π φ ha (hb j) (hj j).2 f x y hy hr

include ha in
theorem polynomial_action (g : Y ⟶ Y) (P : Fin (q+1) → MvPolynomial (Fin (q+1)) K)
    (hP : ∀ i, (P i).IsHomogeneous d)
    (hg : PSpace.HasCoords (g ≫ φ) (fun i => π.polyRaw a (P i)))
    (f : K →+* L) (x : Fin (q+1) → L) (y : Y.pt L)
    (hy : (π.pt y).toRingHom = f) (hr : PSpace.Rep (φ.pt y) x) :
    PSpace.Rep (φ.pt (g.pt y)) (fun i => eval₂Hom f x (P i)) := by
  obtain ⟨u,hu⟩ := hr.exists_unit_smul (ha.rep y)
  have he : (fun i => y.eval (π.polyRaw a (P i))) =
      (u^d : Lˣ) • (fun i => eval₂Hom f x (P i)) := by
    funext i
    rw [Scheme.pt.eval_polyRaw,hy,← hu]
    exact eval₂_homogeneous_smul (hP i) f x u.val
  have h := hg.rep y
  rw [Scheme.pt.pt_comp,he] at h
  simpa only [inv_smul_smul] using h.unit_smul (u^d)⁻¹

private theorem nonzero_rep {y : (PSpace (Fin (q+1))).pt L} {x : Fin (q+1) → L}
    (h : PSpace.Rep y x) : x ≠ 0 := by
  obtain ⟨i,hi⟩ := h.unimod.exists_isUnit
  exact Function.ne_iff.mpr ⟨i,hi.ne_zero⟩

theorem rawForms [IsClosedImmersion (prod.lift π φ)] (g : Y ⟶ Y) (base : g ≫ π = π)
    {a : Fin (q+1) → Y.Raw} (ha : PSpace.HasCoords φ a)
    (P : Fin (q+1) → MvPolynomial (Fin (q+1)) K) (hP : ∀ i, (P i).IsHomogeneous d)
    (hg : PSpace.HasCoords (g ≫ φ) (fun i => π.polyRaw a (P i)))
    {G : Pt K q → Pt K q}
    (hG : ∀ y, rational π y → G (point (φ.pt y)) = point (φ.pt (g.pt y))) :
    ∃ R ≥ d, Nonempty (RawForms (imagePoints π φ) G d R) := by
  obtain ⟨t,b,J,hJ,he⟩ := finite_embedding_equations π φ ha
  refine ⟨max d (Finset.univ.sup b),le_max_left _ _,⟨⟨t,b,P,J,hP,hJ,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i
    exact le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
  · intro x hx hj
    let f := algebraMap K (AlgebraicClosure K)
    obtain ⟨y,hy,hr⟩ := (he _ f x hx).mp hj
    exact nonzero_rep (polynomial_action π φ ha g P hP hg f x y hy hr)
  · intro x hx
    constructor
    · intro h
      obtain ⟨y,hy,hr⟩ := lift_exists π φ h
      exact (he K (RingHom.id K) x hx).mpr ⟨y,hy,by rw [hr]; exact rep_mk hx⟩
    · intro h
      obtain ⟨y,hy,hr⟩ := (he K (RingHom.id K) x hx).mp h
      rw [← point_eq_mk hx hr]
      exact mem_imagePoints π φ y hy
  · intro x hx h
    obtain ⟨y,hy,hr⟩ := lift_exists π φ h
    have hrep : PSpace.Rep (φ.pt y) x := by rw [hr]; exact rep_mk hx
    have act := polynomial_action π φ ha g P hP hg (RingHom.id K) x y hy hrep
    refine ⟨nonzero_rep act,?_⟩
    rw [← point_eq_mk hx hrep,hG y hy]
    exact point_eq_mk _ act
  · intro x hx
    obtain ⟨y,hy,hr⟩ := lift_exists π φ hx
    have ey : point (φ.pt y) = x := by rw [hr,point_proj]
    rw [← ey,hG y hy]
    apply mem_imagePoints π φ
    unfold rational
    rw [← Scheme.pt.pt_comp,base]
    exact hy

/-- The polarized endomorphism is presented by homogeneous forms as soon as
every degree-`d` section is polynomial in the embedding coordinates. -/
theorem rawForms_of_polar [IsClosedImmersion (prod.lift π φ)] (g : Y ⟶ Y) (base : g ≫ π = π)
    {a : Fin (q+1) → Y.Raw} (ha : PSpace.HasCoords φ a) {H : Y.Line} (gen : H.Generates a)
    (polar : (g.lineMap H).Isomorphic (H^d))
    (poly : ∀ z, (H^d).Reg z → ∃ P : MvPolynomial (Fin (q+1)) K,
      P.IsHomogeneous d ∧ π.polyRaw a P = z)
    {G : Pt K q → Pt K q}
    (hG : ∀ y, rational π y → G (point (φ.pt y)) = point (φ.pt (g.pt y))) :
    ∃ R ≥ d, Nonempty (RawForms (imagePoints π φ) G d R) := by
  obtain ⟨u,hu⟩ := LineBundle.isomorphic_iff.mp polar
  have h := (gen.pull g).scale u
  rw [hu] at h
  choose P hp he using fun i => poly _ (h.reg i)
  exact rawForms π φ g base ha P hp ((ha.comp g).scale_of u fun i => (he i).symm) hG

end
end MSPN.PointClosure

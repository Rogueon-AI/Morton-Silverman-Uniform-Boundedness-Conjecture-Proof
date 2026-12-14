import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Vojta.Noetherian

/-!
# Factoring through a projective scheme by homogeneous equations

Homogenize a basic open on an affine chart and multiply by its distinguished
coordinate. This separates any excluded point. A power takes care of possible
nilpotents on the closed subscheme.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence MvPolynomial Filter
open scoped Classical Topology
noncomputable section

variable {X Y : Scheme.{0}} {K ι : Type} [Field K]

theorem nilpotent_of_no_unit [AlgebraicGeometry.IsNoetherian X]
    {L : X.Line} {s : X.Raw} (hs : L.Reg s) (h : ∀ x, ¬ IsUnit (s x)) :
    IsNilpotent s := by
  suffices H : ∀ᶠ n : ℕ in atTop, ∀ x : X, s x ^ n = 0 by
    obtain ⟨n,hn⟩ := H.exists
    exact ⟨n,funext fun x => by simpa only [Pi.pow_apply,Pi.zero_apply] using hn x⟩
  apply LineBundle.compact_eventually
  intro x
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨U,hx,hU⟩ := (hu.frame_iff'.mp (hs x)).exists_regOn
  have hn : X.basicOpen hU.sectionOf = ⊥ := by
    apply bot_unique
    intro y hy
    have hy' := X.basicOpen_le hU.sectionOf hy
    have hh : IsUnit (X.germOs U y hy' hU.sectionOf) :=
      (X.mem_basicOpen hU.sectionOf y hy').mp hy
    rw [hU.germOs_sectionOf y hy',Pi.mul_apply] at hh
    exact (h y (isUnit_of_mul_isUnit_right hh)).elim
  obtain ⟨m,hm⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact
    (TopologicalSpace.NoetherianSpace.isCompact (U : Set X)) _).mpr hn
  refine ⟨U,U.isOpen.mem_nhds hx,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hmn
  intro y hy
  have he := congrArg (X.germOs U y hy) (pow_eq_zero_of_le hmn hm)
  rw [map_pow,map_zero,hU.germOs_sectionOf y hy,Pi.mul_apply,mul_pow] at he
  exact ((Pi.isUnit_iff.mp (u⁻¹).isUnit y).pow n).mul_right_eq_zero.mp he

local notation "P" => Sp K ⨯ PSpace ι

theorem exists_poly_open (U : (P).Opens) {x : ↥(P)} (hx : x ∈ U) :
    ∃ (d : ℕ) (p : MvPolynomial ι K), p.IsHomogeneous d ∧
      IsUnit (PSpace.poly p x) ∧ ∀ y, IsUnit (PSpace.poly p y) → y ∈ U := by
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp K) x
  obtain ⟨s,hs,ho⟩ := (PSpace.isAffineOpen_relChart (Sp K) i).exists_basicOpen_le
    (⟨x,hx⟩ : U) hi
  obtain ⟨d,p,hp,he⟩ := PSpace.exists_chartPoly i s
  refine ⟨1+d,MvPolynomial.X i * p,(isHomogeneous_X K i).mul hp,?_,?_⟩
  · rw [map_mul,Pi.mul_apply,PSpace.poly_X,PSpace.poly_eq i hp x hi,he]
    have h := (PSpace.isUnit_relX (Sp K) i x).mpr hi
    exact h.mul ((h.pow _).mul (((P).mem_basicOpen s x hi).mp ho))
  · intro y hy
    rw [map_mul,Pi.mul_apply,PSpace.poly_X,IsUnit.mul_iff] at hy
    have h := (PSpace.isUnit_relX (Sp K) i y).mp hy.1
    apply hs
    apply ((P).mem_basicOpen s y h).mpr
    have ht := hy.2
    rw [PSpace.poly_eq i hp y h,he] at ht
    exact isUnit_of_mul_isUnit_right ht

theorem closed_factor [Finite ι] [AlgebraicGeometry.IsReduced Y]
    (π : X ⟶ Sp K) (φ : X ⟶ PSpace ι) [IsClosedImmersion (prod.lift π φ)]
    (q : Y ⟶ Sp K) (ψ : Y ⟶ PSpace ι)
    (h : ∀ d (p : MvPolynomial ι K), p.IsHomogeneous d →
      (prod.lift π φ).rawMap (PSpace.poly p) = 0 →
      (prod.lift q ψ).rawMap (PSpace.poly p) = 0) :
    ∃ a : Y ⟶ X, a ≫ π = q ∧ a ≫ φ = ψ := by
  have : IsProjective π := ⟨ι,inferInstance,φ,inferInstance⟩
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  let f := prod.lift π φ
  let g := prod.lift q ψ
  have hr : Set.range g ⊆ Set.range f := by
    rintro _ ⟨y,rfl⟩
    by_contra hb
    let U : (P).Opens := ⟨(Set.range f)ᶜ,f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨d,p,hp,hu,hsub⟩ := exists_poly_open U (x := g y) hb
    have hn (x : X) : ¬ IsUnit (f.rawMap (PSpace.poly p) x) := by
      rw [f.isUnit_rawMap]
      exact fun u => hsub (f x) u (Set.mem_range_self x)
    obtain ⟨n,he⟩ := nilpotent_of_no_unit ((PSpace.reg_poly hp).pull f) hn
    have h0 := h _ _ (hp.pow n) (by rw [map_pow,map_pow]; exact he)
    change g.rawMap (PSpace.poly (p^n)) = 0 at h0
    rw [map_pow,map_pow] at h0
    have hx := ((g.isUnit_rawMap _ y).mpr hu).pow n
    exact hx.ne_zero (by simpa only [Pi.pow_apply,Pi.zero_apply] using congrFun h0 y)
  obtain ⟨a,ha⟩ := IsClosedImmersion.exists_lift_of_reduced g f hr
  exact ⟨a,by simpa [f,g] using congrArg (fun u => u ≫ prod.fst) ha,
    by simpa [f,g] using congrArg (fun u => u ≫ prod.snd) ha⟩

theorem closed_factor_coords [Finite ι] [AlgebraicGeometry.IsReduced Y]
    (π : X ⟶ Sp K) (φ : X ⟶ PSpace ι) [IsClosedImmersion (prod.lift π φ)]
    (q : Y ⟶ Sp K) (ψ : Y ⟶ PSpace ι) {s : ι → X.Raw} {t : ι → Y.Raw}
    (hs : PSpace.HasCoords φ s) (ht : PSpace.HasCoords ψ t)
    (h : ∀ d (p : MvPolynomial ι K), p.IsHomogeneous d →
      π.polyRaw s p = 0 → q.polyRaw t p = 0) :
    ∃ a : Y ⟶ X, a ≫ π = q ∧ a ≫ φ = ψ := by
  apply closed_factor π φ q ψ
  intro d p hp he
  have H := h d p hp (by rw [hs.polyRaw_eq π hp,he,mul_zero])
  rw [ht.polyRaw_eq q hp] at H
  exact (ht.unit.isUnit.pow d).mul_right_eq_zero.mp H

end
end MSPN

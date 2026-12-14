import MSPN.ClosedFactor
import MSPN.FieldImage
import MSPN.IdealRecovery
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

/-! # The equations recovered over the graph field give a cartesian square -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry MvPolynomial
open scoped Classical
noncomputable section
variable {K F ι : Type} [Field K] [Field F] {E : Subfield K} {q R : ℕ}
  {X Y T : Scheme.{0}}

abbrev substCoords (π : X ⟶ Sp K) (φ : X ⟶ PSpace ι) :=
  π.polyRaw (fun i => φ.rawMap (PSpace.X i))

theorem subst_pull (π : X ⟶ Sp K) (φ : X ⟶ PSpace ι) (u : Y ⟶ X)
    (p : MvPolynomial ι K) :
    u.rawMap (substCoords π φ p) = substCoords (u ≫ π) (u ≫ φ) p := by
  simp only [substCoords,Scheme.Hom.rawMap_polyRaw,Scheme.Hom.comp_rawMap,RingHom.comp_apply]

theorem subst_vanish [IsIntegral X] [IsIntegral T] (u : X ⟶ T) [IsDominant u]
    (b : T ⟶ Sp F) (h : T ⟶ PSpace ι) {k : ℕ} {p : MvPolynomial ι F}
    (hp : p.IsHomogeneous k) (hz : substCoords (u ≫ b) (u ≫ h) p = 0) :
    substCoords b h p = 0 := by
  rw [← subst_pull] at hz
  have hr := b.reg_polyRaw hp (PSpace.generates_pull_X h).reg
  apply hr.eq_of_atGen_eq (LineBundle.reg_zero _)
  apply u.mapFn.injective
  rw [← u.atGen_rawMap]
  change X.atGen (u.rawMap (substCoords b h p)) = _
  rw [hz,map_zero,map_zero,map_zero]

theorem subst_along (π : X ⟶ Sp K) (φ : X ⟶ PSpace ι)
    (f : F →+* K) (r : E →+* F) (hr : f.comp r = E.subtype)
    (p : MvPolynomial ι E) :
    substCoords π φ (MvPolynomial.map E.subtype p) =
      substCoords (π ≫ Sp.map f) φ (MvPolynomial.map r p) := by
  rw [← hr,← MvPolynomial.map_map]
  exact π.polyRaw_map _ _ _

theorem recover_equations [IsIntegral X] [IsIntegral T] (u : X ⟶ T) [IsDominant u]
    (π : X ⟶ Sp K) (φ : X ⟶ PSpace (Fin (q+1))) (b : T ⟶ Sp F) (h : T ⟶ PSpace (Fin (q+1)))
    (f : F →+* K) (r : E →+* F) (hr : f.comp r = E.subtype)
    (hb : u ≫ b = π ≫ Sp.map f) (hh : u ≫ h = φ) {W : Set (Pt K q)}
    (hi : Ideal.map (MvPolynomial.map E.subtype)
        (Ideal.span ((MvPolynomial.map E.subtype) ⁻¹' equationsThrough W R)) =
          Ideal.span (supportEquations W))
    (he : ∀ p ∈ supportEquations W, substCoords π φ p = 0)
    (a : Y ⟶ T) (y : Y ⟶ Sp K) (hy : a ≫ b = y ≫ Sp.map f) :
    Ideal.span (supportEquations W) ≤ RingHom.ker (substCoords y (a ≫ h)) := by
  rw [← hi,Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  change MvPolynomial.map E.subtype p ∈ equationsThrough W R at hp
  obtain ⟨k,_,_,hk⟩ := hp.1
  have hom := IsHomogeneous.of_map E.subtype.injective hk
  have hz := he _ (equationsThrough_subset _ _ hp)
  rw [subst_along π φ f r hr,← hb,← hh] at hz
  have h0 := subst_vanish u b h (hom.map r) hz
  change substCoords y (a ≫ h) (MvPolynomial.map E.subtype p) = 0
  rw [subst_along y _ f r hr,← hy,← subst_pull,h0,map_zero]

theorem cartesian_of_equations [CharZero F] [IsIntegral X] [IsIntegral T] (u : X ⟶ T)
    [IsDominant u] (π : X ⟶ Sp K) (φ : X ⟶ PSpace (Fin (q+1)))
    [IsClosedImmersion (prod.lift π φ)] (b : T ⟶ Sp F) [IsProjective b]
    (h : T ⟶ PSpace (Fin (q+1))) [Mono (prod.lift b h)]
    (f : F →+* K) (r : E →+* F) (hr : f.comp r = E.subtype)
    (hb : u ≫ b = π ≫ Sp.map f) (hh : u ≫ h = φ) {W : Set (Pt K q)}
    (hi : Ideal.map (MvPolynomial.map E.subtype)
        (Ideal.span ((MvPolynomial.map E.subtype) ⁻¹' equationsThrough W R)) =
          Ideal.span (supportEquations W))
    (he : ∀ p ∈ supportEquations W, substCoords π φ p = 0)
    (hv : ∀ (d : ℕ) (p : MvPolynomial (Fin (q+1)) K), 0 < d → p.IsHomogeneous d →
      substCoords π φ p = 0 → p ∈ supportEquations W) :
    IsPullback u π b (Sp.map f) := by
  have := reduced_field_pullback b (Sp.map f)
  let a := pullback.fst b (Sp.map f)
  let y := pullback.snd b (Sp.map f)
  have H := recover_equations u π φ b h f r hr hb hh hi he a y pullback.condition
  apply pullback_of_opposite_factor u π b _ φ h hb hh
  apply closed_factor_coords π φ y (a ≫ h) (PSpace.hasCoords_pull_X _) (PSpace.hasCoords_pull_X _)
  intro d p hp hz
  funext x
  obtain ⟨i,hu⟩ := (PSpace.generates_pull_X (a ≫ h)).exists_isUnit x
  have e := hv (d+1) (p * MvPolynomial.X i) (by omega)
    (hp.mul (isHomogeneous_X K i)) (by rw [map_mul]; exact mul_eq_zero_of_left hz _)
  have heq := RingHom.mem_ker.mp (H (Ideal.subset_span e))
  rw [map_mul] at heq
  exact hu.isRegular.right (by simpa only [zero_mul,Pi.mul_apply,Pi.zero_apply,
    substCoords,Scheme.Hom.polyRaw_X] using congrFun heq x)

end
end MSPN

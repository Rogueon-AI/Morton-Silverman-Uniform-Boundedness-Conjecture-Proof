import MSPN.RelPower
import MSPN.GeoPowerScheme
import MSPN.GenericBase
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus

/-! # Integrality of the open product from its single geometric generic fiber -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {X B Y Z : Scheme.{0}} {n : ℕ} {π : X ⟶ B} {p : Y ⟶ B}

theorem RelPower.smooth [Smooth π] (P : RelPower π p n) : Smooth p := by
  have h (n : ℕ) : ∃ (W : Scheme.{0}) (q : W ⟶ B), Nonempty (RelPower π q n) ∧ Smooth q := by
    induction n with
    | zero => exact ⟨_,_,⟨.zero π⟩,inferInstance⟩
    | succ n ih =>
      obtain ⟨W,q,⟨R⟩,hs⟩ := ih
      exact ⟨_,_,⟨R.succ⟩,inferInstance⟩
  obtain ⟨W,q,⟨R⟩,hs⟩ := h n
  have e : (P.iso R).hom ≫ q = p := P.compare_base R
  rw [← e]
  infer_instance

variable {K : Type} [Field K] {b : X ⟶ Sp K} {r : Z ⟶ Sp K}

theorem GeoPower.integral [Smooth b] [GeometricallyIntegral b] (P : GeoPower b r n) :
    IsIntegral Z := by
  have h (n : ℕ) : ∃ (W : Scheme.{0}) (q : W ⟶ Sp K), Nonempty (GeoPower b q n) ∧
      Smooth q ∧ IsIntegral W := by
    induction n with
    | zero => exact ⟨_,_,⟨.zero b⟩,inferInstance,inferInstance⟩
    | succ n ih =>
      obtain ⟨W,q,⟨R⟩,hs,hi⟩ := ih
      have := LocallyOfFiniteType.isLocallyNoetherian q
      exact ⟨_,_,⟨R.succ⟩,inferInstance,inferInstance⟩
  obtain ⟨W,q,⟨R⟩,hs,hi⟩ := h n
  have : Nonempty Z := ⟨(P.iso R).inv (Classical.arbitrary W)⟩
  exact isIntegral_of_isOpenImmersion (P.iso R).hom

theorem geom_of_marks [CharZero K] [IsIntegral X] {I : Type} (x : I → X.pt K)
    (rat : ∀ i, (x i).hom ≫ b = 𝟙 _) (dense : DenseRange fun i => (x i).support) :
    GeometricallyIntegral b := by
  apply geom_integral_of_dense
  apply dense.mono
  rintro _ ⟨i,rfl⟩
  exact ⟨_,rat i,_,rfl⟩

theorem integral_above_open [IsIntegral B] [IsIntegral Z]
    (U : B.Opens) [Smooth (p ∣_ U)] (hu : genericPoint B ∈ U)
    {w : Sp K ⟶ B} (hw : ∀ z, w z = genericPoint B)
    {i : Z ⟶ Y} (sq : IsPullback i r p w) :
    IsIntegral (p ⁻¹ᵁ U).toScheme := by
  let V := p ⁻¹ᵁ U
  obtain ⟨j,he⟩ : ∃ j : Z ⟶ V.toScheme, j ≫ V.ι = i :=
    ⟨_,IsOpenImmersion.lift_fac V.ι i (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z,rfl⟩
      change p (i z) ∈ U
      rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,hw]
      exact hu)⟩
  have hd : IsDominant j := by
    have flat : Flat (V.ι ≫ p) := by rw [← morphismRestrict_ι]; infer_instance
    have h : genericPoint B ∈ Set.range w := ⟨_,hw (Classical.arbitrary _)⟩
    constructor
    apply (dense_preimage_flat (V.ι ≫ p) h).mono
    intro y hy
    have hm : V.ι y ∈ Set.range i := by rw [range_fst_of_isPullback sq]; exact hy
    obtain ⟨z,hz⟩ := hm
    exact ⟨z,V.ι.injective ((congrArg (fun a : Z ⟶ Y => a z) he).trans hz)⟩
  have := irreducibleSpace_of_isDominant j
  have := Smooth.isReduced (p ∣_ U)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end
end MSPN

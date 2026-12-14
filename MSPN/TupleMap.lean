import MSPN.PointBoundModel
import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image

/-!
# Segre tuples over ℚ

The coefficient point and the original coordinates give the projection
independently of presentations of the section systems. Its hyperplane
line is big whenever the projection is birational onto its image.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {X Y : Scheme.{0}} {a n q : ℕ} (π : X ⟶ Sp ℚ)
  (b : X ⟶ PSpace (Fin (a+1))) (p : Fin n → (X ⟶ PSpace (Fin (q+1))))

def tupleEntry : ∀ t : Option (Fin n), X ⟶ PSpace (Fin (tupleDim a q t + 1))
  | none => b
  | some i => p i

def tupleCoords (s : ∀ t : Option (Fin n), Fin (tupleDim a q t + 1)) : X.Raw :=
  ∏ t, (tupleEntry b p t).rawMap (PSpace.X (s t))

theorem tuple_generates :
    (b.lineMap (PSpace.O1 _) * ∏ i, (p i).lineMap (PSpace.O1 _)).Generates (tupleCoords b p) := by
  suffices h : (∏ t, (tupleEntry b p t).lineMap (PSpace.O1 _)).Generates
      (tupleCoords b p) by
    rw [Fintype.prod_option] at h
    exact h
  constructor
  · intro s
    exact LineBundle.reg_prod (fun t _ => (PSpace.generates_pull_X (tupleEntry b p t)).reg (s t))
  · intro x
    choose s hs using fun t => (PSpace.generates_pull_X (tupleEntry b p t)).exists_isUnit x
    refine ⟨s,?_⟩
    rw [tupleCoords, Finset.prod_apply]
    exact IsUnit.prod_univ_iff.mpr hs

def tupleMap : X ⟶ Sp ℚ ⨯ PSpace (∀ t : Option (Fin n), Fin (tupleDim a q t + 1)) :=
  prod.lift π (tuple_generates b p).hom

theorem tupleMap_comp (f : Y ⟶ X) (π : X ⟶ Sp ℚ)
    (b : X ⟶ PSpace (Fin (a+1))) (p : Fin n → (X ⟶ PSpace (Fin (q+1)))) :
    tupleMap (f ≫ π) (f ≫ b) (fun i => f ≫ p i) = f ≫ tupleMap π b p := by
  unfold tupleMap
  apply prod.hom_ext
  · simp only [prod.lift_fst,Category.assoc]
  rw [prod.lift_snd,Category.assoc,prod.lift_snd]
  apply (tuple_generates _ _).hasCoords.unique
  have h := (tuple_generates b p).hasCoords.comp f
  convert h using 1
  funext s
  rw [tupleCoords, tupleCoords, map_prod]
  apply Finset.prod_congr rfl
  intro t _
  cases t with
  | none => exact RingHom.congr_fun (Scheme.Hom.comp_rawMap f b) (PSpace.X (s none))
  | some i => exact RingHom.congr_fun (Scheme.Hom.comp_rawMap f (p i)) (PSpace.X (s (some i)))

theorem OpenProduct.tupleMap_eq {B : Scheme.{0}} {H A Δ : B.Line} {Q j : ℕ}
    (R : OpenProduct H A Δ n a q Q j)
    (b : R.Y.X ⟶ PSpace (Fin (a+1)))
    (p : Fin n → (R.Y.X ⟶ PSpace (Fin (q+1))))
    (hb : PSpace.HasCoords b R.base.coords)
    (hp : ∀ i, PSpace.HasCoords (p i) (R.P i).coords) :
    R.relativeProjection = tupleMap R.Y.π b p := by
  have h : ∀ t, PSpace.HasCoords (tupleEntry b p t) (R.factors t).coords := by
    rintro (_|i)
    · exact hb
    · exact hp i
  unfold relativeProjection tupleMap
  congr 1
  apply ((SectionHeight.segre_hasCoords R.factors R.factors_generated).eq_iff_cross
    (tuple_generates b p).hasCoords).mpr
  intro s t
  simp only [SectionHeight.segreCoords,tupleCoords,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (h i).cross (PSpace.hasCoords_pull_X _) (s i) (t i)

theorem big_tupleMap [IsIntegral X] [IsProper π]
    (h : Birat (tupleMap π b p).toImage) :
    Big (b.lineMap (PSpace.O1 _) * ∏ i, (p i).lineMap (PSpace.O1 _)) := by
  let T := (∀ t : Option (Fin n), Fin (tupleDim a q t + 1))
  let f : X ⟶ Sp ℚ ⨯ PSpace T := tupleMap π b p
  have he : f ≫ prod.fst = π := prod.lift_fst ..
  have : IsProper (f ≫ prod.fst) := by rw [he]; infer_instance
  have := IsProper.of_comp f prod.fst
  have := isIntegral_image f
  have := QuasiCompact.compactSpace_of_compactSpace (f.imageι ≫ prod.fst)
  have := quasiSeparatedSpace_of_quasiSeparated (f.imageι ≫ prod.fst)
  have : IsProper (f.toImage ≫ f.imageι ≫ prod.fst) := by
    rw [Scheme.Hom.toImage_imageι_assoc]
    infer_instance
  have := IsProper.of_comp f.toImage (f.imageι ≫ prod.fst)
  have : IsAffineHom (prod.snd : Sp ℚ ⨯ PSpace T ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  have hb := ((PSpace.isAmple_O1 T).pull_affine (f.imageι ≫ prod.snd)).big.pull_birat
    (show Birat f.toImage from h)
  rw [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,Scheme.Hom.toImage_imageι_assoc,
    show f ≫ prod.snd = (tuple_generates b p).hom from prod.lift_snd ..] at hb
  exact hb.of_isomorphic (tuple_generates b p).hom_lineMap

end
end MSPN

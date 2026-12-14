import MSPN.RelPower
import MSPN.GeoPower

/-!
# Relative powers commute with base change

Both the arbitrary restriction square and the chosen geometric fiber
are handled by their universal properties. No reducedness hypothesis is
required on the fiber.
-/
namespace MSPN.RelPower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section

variable {X Z B A Y S : Scheme.{0}} {n : ℕ}
  {π : X ⟶ B} {q : Z ⟶ B} (R : RelPower π q n)
  {i : A ⟶ X} {j : Y ⟶ Z} {w : S ⟶ B} {r : A ⟶ S} {z : Y ⟶ S}

/-- Base change of a relative power on two specified pullbacks. -/
def baseChange (sx : IsPullback i r π w) (sz : IsPullback j z q w) :
    RelPower r z n where
  p k := sx.lift (j ≫ R.p k) z (by rw [Category.assoc,R.over,sz.w])
  over k := sx.lift_snd ..
  lift b a ha := sz.lift
    (R.lift (b ≫ w) (fun k => a k ≫ i)
      (fun k => by rw [Category.assoc,sx.w,← Category.assoc,ha])) b
    (R.lift_base ..)
  lift_base _ _ _ := sz.lift_snd ..
  lift_p b a ha k := by
    apply sx.hom_ext
    · rw [Category.assoc,sx.lift_fst,← Category.assoc,sz.lift_fst,R.lift_p]
    · rw [Category.assoc,sx.lift_snd,sz.lift_snd,ha]
  ext f g e h := by
    refine sz.hom_ext (R.ext _ _ ?_ ?_) e
    · rw [Category.assoc,Category.assoc,sz.w,← Category.assoc,e,Category.assoc]
    · intro k
      have he := congrArg (fun a => a ≫ i) (h k)
      rw [Category.assoc f,Category.assoc g,sx.lift_fst] at he
      rw [Category.assoc,Category.assoc]
      exact he

theorem baseChange_p (sx : IsPullback i r π w) (sz : IsPullback j z q w) (k : Fin n) :
    (R.baseChange sx sz).p k ≫ i = j ≫ R.p k :=
  sx.lift_fst ..

include R in
theorem restrict (U : B.Opens) : Nonempty (RelPower (π ∣_ U) (q ∣_ U) n) :=
  ⟨R.baseChange (isPullback_morphismRestrict π U).flip
    (isPullback_morphismRestrict q U).flip⟩

include R in
/-- Conversely, a chosen model of the power after base change is the
pullback of the original power, compatibly with each projection. -/
theorem pullback_power (sx : IsPullback i r π w) (P : RelPower r z n) :
    ∃ l : Y ⟶ Z, IsPullback l z q w ∧ ∀ k, l ≫ R.p k = P.p k ≫ i := by
  let l := R.lift (z ≫ w) (fun k => P.p k ≫ i)
    (fun k => by rw [Category.assoc,sx.w,← Category.assoc,P.over])
  have e (k) : l ≫ R.p k = P.p k ≫ i := R.lift_p ..
  refine ⟨l,IsPullback.mk' (R.lift_base ..) ?_ ?_,e⟩
  · intro W a b h h'
    apply P.ext a b h'
    intro k
    apply sx.hom_ext
    · rw [Category.assoc,Category.assoc,← e,← Category.assoc,h,Category.assoc]
    · rw [Category.assoc,Category.assoc,P.over,h']
  · intro W a b h
    let d (k : Fin n) := sx.lift (a ≫ R.p k) b
      (by rw [Category.assoc,R.over,h])
    have hd (k) : d k ≫ r = b := sx.lift_snd ..
    refine ⟨P.lift b d hd,?_,P.lift_base ..⟩
    apply R.ext
    · rw [Category.assoc,show l ≫ q = z ≫ w from R.lift_base ..,← Category.assoc,
        P.lift_base,h]
    · intro k
      rw [Category.assoc,e,← Category.assoc,P.lift_p]
      exact sx.lift_fst ..

include R in
theorem fiber {K : Type} [Field K] {w : Sp K ⟶ B} {r : A ⟶ Sp K} {z : Y ⟶ Sp K}
    (sq : IsPullback i r π w) (P : GeoPower r z n) :
    ∃ l : Y ⟶ Z, IsPullback l z q w ∧ ∀ k, l ≫ R.p k = P.p k ≫ i :=
  R.pullback_power sq ⟨P.p,P.over,P.lift,P.lift_base,P.lift_p,P.ext⟩

end
end MSPN.RelPower

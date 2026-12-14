import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! # Relative powers over an arbitrary scheme -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section

variable {X Z W B : Scheme.{0}} {n : ℕ}

/-- The universal property of the n-th fiber power over B. -/
structure RelPower (π : X ⟶ B) (q : Z ⟶ B) (n : ℕ) where
  p : Fin n → (Z ⟶ X)
  over : ∀ i, p i ≫ π = q
  lift : ∀ {W : Scheme.{0}} (r : W ⟶ B) (a : Fin n → (W ⟶ X)),
    (∀ i, a i ≫ π = r) → (W ⟶ Z)
  lift_base : ∀ {W : Scheme.{0}} (r : W ⟶ B) (a : Fin n → (W ⟶ X)) h,
    lift r a h ≫ q = r
  lift_p : ∀ {W : Scheme.{0}} (r : W ⟶ B) (a : Fin n → (W ⟶ X)) h i,
    lift r a h ≫ p i = a i
  ext : ∀ {W : Scheme.{0}} (f g : W ⟶ Z),
    f ≫ q = g ≫ q → (∀ i, f ≫ p i = g ≫ p i) → f = g

namespace RelPower
variable {π : X ⟶ B} {q : Z ⟶ B} {r : W ⟶ B}

/-- B, with its identity map, is the empty power. -/
def zero (π : X ⟶ B) : RelPower π (𝟙 B) 0 where
  p := Fin.elim0
  over i := i.elim0
  lift b _ _ := b
  lift_base _ _ _ := Category.comp_id _
  lift_p _ _ _ i := i.elim0
  ext f g e _ := (Category.comp_id f).symm.trans (e.trans (Category.comp_id g))

/-- Adjoin one factor by a fiber product over the base. -/
def succ (P : RelPower π q n) : RelPower π (pullback.snd π q ≫ q) (n+1) where
  p i := Fin.cases (pullback.fst π q) (fun j => pullback.snd π q ≫ P.p j) i
  over i := by
    cases i using Fin.cases with
    | zero => exact pullback.condition
    | succ i =>
      change (pullback.snd π q ≫ P.p i) ≫ π = _
      rw [Category.assoc,P.over]
  lift b a h := pullback.lift (a 0)
    (P.lift b (fun i => a i.succ) (fun i => h i.succ))
    ((h 0).trans (P.lift_base ..).symm)
  lift_base b a h := by rw [pullback.lift_snd_assoc,P.lift_base]
  lift_p b a h i := by
    cases i using Fin.cases with
    | zero => exact pullback.lift_fst ..
    | succ i =>
      simp only [Fin.cases_succ,pullback.lift_snd_assoc,P.lift_p]
  ext f g e h := by
    apply pullback.hom_ext
    · exact h 0
    · apply P.ext
      · rw [Category.assoc,Category.assoc]
        exact e
      · intro i
        rw [Category.assoc,Category.assoc]
        exact h i.succ

theorem exists_power (π : X ⟶ B) [IsProjective π] (n : ℕ) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ B), Nonempty (RelPower π q n) ∧ IsProjective q := by
  induction n with
  | zero => exact ⟨_,_,⟨zero π⟩,inferInstance⟩
  | succ n ih =>
    obtain ⟨Z,q,⟨P⟩,h⟩ := ih
    exact ⟨_,_,⟨P.succ⟩,inferInstance⟩

def compare (P : RelPower π q n) (R : RelPower π r n) : Z ⟶ W :=
  R.lift q P.p P.over

theorem compare_base (P : RelPower π q n) (R : RelPower π r n) :
    P.compare R ≫ r = q :=
  R.lift_base ..

theorem compare_p (P : RelPower π q n) (R : RelPower π r n) (i : Fin n) :
    P.compare R ≫ R.p i = P.p i :=
  R.lift_p ..

theorem compare_inv (P : RelPower π q n) (R : RelPower π r n) :
    P.compare R ≫ R.compare P = 𝟙 Z := by
  apply P.ext
  · rw [Category.assoc,compare_base,compare_base,Category.id_comp]
  · intro i
    rw [Category.assoc,compare_p,compare_p,Category.id_comp]

def iso (P : RelPower π q n) (R : RelPower π r n) : Z ≅ W where
  hom := P.compare R
  inv := R.compare P
  hom_inv_id := P.compare_inv R
  inv_hom_id := R.compare_inv P

end RelPower
end
end MSPN

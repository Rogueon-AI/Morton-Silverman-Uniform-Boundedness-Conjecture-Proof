import MSPN.GeoPower
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! # Existence and reducedness of finite powers over a field -/

namespace MSPN.GeoPower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section

variable {X Z W : Scheme.{0}} {K : Type} [Field K] {n : ℕ}
  {π : X ⟶ Sp K} {q : Z ⟶ Sp K} {r : W ⟶ Sp K}

/-- Spec K, with its identity map, is the empty power. -/
def zero (π : X ⟶ Sp K) : GeoPower π (𝟙 (Sp K)) 0 where
  p := Fin.elim0
  over i := i.elim0
  lift b _ _ := b
  lift_base _ _ _ := Category.comp_id _
  lift_p _ _ _ i := i.elim0
  ext f g e _ := (Category.comp_id f).symm.trans (e.trans (Category.comp_id g))

/-- Adjoin one factor by a fiber product over the field. -/
def succ (P : GeoPower π q n) : GeoPower π (pullback.snd π q ≫ q) (n+1) where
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

theorem exists_power (π : X ⟶ Sp K) (n : ℕ) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ Sp K), Nonempty (GeoPower π q n) := by
  induction n with
  | zero => exact ⟨_,_,⟨zero π⟩⟩
  | succ n ih =>
    obtain ⟨Z,q,⟨P⟩⟩ := ih
    exact ⟨_,_,⟨P.succ⟩⟩

def compare (P : GeoPower π q n) (R : GeoPower π r n) : Z ⟶ W :=
  R.lift q P.p P.over

theorem compare_base (P : GeoPower π q n) (R : GeoPower π r n) :
    P.compare R ≫ r = q :=
  R.lift_base ..

theorem compare_p (P : GeoPower π q n) (R : GeoPower π r n) (i : Fin n) :
    P.compare R ≫ R.p i = P.p i :=
  R.lift_p ..

theorem compare_inv (P : GeoPower π q n) (R : GeoPower π r n) :
    P.compare R ≫ R.compare P = 𝟙 Z := by
  apply P.ext
  · rw [Category.assoc,compare_base,compare_base,Category.id_comp]
  · intro i
    rw [Category.assoc,compare_p,compare_p,Category.id_comp]

def iso (P : GeoPower π q n) (R : GeoPower π r n) : Z ≅ W where
  hom := P.compare R
  inv := R.compare P
  hom_inv_id := P.compare_inv R
  inv_hom_id := R.compare_inv P

theorem exists_reduced (π : X ⟶ Sp K) [GeometricallyReduced π] [LocallyOfFiniteType π]
    (n : ℕ) : ∃ (Z : Scheme.{0}) (q : Z ⟶ Sp K),
    Nonempty (GeoPower π q n) ∧ LocallyOfFiniteType q ∧ IsReduced Z := by
  induction n with
  | zero => exact ⟨_,_,⟨zero π⟩,inferInstance,inferInstance⟩
  | succ n ih =>
    obtain ⟨Z,q,⟨P⟩,hf,hr⟩ := ih
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
    exact ⟨_,_,⟨P.succ⟩,inferInstance,inferInstance⟩

theorem reduced [GeometricallyReduced π] [LocallyOfFiniteType π] (P : GeoPower π q n) :
    IsReduced Z := by
  obtain ⟨W,r,⟨R⟩,_,hr⟩ := exists_reduced π n
  exact isReduced_of_isOpenImmersion (P.iso R).hom

end
end MSPN.GeoPower

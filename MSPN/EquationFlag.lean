import MSPN.FlagQuotient

/-!
# A flag of twisted sheaves cut out by equations on the ambient scheme

Each equation is a map of consecutive twists. We choose its local
coefficients in compatible frames. Regularity is needed only modulo
the equations chosen earlier. It is vacuous wherever their ideal is
already the unit ideal.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta LocalQuotient
open scoped Classical
noncomputable section

variable {X : Scheme.{0}} {b : ℕ}

def cutIdeal (a : ℕ → ∀ x : X, O x) : ℕ → ∀ x : X, Ideal (O x)
  | 0 => fun _ => ⊥
  | k+1 => enlarge (cutIdeal a k) (a k)

structure Equations (X : Scheme.{0}) where
  L : ℕ → X.Modules
  u : ∀ t, StalkCoordinates (L t)
  a : ℕ → ∀ x : X, O x
  mul : ∀ _k t : ℕ, L (t+1) ⟶ L t
  coeff : ∀ k t (x : X), u t x (stalkArrow (mul k t) x ((u (t+1) x).symm 1)) = a k x

namespace Equations
variable (T : Equations X)

def Regular (b : ℕ) := ∀ k < b, ∀ x : X, RegularMod (cutIdeal T.a k x) (T.a k x)

theorem mul_apply (k t : ℕ) (x : X) (s : stalk (T.L (t+1)) x) :
    T.u t x (stalkArrow (T.mul k t) x s) = T.u (t+1) x s * T.a k x := by
  have he : T.u (t+1) x s • (T.u (t+1) x).symm 1 = s := by
    apply (T.u (t+1) x).injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  calc
    _ = T.u t x (stalkArrow (T.mul k t) x
        (T.u (t+1) x s • (T.u (t+1) x).symm 1)) := by rw [he]
    _ = _ := by rw [stalkArrow_smul,map_smul,T.coeff,smul_eq_mul]

abbrev Stage (k : ℕ) := ∀ t, LocalQuotient (T.u t) (cutIdeal T.a k)

def stage : ∀ k, T.Stage k
  | 0 => fun t => start (T.u t)
  | k+1 => fun t => (step (stage k (t+1)) (stage k t) (T.mul k t)
      (T.a k) (T.mul_apply k t)).choose

theorem next_spec (k t : ℕ) :
    ∃ r : (T.stage k t).obj ⟶ (T.stage (k+1) t).obj,
      (T.stage k t).π ≫ r = (T.stage (k+1) t).π ∧
      ((∀ x, RegularMod (cutIdeal T.a k x) (T.a k x)) → Row (T.stage k (t+1)).obj r) :=
  (step (T.stage k (t+1)) (T.stage k t) (T.mul k t) (T.a k) (T.mul_apply k t)).choose_spec

def flag (h : T.Regular b) : Flag X b where
  F k t := (T.stage k t).obj
  res k t := (T.next_spec k t).choose
  row k t ht := (T.next_spec k t).choose_spec.2 (h k (by omega))

theorem restriction_eq (h : T.Regular b) (k : ℕ) :
    (T.flag h).restriction k = (T.stage k 0).π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Flag.restriction,ih]
    exact (T.next_spec k 0).choose_spec.1

/-- Equality of arrows, so the original section values are retained. -/
theorem last (h : T.Regular b) (A : LocalQuotient (T.u 0) (cutIdeal T.a b)) :
    ∃ e : (T.flag h).F b 0 ≅ A.obj, (T.flag h).restriction b ≫ e.hom = A.π := by
  rw [T.restriction_eq]
  exact (T.stage b 0).identify A

theorem surjective (h : T.Regular b)
    (hv : ∀ j : ℕ, 0 < j → j ≤ b → Subsingleton (H (T.L j) j))
    (A : LocalQuotient (T.u 0) (cutIdeal T.a b)) :
    Function.Surjective (A.π.app ⊤) := by
  obtain ⟨e,he⟩ := T.last h A
  have hg : Function.Surjective (((T.flag h).restriction b ≫ e.hom).app ⊤) := by
    rw [Scheme.Modules.Hom.comp_app]
    intro t
    obtain ⟨s,hs⟩ := (T.flag h).surjective hv le_rfl (e.inv.app ⊤ t)
    refine ⟨s,?_⟩
    rw [ConcreteCategory.comp_apply,hs,← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,
      e.inv_hom_id,Scheme.Modules.Hom.id_app,ConcreteCategory.id_apply]
  exact (congrArg (fun f : T.L 0 ⟶ A.obj => Function.Surjective (f.app ⊤)) he).mp hg

end Equations
end
end MSPN.SheafCuts

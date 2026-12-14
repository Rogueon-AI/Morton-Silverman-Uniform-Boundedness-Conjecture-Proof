import MSPN.LineFlag
import MSPN.ClosedLine
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-! # Scheme-theoretic intersection of a list of sections -/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf trivialization eval)
open scoped Classical RingSh.Realization
noncomputable section

open Scheme.IdealSheafData

variable {X B : Scheme.{0}} {A : B.Line} {s : ℕ → B.Raw}

/-- Add the equation ideals. No reduction of the intersection is taken. -/
def intersection (hs : ∀ k, A.Reg (s k)) : ℕ → B.IdealSheafData
  | 0 => ⊥
  | k+1 => intersection hs k ⊔ (exists_ideal_line (hs k)).choose

theorem intersection_stalk (hs : ∀ k, A.Reg (s k)) (b : ℕ) (x : B) :
    idealAt (intersection hs b) x = cutIdeal (X := B) s b x := by
  induction b with
  | zero =>
    change (⊥ : B.IdealSheafData).stalk x = ⊥
    exact stalk_bot x
  | succ k ih =>
    change (intersection hs k ⊔ (exists_ideal_line (hs k)).choose).stalk x =
      cutIdeal (X := B) s k x ⊔ Ideal.span {s k x}
    rw [stalk_sup, (exists_ideal_line (hs k)).choose_spec]
    exact congrArg (fun J : Ideal (O x) => J ⊔ Ideal.span {s k x}) ih

theorem cutIdeal_pull (p : X ⟶ B) (b : ℕ) (x : X) :
    (cutIdeal (X := B) s b (p x)).map (p.stalkMap x).hom =
      cutIdeal (X := X) (fun k => p.rawMap (s k)) b x := by
  induction b with
  | zero => exact Ideal.map_bot
  | succ k ih =>
    change (cutIdeal (X := B) s k (p x) ⊔ Ideal.span {s k (p x)}).map (p.stalkMap x).hom =
      cutIdeal (X := X) (fun j => p.rawMap (s j)) k x ⊔ Ideal.span {p.rawMap (s k) x}
    rw [Ideal.map_sup,ih,Ideal.map_span]
    exact congrArg (fun S : Set (O x) =>
      cutIdeal (X := X) (fun j => p.rawMap (s j)) k x ⊔ Ideal.span S)
      (show (p.stalkMap x).hom '' ({s k (p x)} : Set (O (p x))) =
        {p.stalkMap x (s k (p x))} from Set.image_singleton)

theorem intersection_pull (p : X ⟶ B) (hs : ∀ k, A.Reg (s k)) (b : ℕ) :
    idealAt ((intersection hs b).comap p) =
      cutIdeal (X := X) (fun k => p.rawMap (s k)) b := by
  funext x
  calc
    _ = (idealAt (intersection hs b) (p x)).map (p.stalkMap x).hom :=
      stalk_comap _ _ _
    _ = _ := by rw [intersection_stalk,cutIdeal_pull]

/-- Compare the flag's composite to the canonical restriction, without
asking for an isomorphism of the final sheaf as an extra hypothesis. -/
theorem cut_last {A : X.Line} {s : ℕ → X.Raw} (F : X.Line) (b : ℕ)
    (hs : ∀ k, A.Reg (s k)) (hr : RegularCuts s b)
    (D : X.IdealSheafData) (hD : idealAt D = cutIdeal (X := X) s b) :
    let T := lineCuts F A b s hs
    let J := twistBy F A b 0
    ∃ e : (T.flag (b := b) hr).F b 0 ≅
        (Scheme.Modules.pushforward D.subschemeι).obj (sheaf (D.subschemeι.lineMap J)),
      (T.flag (b := b) hr).restriction b ≫ e.hom = closedMap D.subschemeι J := by
  intro T J
  let Q : LocalQuotient (T.u 0) (cutIdeal (X := X) s b) :=
    { closedQuotient J D with
      kill := by
        intro x t
        rw [← hD]
        exact (closedQuotient J D).kill x t }
  exact T.last hr Q

end
end MSPN.SheafCuts

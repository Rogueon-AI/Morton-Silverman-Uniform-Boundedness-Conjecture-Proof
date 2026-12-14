import MSPN.Line
import MSPN.GeometryReduction
import OAI.NumberTheory.Vojta.Main

/-! # Reduction to spread constructions in dimensions at least two -/
namespace MSPN

theorem uniform_zero (d D : ℕ) : Uniform 0 d D := by
  classical
  refine ⟨1, ?_⟩
  intro K _ _ _ f _
  apply MortOrbit.enumerate (MortOrbit.Preperiodic f)
  intro S _
  apply Finset.card_le_one.mpr
  intro P _ Q _
  induction P using Projectivization.ind with | h x hx =>
  induction Q using Projectivization.ind with | h y hy =>
  have h : y 0 ≠ 0 := by
    intro he
    apply hy
    funext i
    rw [show i = 0 by omega]
    exact he
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨x 0 / y 0, ?_⟩
  funext i
  rw [show i = 0 by omega]
  exact div_mul_cancel₀ _ h

theorem uniform_of_spread_construction (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (spread : 2 ≤ N → SpreadConstruction N d D) : Uniform N d D := by
  rcases N with _ | _ | n
  · exact uniform_zero d D
  · exact uniform_one d D hd hD
  · exact uniform_from_spreads hd hD OAI.NumberTheory.Vojta.truncated_height_inequality
      (spread (by omega))

end MSPN

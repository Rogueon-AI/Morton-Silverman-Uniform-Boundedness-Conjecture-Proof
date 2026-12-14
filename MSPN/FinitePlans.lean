import MSPN.AdjacentPlan

/-!
# Finitely many adjacent-system plans

The two column bijections bound all three variable sizes. All remaining
choices are functions and equivalences between finite index types.
-/
namespace MSPN
open scoped Classical
noncomputable section

namespace AdjacentPlan
variable {a b h R : ℕ}

theorem size_q (D : AdjacentPlan a b h R) : D.q + h = a*b := by
  simpa using (Fintype.card_congr D.col).symm

theorem size_st (D : AdjacentPlan a b h R) : D.s + D.t = (h*h)^R := by
  simpa using Fintype.card_congr D.word

private abbrev Code (a b h R : ℕ) :=
  Σ q : Fin (a*b+1), Σ s : Fin ((h*h)^R+1), Σ t : Fin ((h*h)^R+1),
    (Fin a × Fin b ≃ Fin q.val ⊕ Fin h) ×
    (Fin q.val → Fin a) × (Fin q.val → Fin a) × (Fin s.val → Bool → Fin a) ×
    (Fin s.val ⊕ Fin t.val ≃ (Fin R → Fin h × Fin h))

private def pack (D : AdjacentPlan a b h R) : Code a b h R :=
  ⟨⟨D.q,Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans D.size_q.le)⟩,
   ⟨D.s,Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans D.size_st.le)⟩,
   ⟨D.t,Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans D.size_st.le)⟩,
   D.col,D.first,D.second,D.test,D.word⟩

private def unpack : Code a b h R → AdjacentPlan a b h R
  | ⟨q,s,t,col,f,g,test,word⟩ => ⟨q.val,s.val,t.val,col,f,g,test,word⟩

end AdjacentPlan

open AdjacentPlan in
theorem finite_plans (a b h R : ℕ) : Finite (AdjacentPlan a b h R) := by
  have he : Function.LeftInverse unpack (pack (a := a) (b := b) (h := h) (R := R)) :=
    fun _ => rfl
  exact Finite.of_injective pack he.injective

end
end MSPN

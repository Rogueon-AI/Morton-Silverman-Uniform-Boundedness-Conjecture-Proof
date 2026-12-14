import MSPN.PairRecovery

/-!
# Minimizing before the adjacent systems are chosen

The row size and the ordering of the graph monomials range over a
finite type even if the dimensions of the two adjoints are unbounded.
-/
namespace MSPN
open Filter
open scoped Classical
noncomputable section

structure WordOrder (h R : ℕ) where
  s : ℕ
  t : ℕ
  word : Fin s ⊕ Fin t ≃ (Fin R → Fin h × Fin h)

namespace WordOrder
variable {h R : ℕ}

theorem size (D : WordOrder h R) : D.s + D.t = (h*h)^R := by
  simpa using Fintype.card_congr D.word

private abbrev Code (h R : ℕ) :=
  Σ s : Fin ((h*h)^R+1), Σ t : Fin ((h*h)^R+1),
    (Fin s.val ⊕ Fin t.val ≃ (Fin R → Fin h × Fin h))

private def pack (D : WordOrder h R) : Code h R :=
  ⟨⟨D.s,Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans D.size.le)⟩,
   ⟨D.t,Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans D.size.le)⟩,D.word⟩

private def unpack : Code h R → WordOrder h R
  | ⟨s,t,word⟩ => ⟨s.val,t.val,word⟩

instance : Finite (WordOrder h R) :=
  Finite.of_injective pack (show Function.LeftInverse unpack (pack (h := h) (R := R))
    from fun _ => rfl).injective

end WordOrder

/-- One order minimizes the cost on a set belonging to the ultrafilter.
The predicate can restrict the choice to the orders that occur. -/
theorem cheapest_exists {ι : Type} [Finite ι] {P : ι → Prop}
    (hne : ∃ i, P i) (cost : ∀ i, P i → ℕ → ℝ) :
    ∃ i, ∃ h : P i, ∀ j, ∀ hj : P j, ∀ᶠ t in limitFilter, cost i h t ≤ cost j hj t := by
  obtain ⟨i₀,hi₀⟩ := hne
  have : Nonempty (Subtype P) := ⟨⟨i₀,hi₀⟩⟩
  have h : ∀ᶠ t in limitFilter, ∃ i : Subtype P, ∀ j : Subtype P,
      cost i.val i.property t ≤ cost j.val j.property t :=
    Eventually.of_forall fun t => Finite.exists_min (fun i : Subtype P => cost i.val i.property t)
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨i.val,i.property,fun j hj => hi.mono fun _ ht => ht ⟨j,hj⟩⟩

end
end MSPN

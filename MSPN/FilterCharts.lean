import MSPN.Valuative
import MSPN.TensorEvaluation

/-! # Passing from generic ultrafilters to a single nonempty open -/
namespace MSPN.Valuative
open Filter Set
variable {X I : Type} [TopologicalSpace X] [IrreducibleSpace X]

def genericFilter (X : Type) [TopologicalSpace X] [IrreducibleSpace X] : Filter X where
  sets := {S | ∃ O, IsOpen O ∧ Set.Nonempty O ∧ O ⊆ S}
  univ_sets := ⟨univ,isOpen_univ,univ_nonempty,Subset.rfl⟩
  sets_of_superset := by
    rintro S T ⟨O,ho,hn,hs⟩ h
    exact ⟨O,ho,hn,hs.trans h⟩
  inter_sets := by
    rintro S T ⟨O,ho,hn,hs⟩ ⟨P,hp,hm,ht⟩
    exact ⟨O ∩ P,ho.inter hp,nonempty_preirreducible_inter ho hp hn hm,inter_subset_inter hs ht⟩

theorem generic_of_along (u : Ultrafilter I) (p : X → I → Prop)
    (h : ∀ l : Ultrafilter X, (∀ O : Set X, IsOpen O → O.Nonempty → O ∈ l) →
      ∀ᶠ (t : X × I) in along l u, p t.1 t.2) :
    Generically Set.univ (fun x => ∀ᶠ i in u, p x i) := by
  have hm : {x | ∀ᶠ i in u, p x i} ∈ genericFilter X := by
    apply mem_iff_ultrafilter.mpr
    intro l hl
    exact along_iff.mp (h l fun O ho hn => hl (show O ∈ genericFilter X from ⟨O,ho,hn,Subset.rfl⟩))
  obtain ⟨O,ho,hn,hp⟩ := hm
  exact ⟨O,ho,hn,fun _ _ hx => hp hx⟩

theorem generic_price (u : Ultrafilter I) (g : X → I → ℝ) (H : I → ℝ)
    (hH : Tendsto H u atTop) (C : ℝ)
    (h : ∀ l : Ultrafilter X, (∀ O : Set X, IsOpen O → O.Nonempty → O ∈ l) →
      ∃ E : ℝ, ∀ᶠ (t : X × I) in along l u, g t.1 t.2 ≤ C * H t.2 + E)
    (δ : ℝ) (hδ : 0 < δ) :
    Generically Set.univ (fun x => ∀ᶠ i in u, g x i ≤ (C+δ) * H i) := by
  apply generic_of_along u (fun x i => g x i ≤ (C+δ) * H i)
  intro l hl
  obtain ⟨E,he⟩ := h l hl
  apply along_iff.mpr
  filter_upwards [along_iff.mp he] with x hx
  filter_upwards [hx,hH.eventually (eventually_ge_atTop (E / δ))] with i hi hb
  rw [add_mul]
  exact le_trans hi (add_le_add_right ((div_le_iff₀' hδ).mp hb) _)

end MSPN.Valuative

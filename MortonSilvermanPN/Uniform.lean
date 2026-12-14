import MSPN.EmbeddedPoints
import MSPN.ModelContradiction

/-! # Morton–Silverman on projective space, conditional on Kawamata–Viehweg vanishing

The geometric model and the extension to the field of the chosen graph
are constructed inside the proof. The vanishing premise is the explicit
proposition in `MSPN.AdjointVanishing`.
-/
namespace MSPN

theorem uniform_of_kawamata_viehweg (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (kv : KawamataViehweg) : Uniform N d D := by
  apply uniform_of_no_sequence
  intro s
  obtain ⟨C⟩ := extract_core s (by omega)
  obtain ⟨M,va,base⟩ := C.exists_normalModel hd
  exact M.contradiction va base hd hD kv

/-- One bound, independent of the number field and the map. -/
theorem morton_silverman_of_kawamata_viehweg (kv : KawamataViehweg)
    (N d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ L : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ f : Pt K N → Pt K N, Presented d f →
        ∃ S : Finset (Pt K N), S.card ≤ L ∧
          ∀ x, x ∈ S ↔ ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x :=
  uniform_of_kawamata_viehweg N d D hd hD kv

end MSPN

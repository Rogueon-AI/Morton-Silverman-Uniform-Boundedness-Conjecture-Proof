import MSPN.DirectPattern

/-!
# Graph samples from direct section evaluations

Taking the smaller section space to consist of constants identifies its
multipliers into V with V itself. With the empty wedge system, only the
graph evaluation matrix needs a nonsingular pivot.
-/
namespace MSPN.GraphPattern
open Module Matrix
open scoped Classical
noncomputable section

variable {K X : Type} [Field K] [Nonempty X]
    {q R s t : ℕ} {G : Set (X × X)} {V : Submodule K (X → K)}

/-- The constant function one is a basis for a pointwise generating system
whose multiplier space into V is exactly V. -/
theorem constant_basis (V : Submodule K (X → K)) :
    ∃ (U : Submodule K (X → K)) (u : Module.Basis (Fin 1) K U),
      (∀ i x, (u i).val x = 1) ∧ GeneratesAtPoints U ∧ MultiplierExtension U V V := by
  let U := Submodule.span K ({1} : Set (X → K))
  let e : U := ⟨1, Submodule.mem_span_singleton_self _⟩
  have he : e ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h : (1 : X → K) = 0)
  have hd : finrank K U = 1 := finrank_span_singleton (one_ne_zero : (1 : X → K) ≠ 0)
  let u := FiniteDimensional.basisSingleton (Fin 1) hd e he
  refine ⟨U,u,?_,fun x => ⟨e,one_ne_zero⟩,?_⟩
  · intro i x
    unfold u
    rw [FiniteDimensional.basisSingleton_apply]
    rfl
  · intro r
    constructor
    · intro hr w
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp w.property
      have h : r * w.val = c • r := by
        rw [← hc]
        funext x
        simp [mul_comm]
      rw [h]
      exact V.smul_mem c hr
    · intro h
      simpa only [show e.val = 1 from rfl,mul_one] using h e

/-- A nonsingular minor of the graph evaluation matrix is enough to
supply a sample, with the one-dimensional system of constants as U. -/
theorem direct_sample
    (word : Fin s ⊕ Fin t ≃ (Fin R → Fin (q+1) × Fin (q+1)))
    (T : Fin s → G) (B : Module.Basis (Fin (q+1)) K V)
    (hV : GeneratesAtPoints V)
    (hdet : (((direct word).evaluations G B).submatrix T id).toCols₁.det ≠ 0) :
    Nonempty ((direct word).Sample (directLabels T B) G V) := by
  obtain ⟨U,u,hu,hU,hext⟩ := constant_basis V
  let pairs : Fin s → Bool → X := fun j side =>
    if side then (T j).val.2 else (T j).val.1
  refine ⟨⟨U,V,u,B,hU,hV,hext,?_,fun i => Fin.elim0 i,
    direct_pivot word T B,pairs,fun j => (T j).property,?_,?_⟩⟩
  · exact (Module.finrank_eq_card_basis B).trans (Fintype.card_fin _)
  · intro j side
    refine ⟨1,one_ne_zero,?_,?_⟩
    · rw [hu]
      exact one_ne_zero
    · intro k
      rw [one_mul]
      exact direct_read word T B j side k
  · rwa [direct_rows]

end
end MSPN.GraphPattern

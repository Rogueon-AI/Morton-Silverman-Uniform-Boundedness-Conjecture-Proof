import MSPN.RawLift
import MSPN.BasisChange

namespace MSPN
open Projectivization
open scoped Classical
noncomputable section
variable {N d D q R : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

/-- Use only nonzero lifts. Then some coordinate evaluates nontrivially
at every point, even for a linearly degenerate support. -/
theorem RawLift.coordinates (L : RawLift C q R) :
    ∃ (A : Type) (_ : Nonempty A) (G : Set (A × A))
        (V : Submodule (LimitField s) (A → LimitField s))
        (B : Module.Basis (Fin (q+1)) (LimitField s) V),
      GeneratesAtPoints V ∧
      ∃ (hx : ∀ z : G, (fun i => (B i).val z.val.1) ≠ 0)
        (hy : ∀ z : G, (fun i => (B i).val z.val.2) ≠ 0),
        Set.range (fun z : G => Projectivization.mk _ _ (hx z)) = L.X ∧
        ∀ z : G, L.g (Projectivization.mk _ _ (hx z)) = Projectivization.mk _ _ (hy z) := by
  let E := Fin (q+1) → LimitField s
  let A := {x : E // x ≠ 0}
  let p (a : A) := Projectivization.mk (LimitField s) a.val a.property
  let G : Set (A × A) := {z | p z.1 ∈ L.X ∧ L.g (p z.1) = p z.2}
  have hn : Nonempty A := ⟨⟨fun _ => 1,Function.ne_iff.mpr ⟨0,one_ne_zero⟩⟩⟩
  have hspan : Submodule.span (LimitField s) (Set.range (Subtype.val : A → E)) = ⊤ := by
    apply top_unique
    intro x _
    by_cases h : x = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨x,h⟩,rfl⟩
  obtain ⟨V,B,hB⟩ := coordinate_basis _ hspan
  have hv (a : A) : (fun i => (B i).val a) ≠ 0 := by
    rw [hB]
    exact a.property
  have eq (a : A) : Projectivization.mk _ _ (hv a) = p a :=
    (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,(one_smul _ _).trans (hB a).symm⟩
  refine ⟨A,hn,G,V,B,?_,fun z => hv z.val.1,fun z => hv z.val.2,?_,?_⟩
  · intro a
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hv a)
    exact ⟨B i,hi⟩
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      change Projectivization.mk _ _ (hv z.val.1) ∈ L.X
      rw [eq]
      exact z.property.1
    · intro h
      let a : A := ⟨y.rep,y.rep_nonzero⟩
      let b : A := ⟨(L.g y).rep,(L.g y).rep_nonzero⟩
      have ha : p a = y := y.mk_rep
      have hb : p b = L.g y := (L.g y).mk_rep
      have hg : (a,b) ∈ G := show p a ∈ L.X ∧ L.g (p a) = p b by simp only [ha,hb,h,and_self]
      exact ⟨⟨_,hg⟩,(eq a).trans ha⟩
  · intro z
    rw [eq,eq]
    exact z.property.2

end
end MSPN

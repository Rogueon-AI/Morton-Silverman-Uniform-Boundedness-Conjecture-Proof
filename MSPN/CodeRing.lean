import MSPN.CodeGenericPoint
import MSPN.PairRecovery

/-! # Interpreting graph coefficients in the function field of the code -/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
noncomputable section

theorem CodeBase.coeff_lift {N d D k a : ℕ} {s : ∀ i, Large N d D i}
    {c : Fin k → LimitField s} {e : Fin (a+1) ≃ Fin k} (B : CodeBase (c ∘ e)) :
    ∃ (f : B.B.Fn →+* LimitField s)
      (r : ↥(Subfield.closure (codeRatios limitFilter (codeAt c))) →+* B.B.Fn),
      Sp.map f ≫ B.B.ptFn.hom = B.G.w.hom ∧
      f.comp r = (Subfield.closure (codeRatios limitFilter (codeAt c))).subtype := by
  let f := B.G.w.evalFn B.G.hw
  let E := Subfield.closure (codeRatios limitFilter (codeAt c))
  have sub : E ≤ B.G.w.evalField := by
    rw [B.evalField]
    apply Subfield.closure_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply Subfield.subset_closure
    refine ⟨(e.symm i,e.symm j),?_⟩
    change c (e (e.symm i)) / c (e (e.symm j)) =
      Ultrafield.mk (u := limitFilter) (Ultrafield.rep (c i) / Ultrafield.rep (c j))
    rw [e.apply_symm_apply,e.apply_symm_apply,Ultrafield.mk_div,
      Ultrafield.mk_rep,Ultrafield.mk_rep]
  have lift (t : E) : ∃ y : B.B.Fn, f y = t.val := by
    have ht : t.val ∈ (B.G.w.evalField : Set (LimitField s)) := sub t.property
    rw [← B.G.w.map_evalFn B.G.hw,Scheme.pt.coe_evalField] at ht
    obtain ⟨z,hz⟩ := ht
    rw [Scheme.pt.eval_map] at hz
    exact ⟨_,hz⟩
  choose r hr using lift
  let ρ : E →+* B.B.Fn := {
    toFun := r
    map_one' := f.injective (by rw [hr,map_one]; rfl)
    map_zero' := f.injective (by rw [hr,map_zero]; rfl)
    map_add' := fun x y => f.injective (by rw [hr,map_add,hr,hr]; rfl)
    map_mul' := fun x y => f.injective (by rw [hr,map_mul,hr,hr]; rfl) }
  exact ⟨f,ρ,congrArg Scheme.pt.hom (B.G.w.map_evalFn B.G.hw),RingHom.ext hr⟩

end
end MSPN

import MSPN.Normalized

namespace MSPN
open Filter Projectivization OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D k : ℕ} {s : ∀ i, Large N d D i}

/-- A nonzero graph code gives a projective base point whose height is
exactly the graph height on the indices used for specialization. -/
theorem exists_codePoint {b : ℕ} (c : Fin k → LimitField s)
    (e : Fin (b+1) ≃ Fin k) (hc : c ∘ e ≠ 0) :
    ∃ z : ∀ i, Pt (s i).K b,
      upoint limitFilter z = Projectivization.mk _ (c ∘ e) hc ∧
      ∀ᶠ i in limitFilter, normalizedProjectiveHeight (z i) = ht (codeAt c i) := by
  let v := fun i => codeAt c i ∘ e
  have hv : uvec limitFilter v = c ∘ e := funext fun j => Ultrafield.mk_rep _
  have hn : uvec limitFilter v ≠ 0 := hv ▸ hc
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let z := fun i => if h : v i ≠ 0 then mk (s i).K (v i) h
                    else mk (s i).K (fun _ : Fin (b+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)
  have he : ∀ᶠ i in limitFilter, ∃ h : v i ≠ 0, z i = Projectivization.mk _ (v i) h := by
    filter_upwards [Ultrafield.mk_ne_zero.mp hj] with i hi
    have h : v i ≠ 0 := Function.ne_iff.mpr ⟨j,hi⟩
    exact ⟨h,by simp [z,h]⟩
  refine ⟨z,(upoint_of_lifts limitFilter hn he).trans ?_,?_⟩
  · exact (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,(one_smul _ _).trans hv.symm⟩
  · filter_upwards [he] with i hi
    obtain ⟨h,eq⟩ := hi
    rw [eq,normalizedProjectiveHeight, Projectivization.logHeight_mk, ht,
      NumberField.totalWeight_eq_finrank]
    exact congrArg (fun r : ℝ => r / (Module.finrank ℚ (s i).K : ℝ))
      (Height.logHeight_comp_equiv e (codeAt c i))

end
end MSPN

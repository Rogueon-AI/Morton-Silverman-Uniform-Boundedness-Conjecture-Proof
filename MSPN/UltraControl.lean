import MSPN.UltraPolarized

/-!
# Uniform control of lifted marks in a varying family

Only a large set of indices needs to admit the specified lifts.
No ambient representative is forced to lie on the variety at every index.
-/
namespace MSPN
open Function Filter
noncomputable section

variable {I T : Type} [Infinite T] {u : Ultrafilter I}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {D N q period e : ℕ} {C : ℝ} {H : I → ℝ}

/-- In addition to scale divergence this proves a simultaneous bound on
the entire orbit of each lifted mark. The threshold may depend on the
mark, but neither the constant nor the threshold depends on the iterate. -/
theorem ultra_control (Y : ∀ i, Set (Pt (F i) q)) (g : ∀ i, Y i → Y i)
    (ν : ∀ i, Y i → Pt (F i) N) (f : ∀ i, Pt (F i) N → Pt (F i) N)
    (rep : ∀ i, T → Pt (F i) q) (he : 1 < e)
    (hd : ∀ i, Module.finrank ℚ (F i) ≤ D) (hH : ∀ᶠ i in u, 1 ≤ H i)
    (comm : ∀ᶠ i in u, Semiconj (ν i) (g i) (f i)^[period])
    (fib : ∀ᶠ i in u, ∀ y, (ν i ⁻¹' {y}).Finite)
    (cert : ∀ᶠ i in u, Nonempty (Polarized (Y i) (g i) e (C * H i)))
    (mark : ∀ t, ∀ᶠ i in u, ∃ y : Y i, y.val = rep i t ∧ MortOrbit.Preperiodic (f i) (ν i y))
    (sep : ∀ x y, x ≠ y → ∀ᶠ i in u, rep i x ≠ rep i y) :
    Tendsto H u atTop ∧ ∀ t, ∀ᶠ i in u, ∃ y : Y i, y.val = rep i t ∧ ∀ n : ℕ,
      normalizedProjectiveHeight (((g i)^[n] y).val) ≤ max 1 (C / ((e:ℝ)-1)) * H i := by
  have he' : (1:ℝ) < e := by exact_mod_cast he
  have hb : ∀ t, ∀ᶠ i in u, ∃ y : Y i, y.val = rep i t ∧ ∀ n : ℕ,
      normalizedProjectiveHeight (((g i)^[n] y).val) ≤ max 1 (C / ((e:ℝ)-1)) * H i := by
    intro t
    filter_upwards [hH,comm,fib,cert,mark t] with i hi hc hf hp hm
    obtain ⟨y,hy,hpre⟩ := hm
    have hfin := finite_forwardOrbit_of_semiconj hc hf (finite_of_repeat _ hpre)
    refine ⟨y,hy,?_⟩
    exact height_bound_of_finite_forwardOrbit
      (h := fun z : Y i => normalizedProjectiveHeight z.val) he' (zero_le_one.trans hi)
      hp.some.growth hfin
  refine ⟨?_,hb⟩
  apply tendsto_height_scale_of_marks (uniformNorthcott_projective (Fin (q+1)) F hd)
    (zero_le_one.trans (le_max_left 1 (C / ((e:ℝ)-1)))) rep sep
  intro t
  filter_upwards [hb t] with i hi
  obtain ⟨y,hy,hh⟩ := hi
  rw [← hy]
  exact hh 0

end
end MSPN

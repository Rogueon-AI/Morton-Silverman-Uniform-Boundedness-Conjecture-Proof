import MSPN.Specializes

/-!
# Transport and specialization of rational coordinate formulas

The numerator and denominator are ordinary rational polynomials. Each
formula uses the same polynomials after specialization. The domain test
for a denominator transfers to a set in the ultrafilter.
-/
namespace MSPN.PointField
open Filter MvPolynomial OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {α β K : Type} [Field K] [CharZero K]

theorem RationalAt.reindex {v : α → K} {w : β → K} {z : K} (h : RationalAt v z)
    (hw : Set.range v ⊆ Set.range w) : RationalAt w z := by
  choose f hf using fun i => hw (Set.mem_range_self i)
  have he : w ∘ f = v := funext hf
  obtain ⟨p,q,hq,hz⟩ := h
  refine ⟨rename f p,rename f q,?_,?_⟩
  · rwa [aeval_rename,he]
  · rwa [aeval_rename,aeval_rename,he]

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
    {u : Ultrafilter ι}

/-- Rational polynomial evaluation commutes with passage to classes. -/
theorem mk_aeval (u : Ultrafilter ι) (v : ∀ i, α → F i) (p : MvPolynomial α ℚ) :
    Ultrafield.mk (u := u) (fun i => aeval (v i) p) = aeval (uvec u v) p := by
  let A : MvPolynomial α ℚ →+* (∀ i, F i) :=
    { toFun := fun f i => aeval (v i) f
      map_zero' := by funext i; exact map_zero _
      map_one' := by funext i; exact map_one _
      map_add' := by intro a b; funext i; exact map_add _ _ _
      map_mul' := by intro a b; funext i; exact map_mul _ _ _ }
  have h : (Ultrafield.mk (u := u)).comp A = (aeval (uvec u v)).toRingHom := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro j
    change Ultrafield.mk (u := u) (fun i => aeval (v i) (X j : MvPolynomial α ℚ)) =
      aeval (uvec u v) (X j : MvPolynomial α ℚ)
    simp only [aeval_X,uvec]
  exact RingHom.congr_fun h p

theorem rational_transfer_one (v : ∀ i, α → F i) (z : ∀ i, F i)
    (h : RationalAt (uvec u v) (Ultrafield.mk (u := u) z)) :
    ∀ᶠ i in u, RationalAt (v i) (z i) := by
  obtain ⟨p,q,hq,he⟩ := h
  rw [← mk_aeval] at hq
  rw [← mk_aeval, ← mk_aeval, ← Ultrafield.mk_div] at he
  filter_upwards [Ultrafield.mk_ne_zero.mp hq, Ultrafield.mk_eq_mk.mp he] with i hi hj
  exact ⟨p,q,hi,hj⟩

/-- Finitely many formulas hold simultaneously in the coefficient fields
on one set in the ultrafilter. The source may be empty or infinite. -/
theorem rational_transfer [Finite β] (v : ∀ i, α → F i) (w : ∀ i, β → F i)
    (h : ∀ j, RationalAt (uvec u v) (uvec u w j)) :
    ∀ᶠ i in u, ∀ j, RationalAt (v i) (w i j) :=
  eventually_all.mpr fun j => rational_transfer_one v (fun i => w i j) (h j)

end
end MSPN.PointField

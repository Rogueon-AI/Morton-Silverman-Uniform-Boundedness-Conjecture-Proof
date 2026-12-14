import MSPN.ValLocal

/-! # Compactness for charts given by finitely many integral elements -/
namespace MSPN.Valuative
open Filter
open scoped Classical

/-- A limit valuation ring, computed by membership in almost all rings. -/
def limitRing {K J : Type} [Field K] (u : Ultrafilter J) (R : J → ValuationSubring K) :
    ValuationSubring K where
  carrier := {x | ∀ᶠ j in u, x ∈ R j}
  one_mem' := Eventually.of_forall fun j => (R j).one_mem
  zero_mem' := Eventually.of_forall fun j => (R j).zero_mem
  add_mem' := fun {x y} hx hy => (hx.and hy).mono fun j h => (R j).add_mem x y h.1 h.2
  mul_mem' := fun {x y} hx hy => (hx.and hy).mono fun j h => (R j).mul_mem x y h.1 h.2
  neg_mem' := fun {x} hx => hx.mono fun j h => (R j).neg_mem x h
  mem_or_inv_mem' := fun x => Ultrafilter.eventually_or.mp
    (Eventually.of_forall fun j => (R j).mem_or_inv_mem x)

/-- Any cover of the valuation rings containing the ground field by
finite integrality tests has a finite subcover. -/
theorem finite_valuation_charts {K I : Type} [Field K] [CharZero K]
    (s : I → Set K) (hs : ∀ i, (s i).Finite)
    (h : ∀ R : ValuationSubring K, (∀ q : ℚ, algebraMap ℚ K q ∈ R) →
      ∃ i, s i ⊆ (R : Set K)) :
    ∃ t : Finset I, ∀ R : ValuationSubring K, (∀ q : ℚ, algebraMap ℚ K q ∈ R) →
      ∃ i ∈ t, s i ⊆ (R : Set K) := by
  by_contra hn
  have bad (t : Finset I) : ∃ R : ValuationSubring K,
      (∀ q : ℚ, algebraMap ℚ K q ∈ R) ∧ ¬ ∃ i ∈ t, s i ⊆ (R : Set K) := by
    obtain ⟨R,hR⟩ := not_forall.mp (not_exists.mp hn t)
    exact ⟨R,not_imp.mp hR⟩
  choose R rat fail using bad
  let u := Ultrafilter.of (atTop : Filter (Finset I))
  have hQ (q : ℚ) : algebraMap ℚ K q ∈ limitRing u R :=
    Eventually.of_forall fun t => rat t q
  obtain ⟨i,hi⟩ := h _ hQ
  have ha : ∀ᶠ t in u, ∀ x ∈ s i, x ∈ R t :=
    (eventually_all_finite (hs i)).mpr fun _ hx => hi hx
  have hb : ∀ᶠ (t : Finset I) in u, i ∈ t :=
    (eventually_finset_mem_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨t,ht,ht'⟩ := (ha.and hb).exists
  exact fail t ⟨i,ht',fun _ hx => ht _ hx⟩

end MSPN.Valuative

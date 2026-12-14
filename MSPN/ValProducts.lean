import MSPN.ValCertificate
import MSPN.DiffBasis
import MSPN.DiffFrame

/-! # A first certificate for products of coordinates -/
namespace MSPN.Valuative
open Module OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {K I A W : Type} [Field K] [Fintype I] [Fintype A]

theorem largest_pair (R : ValuationSubring K) (X : I → K) :
    ∃ p : I → Fin 2, (∏ i, ![X i,1] (p i)) ≠ 0 ∧
      ∀ (A : Type) [Fintype A] (f : A → I), Function.Injective f →
        ∀ y : A → K, (∀ j, y j = X (f j) ∨ y j = 1) →
        (∏ j, y j) / (∏ i, ![X i,1] (p i)) ∈ R := by
  have h (i : I) : ∃ b : Fin 2, ![X i,1] b ≠ 0 ∧
      X i / ![X i,1] b ∈ R ∧ 1 / ![X i,1] b ∈ R := by
    by_cases hi : X i ∈ R
    · exact ⟨1,one_ne_zero,by simpa,by simp⟩
    · have hz : X i ≠ 0 := fun e => hi (e.symm ▸ R.zero_mem)
      exact ⟨0,hz,by simp [hz],by simpa using (R.mem_or_inv_mem _).resolve_left hi⟩
  choose p hp hx ho using h
  let d := fun i => ![X i,1] (p i)
  refine ⟨p,Finset.prod_ne_zero_iff.mpr fun i _ => hp i,?_⟩
  intro A _ f hf y hy
  let t := Finset.univ.image f
  have hd : (∏ i, d i) = (∏ j, d (f j)) * ∏ i ∈ tᶜ, d i := by
    rw [← Finset.prod_image hf.injOn]
    exact (Finset.prod_mul_prod_compl t d).symm
  change (∏ j, y j) / (∏ i, d i) ∈ R
  rw [hd,div_mul_eq_div_div, div_eq_mul_inv]
  apply R.mul_mem
  · rw [← Finset.prod_div_distrib]
    apply prod_mem
    intro j _
    rcases hy j with h'|h' <;> rw [h']
    · exact hx _
    · exact ho _
  · rw [← Finset.prod_inv_distrib]
    exact prod_mem fun i _ => by simpa only [one_div] using ho i

variable [CharZero K]

theorem subproduct_certificate (X : I → K) (pool : Set K) (hpool : ∀ i, X i ∈ pool)
    (w : W → K) (a : K) (ha : a ≠ 0) (hw : w ≠ 0)
    (f : W → A → I) (hf : ∀ j, Function.Injective (f j))
    (he : ∀ j, a * w j = ∏ i, X (f j i)) :
    Certificate pool w 1 (3 * Fintype.card I) := by
  let L := Subfield.closure (Set.range X)
  let y : I → L := gen X
  let v : W → L := fun j => ∏ i, y (f j i)
  have hv (j) : (v j).val = a * w j := by
    rw [he]
    change L.subtype (∏ i, y (f j i)) = _
    rw [map_prod]
    rfl
  have hn : v ≠ 0 := by
    intro h
    apply hw
    funext j
    apply (mul_eq_zero.mp _).resolve_left ha
    rw [← hv,h]
    rfl
  obtain ⟨d,b,g,_,hg,hb⟩ := diff_basis_closure X
  let idx : Fin 3 × I ≃ Fin (3 * Fintype.card I) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin I)).trans finProdFinEquiv
  let z := fun j => y (idx.symm j).2
  refine ⟨Set.range X,Set.finite_range X,Set.range_subset_iff.mpr hpool,
    d,b,v,a,z,hn,ha,hv,fun j => Set.mem_range_self _,?_⟩
  intro R _
  obtain ⟨p,hp,hmax⟩ := largest_pair R y
  let D := ∏ i, ![y i,1] (p i)
  let c := fun j => p (idx.symm j).2
  have hd : pairs z c = D^3 := by
    change (∏ j, ![z j,1] (c j)) = _
    rw [← Equiv.prod_comp idx,Fintype.prod_prod_type]
    simp [z,c,D]
  obtain ⟨r,u,hu,hp',hr⟩ := exists_diff_frame b (fun t => y (g t)) hb R
  let P := ∏ t, ![y (g t),1] (u t)
  have hP : P / D ∈ R := by
    apply hmax _ g hg
    intro t
    generalize u t = k
    fin_cases k <;> simp
  refine ⟨r,c,hd.trans_ne (pow_ne_zero _ hp),hu,?_⟩
  intro j
  have hj : v j / D ∈ R := hmax _ _ (hf j) _ fun i => Or.inl rfl
  have hD : D ≠ 0 := hp
  have hP' : P ≠ 0 := hp'
  have hJ : r.J b ≠ 0 := r.jac
  rw [hd,pow_one,pow_one,
    show v j / (r.J b * D ^ 3) = (v j / D) * (P / D)^2 * (r.J b * P^2)⁻¹ by field_simp]
  exact mul_mem (mul_mem hj (pow_mem hP _)) hr

theorem product_certificate {m n d : ℕ} (e : Fin d ≃ Fin m) (pool : Set K)
    (w : (Fin n → Fin d) → K) (x : Fin n → Fin m → K) (a : K)
    (ha : a ≠ 0) (hx : ∀ i j, x i j ∈ pool) (hone : ∀ i, ∃ j, x i j = 1)
    (he : ∀ j, a * w j = ∏ i, x i (e (j i))) :
    Certificate pool w 1 (3 * (n * m)) := by
  have hw : w ≠ 0 := by
    choose k hk using hone
    intro h
    have hh := he (fun i => e.symm (k i))
    simp [hk,h] at hh
  have ht := subproduct_certificate (fun i : Fin n × Fin m => x i.1 i.2) pool
    (fun i => hx _ _) w a ha hw (fun j i => (i,e (j i)))
    (fun _ _ _ h => congrArg Prod.fst h) he
  simpa only [Fintype.card_prod,Fintype.card_fin] using ht

end
end MSPN.Valuative

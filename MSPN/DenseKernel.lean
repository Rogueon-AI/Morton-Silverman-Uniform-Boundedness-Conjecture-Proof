import MSPN.PairRecovery

/-! # The equations of a dense graph are independent of the chosen chart -/
namespace MSPN
open Matrix Module Projectivization WedgeDescent Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {N d D q R k a b : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

open MvPolynomial
variable {K ι I : Type} [Field K] [Fintype ι] {W : Set (Pt K q)}
  {g : Pt K q → Pt K q} {d₀ : ℕ}

theorem RawForms.word_kernel {x y : I → Fin (q+1) → K}
    (w : ι → Fin R → Fin (q+1) × Fin (q+1)) (H : RawForms W g d₀ R)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hr : closure (Set.range fun i => Projectivization.mk K (x i) (hx i)) = W)
    (hg : ∀ i, g (Projectivization.mk K (x i) (hx i)) = Projectivization.mk K (y i) (hy i))
    (v : ι → K) :
    v ∈ LinearMap.ker (wordRows w x y).mulVecLin ↔
      ∀ z (hz : z ≠ 0), Projectivization.mk K z hz ∈ W →
        ∑ l, (∏ r, z (w l r).1 * eval z (H.P (w l r).2)) * v l = 0 := by
  let p := ∑ l, MvPolynomial.C (v l) *
    ∏ r, MvPolynomial.X (w l r).1 * H.P (w l r).2
  have hp : p.IsHomogeneous (∑ _ : Fin R, (1+d₀)) := by
    apply IsHomogeneous.sum
    intro l _
    exact (IsHomogeneous.prod _ _ _ fun r _ =>
      (isHomogeneous_X _ _).mul (H.hP (w l r).2)).C_mul _
  have ev (z : Fin (q+1) → K) : eval z p =
      ∑ l, (∏ r, z (w l r).1 * eval z (H.P (w l r).2)) * v l := by
    simp only [p,map_sum,map_mul,eval_C,map_prod,eval_X]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have sub : Set.range (fun i => Projectivization.mk K (x i) (hx i)) ⊆ W :=
    subset_closure.trans hr.subset
  have eq (i : I) : eval (x i) p = 0 ↔ (wordRows w x y *ᵥ v) i = 0 := by
    obtain ⟨hn,he⟩ := H.ha (x i) (hx i) (sub (Set.mem_range_self i))
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' K _ _ hn (hy i)).mp (he.symm.trans (hg i))
    have hne : c ≠ 0 := by
      intro h
      rw [h,zero_smul] at hc
      exact hn hc.symm
    have ht (l : ι) : (∏ r, x i (w l r).1 * eval (x i) (H.P (w l r).2)) =
        c ^ R * wordRows w x y i l := by
      have e (j) : eval (x i) (H.P j) = c * y i j := congrFun hc.symm j
      simp only [wordRows,of_apply,e,mul_left_comm _ c,Finset.prod_mul_distrib,
        Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [ev]
    simp only [ht,mul_assoc,← Finset.mul_sum,mul_eq_zero,or_iff_right (pow_ne_zero R hne)]
    rfl
  simp only [← ev]
  refine ⟨fun hv => equation_on_dense x hx hr.symm.subset hp ?_,fun hv => ?_⟩
  · exact fun i => (eq i).mpr (congrFun (show wordRows w x y *ᵥ v = 0 from hv) i)
  · exact funext fun i => (eq i).mp (hv _ (hx i) (sub (Set.mem_range_self i)))

end
end MSPN

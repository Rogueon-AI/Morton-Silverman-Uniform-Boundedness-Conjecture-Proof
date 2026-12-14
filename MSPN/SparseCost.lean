import MSPN.PairChart
import MSPN.Spread

/-!
# A cofinal collection of products suffices

The exponents may now vary with the product. There need be no construction
at fixed n, nor at fixed m.
-/
namespace MSPN
open Set
open scoped Classical
noncomputable section
variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

namespace PairLift
variable (E : PairLift C)

def costs (B J : ℕ) : Costs :=
  ⟨B,J,2 * ((E.a : ℝ) + E.b),by positivity,by positivity,by positivity⟩

def Sparse {c : Fin k → LimitField s} (L : Normalized C c) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∃ n m B J : ℕ, 0 < n ∧ 0 < m ∧
    t * (1 + B) < n ∧ t * J < (↑(d ^ C.period : ℕ) : ℝ)^m ∧
    ∀ i, Nonempty (Spread L (E.costs B J) n m univ (E.P.systems i))

theorem sparse_of_all {c : Fin k → LimitField s} {L : Normalized C c}
    (hd : 2 ≤ d) (B J : ℕ)
    (sp : ∀ n m : ℕ, 0 < n → 0 < m → ∀ i,
      Nonempty (Spread L (E.costs B J) n m univ (E.P.systems i))) : E.Sparse L := by
  intro t ht
  have he : 1 < (↑(d ^ C.period : ℕ) : ℝ) := by
    exact_mod_cast one_lt_pow₀ (show 1 < d by omega) C.positive.ne'
  obtain ⟨n,hn⟩ := exists_nat_gt (t * (1 + (B:ℝ)))
  have hn' : 0 < n := by
    have : 0 < t := by linarith
    exact_mod_cast (show 0 < (n:ℝ) from lt_trans (by positivity) hn)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max 1 (t * J)) he
  have hm' : 0 < m := by
    by_contra! h
    have := (le_max_left _ _).trans_lt hm
    simp [Nat.eq_zero_of_le_zero h] at this
  exact ⟨n,m,B,J,hn',hm',hn,(le_max_right _ _).trans_lt hm,sp n m hn' hm'⟩

theorem sparse_bounds {c : Fin k → LimitField s} {L : Normalized C c}
    (h : E.Sparse L) (F A R : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A) (hR : 1 ≤ R) :
    ∃ n m B J : ℕ, 0 < n ∧
      F * (A + B) / n < (1:ℝ)/4 ∧
      F * ((J:ℝ) * R) / (↑(d ^ C.period : ℕ) : ℝ)^m < (1:ℝ)/4 ∧
      ∀ i, Nonempty (Spread L (E.costs B J) n m univ (E.P.systems i)) := by
  let t := max 1 (max (4*F*(A+1)) (4*F*R))
  obtain ⟨n,m,B,J,hn,_,ha,hb,hp⟩ := h t (le_max_left _ _)
  have ht : 4*F*(A+1) ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht' : 4*F*R ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨n,m,B,J,hn,?_,?_,hp⟩
  · apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    have h₁ := (mul_le_mul_of_nonneg_right ht (show 0 ≤ 1 + (B:ℝ) by positivity)).trans_lt ha
    linarith only [h₁,show 0 ≤ F * A * (B:ℝ) by positivity,hF]
  · have h₂ := (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg J)).trans_lt hb
    have h₃ := lt_of_le_of_lt (show 0 ≤ 4*F*R*(J:ℝ) by positivity) h₂
    apply (div_lt_iff₀ h₃).mpr
    linarith only [h₂]

end PairLift
end
end MSPN

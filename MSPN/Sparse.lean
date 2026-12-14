import MSPN.Assembly

/-!
# A single product suffices

Once both fixed coefficients are small, one can choose the rational
Vojta parameter for that product. The error is fixed before selecting
an index with sufficiently large graph height.
-/
namespace MSPN
open Filter

variable {N d D k : ℕ} {s : ∀ i, Large N d D i} {c : Fin k → LimitField s}
  {p : Rates} {X : Type} {G : Set (X × X)} {V : Submodule (LimitField s) (X → LimitField s)}
  {Q : GraphPattern p.J}

theorem impossible_small_product
    (vojta : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (hD : 1 ≤ D) (hr : Q.degree ≤ p.r) (cheap : Cheapest (p := p) Q G V c)
    (big : Tendsto (scaleOf c) limitFilter atTop)
    {n m : ℕ} (hn : 0 < n) (ha : p.factor * p.base D / n < (1:ℝ)/4)
    (hb : p.factor * p.B / p.e^m < (1:ℝ)/4) (P : Products p Q G V c n m) : False := by
  have hc : 0 < p.factor * p.C + 1 := by
    have hL := p.hL
    have hC := p.hC
    unfold Rates.factor
    positivity
  obtain ⟨ε,hε,hε'⟩ := exists_rat_btwn (div_pos (by norm_num : (0:ℝ) < 1/4) hc)
  have eps : (0:ℚ) < ε := by exact_mod_cast hε
  have hsmall := (lt_div_iff₀ hc).mp hε'
  have hsum : p.factor * p.base D / n + p.factor * p.B / p.e^m +
      (ε:ℝ) * (p.factor * p.C + 1) < (3:ℝ)/4 := by linarith only [ha,hb,hsmall]
  obtain ⟨E,hE,ht⟩ := P.supply vojta hD eps hr cheap
  let err := 1 + E + p.r * (p.J * (E + p.L * E)) / n
  obtain ⟨i,hi,hg⟩ := (ht.and (big.eventually (eventually_gt_atTop (4 * err)))).exists
  have hH := scaleOf_ge c i
  have hineq := divided_comparison (s i).degree hn eps hH hE hi
  have hlt := mul_lt_mul_of_pos_right hsum (zero_lt_one.trans_le hH)
  unfold err at hg
  linarith only [hineq,hlt,hg]

end MSPN

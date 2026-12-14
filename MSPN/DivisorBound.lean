import MSPN.Assembly

/-!
# Passing from divisor estimates to uniform product estimates

There is one base charge, the sum of the original point heights and the
discounted sum of the iterated point heights. Neither iteration nor the
product size changes any of the constants in Costs.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D k J n m : ℕ} {s : ∀ i, Large N d D i}
  {C : Core s} {c : Fin k → LimitField s}

structure Costs where
  base : ℝ
  adj : ℝ
  width : ℝ
  base_nonneg : 0 ≤ base
  adj_nonneg : 0 ≤ adj
  width_nonneg : 0 ≤ width

def charges (C : Core s) (J r : ℕ) (R : ℝ) (hR : 1 ≤ R) (hd : 2 ≤ d) (a : Costs) : Rates where
  J := J
  r := r
  L := a.width
  e := ((d ^ C.period : ℕ) : ℝ)
  A := a.base
  B := a.adj * R
  C := a.base + R
  X := R
  hL := a.width_nonneg
  he := by exact_mod_cast one_lt_pow₀ (show 1 < d by omega) C.positive.ne'
  hA := a.base_nonneg
  hB := mul_nonneg a.adj_nonneg (zero_le_one.trans hR)
  hC := add_nonneg a.base_nonneg (zero_le_one.trans hR)
  hX := hR

/-- Two height-machine inequalities on the total space. The term
a.base * H covers the base twist and the one vertical rounding error. -/
def DivisorEstimate (a : Costs) (e : ℝ) (m : ℕ) (H E : ℝ)
    (hK hA hw : ℝ) (P G : Fin n → ℝ) : Prop :=
  hA ≤ a.base * H + ∑ j, P j + E ∧
  hw ≤ hK + a.base * H + a.adj / e^m * ∑ j, G j + E

theorem DivisorEstimate.uniform {a : Costs} {e R H E hK hA hw : ℝ}
    {P G : Fin n → ℝ} (h : DivisorEstimate a e m H E hK hA hw P G)
    (he : 1 < e) (hb : 0 ≤ H) (hn : 0 < n)
    (hp : ∀ j, P j ≤ R * H) (hg : ∀ j, G j ≤ R * H) :
    hA ≤ n * (a.base + R) * H + E ∧
    hw ≤ hK + (a.base + n * (a.adj * R / e^m)) * H + E := by
  have aux {v : Fin n → ℝ} (hv : ∀ j, v j ≤ R * H) :
      ∑ j, v j ≤ (n : ℝ) * (R * H) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hv j
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := le_mul_of_one_le_left (mul_nonneg a.base_nonneg hb) hn'
  constructor
  · linarith only [h.1, aux hp, hh]
  · have hn0 := div_nonneg a.adj_nonneg (pow_nonneg (zero_le_one.trans he.le) m)
    refine h.2.trans ?_
    calc
      _ ≤ hK + a.base * H + a.adj / e^m * ((n:ℝ) * (R * H)) + E :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (aux hg) hn0)) le_rfl
      _ = _ := by ring

/-- A tuple of marked points and representatives of their m-th images.
Membership is only required on the generic fiber. -/
structure MarkedTuple (L : Normalized C c) (n m : ℕ) where
  original : Fin n → ∀ i, Pt (s i).K L.q
  image : Fin n → ∀ i, Pt (s i).K L.q
  marked : ∀ j, upoint limitFilter (original j) ∈ L.T
  iterate : ∀ j, upoint limitFilter (image j) = L.g^[m] (upoint limitFilter (original j))

theorem MarkedTuple.bounded {L : Normalized C c} {R : ℝ}
    (t : MarkedTuple L n m) (hb : L.Bounded R) :
    ∀ᶠ i in limitFilter, (∀ j, normalizedProjectiveHeight (t.original j i) ≤ R * scaleOf c i) ∧
                         (∀ j, normalizedProjectiveHeight (t.image j i) ≤ R * scaleOf c i) := by
  apply Filter.Eventually.and
  · exact eventually_all.mpr (fun j => hb _ (t.marked j))
  · refine eventually_all.mpr (fun j => hb _ ?_)
    rw [t.iterate]
    exact L.marks.2.2.iterate m (t.marked j)

end
end MSPN

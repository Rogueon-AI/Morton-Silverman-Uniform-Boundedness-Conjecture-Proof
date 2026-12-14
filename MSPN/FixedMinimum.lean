import MortonSilvermanPN.FlatFamily

/-!
# The graph minimum can precede the choice of adjoints

Only the lower bound on samples uses graph minimality. Its scale may have
a different number of coordinates from the chart used in the comparison.
-/
namespace MSPN.PairLift
open Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

theorem fixed_sparse (E : PairLift C) (hd : 2 ≤ d) (kv : KawamataViehweg)
    {k : ℕ} {c : Fin k → LimitField s} (L : Normalized C c)
    (families : ∃ J : ℕ, ∀ m₀ : ℕ, ∃ m ≥ m₀, Nonempty (FlatFamily E L m J)) :
    E.Sparse L := by
  obtain ⟨J,hJ⟩ := families
  intro t _
  have he : 1 < (↑(d ^ C.period : ℕ) : ℝ) := by
    exact_mod_cast one_lt_pow₀ (show 1 < d by omega) C.positive.ne'
  obtain ⟨m₀,hm₀⟩ := pow_unbounded_of_one_lt (t * (J:ℝ)) he
  obtain ⟨m,hm,⟨F⟩⟩ := hJ (m₀+1)
  obtain ⟨P⟩ := F.base
  obtain ⟨price⟩ := base_charge P.big P.A P.Δ P.b
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (t * (1 + (price.r:ℝ)))
  obtain ⟨n,hn,both⟩ := P.products price (n₀+1)
  refine ⟨n,m,price.r,J,by omega,by omega,hn₀.trans_le ?_,
    hm₀.trans_le (pow_le_pow_right₀ he.le (by omega)),?_⟩
  · exact_mod_cast (show n₀ ≤ n by omega)
  · intro side
    obtain ⟨j,hj,⟨G⟩⟩ := both side
    exact G.spread kv hd P.gen (E.costs price.r J) le_rfl (Nat.cast_le.mpr hj)

theorem fixed_contradiction (E : PairLift C) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (kv : KawamataViehweg) {k : ℕ} {c : Fin k → LimitField s} (L : Normalized C c)
    (mini : ∀ (D' : AdjacentPlan E.a E.b (E.q+1) E.R), E.P.Rank D' →
      ∀ x : Fin D'.J → LimitField s, D'.pattern.Sample x E.P.G E.P.V →
        ∀ᶠ i in limitFilter, chartValue D'.pattern.polynomials (codeAt x i) ≠ 0 ∧
          ht (codeAt c i) ≤ ht (chartValue D'.pattern.polynomials (codeAt x i)))
    (families : ∃ J : ℕ, ∀ m₀ : ℕ, ∃ m ≥ m₀, Nonempty (FlatFamily E L m J)) :
    False := by
  obtain ⟨D',hr,hm⟩ := E.P.uniform_plan E.R
  let U := E.initial D' hr hd
  let P := E.chart D' hr hm hd
  obtain ⟨big,R,hR,hbound⟩ := L.specialize hd
  let F := (U.F.P.degree : ℝ) * U.F.J * (2 * ((E.a:ℝ) + E.b))
  obtain ⟨n,m,B,J,hn,ha,hb,prod⟩ := E.sparse_bounds (E.fixed_sparse hd kv L families)
    F (10 * (D:ℝ)^5 * R) R (by unfold F; positivity) (by positivity) hR
  let p := charges C U.F.J U.F.P.degree R hR hd (E.costs B J)
  apply impossible_small_product (p := p) (Q := U.F.P) (G := U.F.G) (V := U.F.V)
    (c := c) OAI.NumberTheory.Vojta.truncated_height_inequality hD le_rfl (mini D' hr)
    big hn ha hb
  have wide : P.Enough (E.costs B J) := by
    intro i
    cases i
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg E.b)) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg E.a)) (by norm_num)
  let T (i) := ((prod i).some.tensor hd).some
  exact {
    A := Fin n → P.A, top := slices (Fin n) P.A, irr := slice_irreducible
    marks := Copies n P.T, dense := slice_dense P.dense
    x := fun z i j => (P.slot j).value (z i)
    samples := P.sample.copies P.dense n
    Y := fun j => (T (P.system j)).Y
    opens := fun j => (T (P.system j)).column (P.usable j) P.dense
      (wide _) hn hd hR hbound U.F.J U.F.P.degree }

end
end MSPN.PairLift

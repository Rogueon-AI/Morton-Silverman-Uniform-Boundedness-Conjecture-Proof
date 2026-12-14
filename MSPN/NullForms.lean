import MSPN.Lift
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Homogeneous Bézout identities, including the case of a closed projective subvariety.
The identities are produced over the ground field via the affine Nullstellensatz.
-/
namespace MSPN
open MvPolynomial Finset
noncomputable section

variable {K : Type} [Field K] {σ τ : Type} [Fintype σ] [Fintype τ] {d : ℕ}

omit [Fintype σ] in
/-- Project the first factor of a product with a homogeneous form. -/
lemma homogeneous_product_component (P Q : MvPolynomial σ K)
    (hq : Q.IsHomogeneous d) (n : ℕ) (h : d ≤ n) :
    homogeneousComponent n (P * Q) = homogeneousComponent (n-d) P * Q := by
  conv_lhs => rw [← sum_homogeneousComponent P, sum_mul, map_sum]
  have step (i : ℕ) :
      homogeneousComponent n (homogeneousComponent i P * Q) =
        if i = n - d then homogeneousComponent i P * Q else 0 := by
    have hiff : n = i + d ↔ i = n - d := by omega
    simp only [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i P).mul hq), hiff]
  simp only [step, sum_ite_eq', mem_range]
  split
  · rfl
  · next hh => rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

/-- If homogeneous forms have no nonzero geometric common zero,
the power of every variable lies in the ideal in one common degree.
Every coefficient polynomial has the required complementary degree. -/
theorem homogeneous_nullstellensatz (F : τ → MvPolynomial σ K) (b : τ → ℕ)
    (hf : ∀ t, (F t).IsHomogeneous (b t))
    (hn : ∀ x : σ → AlgebraicClosure K, (∀ t, aeval x (F t) = 0) → x = 0)
    (l : ℕ) :
    ∃ (n : ℕ) (A : σ → τ → MvPolynomial σ K),
      l ≤ n ∧ (∀ t, b t ≤ n) ∧ (∀ i t, (A i t).IsHomogeneous (n - b t)) ∧
      ∀ i, ∑ t, A i t * F t = X i ^ n := by
  classical
  let I := Ideal.span (Set.range F)
  have hr (i : σ) : (X i : MvPolynomial σ K) ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
    intro x hx
    have hx0 := hn x (fun t => hx (F t) (Ideal.subset_span (Set.mem_range_self t)))
    rw [aeval_X, hx0]
    rfl
  choose e he using fun i => Ideal.mem_radical_iff.mp (hr i)
  let n := max (max l (univ.sup b)) (univ.sup e)
  have hne (i : σ) : e i ≤ n :=
    (le_sup (f := e) (mem_univ i)).trans (le_max_right _ _)
  have hnb (t : τ) : b t ≤ n :=
    (le_sup (f := b) (mem_univ t)).trans ((le_max_right _ _).trans (le_max_left _ _))
  choose C hC using fun i => Ideal.mem_span_range_iff_exists_fun.mp
    (I.pow_mem_of_pow_mem (he i) (hne i))
  refine ⟨n, fun i t => homogeneousComponent (n - b t) (C i t),
    (le_max_left _ _).trans (le_max_left _ _), hnb,
    fun _ _ => homogeneousComponent_isHomogeneous _ _, ?_⟩
  intro i
  have hh := congrArg (homogeneousComponent n) (hC i)
  rw [map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow _ _)] at hh
  refine Eq.trans (sum_congr rfl fun t _ => ?_) hh
  exact (homogeneous_product_component (C i t) (F t) (hf t) n (hnb t)).symm

/-- Polynomial identities on the cone. The forms defining a subvariety
may have different degrees. Their coefficients drop out at every point
of the subvariety, also after extending the ground field. -/
theorem subvariety_nullstellensatz (G : σ → MvPolynomial σ K)
    (J : τ → MvPolynomial σ K) (b : τ → ℕ)
    (hg : ∀ i, (G i).IsHomogeneous d) (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : σ → AlgebraicClosure K, x ≠ 0 → (∀ t, aeval x (J t) = 0) →
      (fun j => aeval x (G j)) ≠ 0) :
    ∃ (r : ℕ) (A : σ × σ → MvPolynomial σ K) (B : σ × τ → MvPolynomial σ K),
      (∀ t, (A t).IsHomogeneous r) ∧
      (∀ t, (B t).IsHomogeneous (r+d-b t.2)) ∧
      ∀ k, (∑ j, A (k,j) * G j) + (∑ t, B (k,t) * J t) = X k ^ (r+d) := by
  let F := Sum.elim G J
  let e := Sum.elim (fun _ : σ => d) b
  have hf : ∀ t, (F t).IsHomogeneous (e t) := by
    rintro (j | t)
    · exact hg j
    · exact hj t
  have hzero : ∀ x : σ → AlgebraicClosure K, (∀ t, aeval x (F t) = 0) → x = 0 := by
    intro x h
    by_contra hx
    exact hn x hx (fun t => h (.inr t)) (funext fun j => h (.inl j))
  obtain ⟨n,C,hd,_,hc,he⟩ := homogeneous_nullstellensatz F e hf hzero d
  refine ⟨n-d, fun t => C t.1 (.inl t.2), fun t => C t.1 (.inr t.2),
    fun t => hc t.1 (.inl t.2), ?_, ?_⟩
  · intro t
    rw [Nat.sub_add_cancel hd]
    exact hc t.1 (.inr t.2)
  · intro k
    rw [Nat.sub_add_cancel hd]
    have hh := he k
    rw [Fintype.sum_sum_type] at hh
    exact hh

/-- Restrict the homogeneous identities to the variety cut out by J. -/
theorem subvariety_growth (G : σ → MvPolynomial σ K)
    (J : τ → MvPolynomial σ K) (b : τ → ℕ)
    (hg : ∀ i, (G i).IsHomogeneous d) (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : σ → AlgebraicClosure K, x ≠ 0 → (∀ t, aeval x (J t) = 0) →
      (fun j => aeval x (G j)) ≠ 0) :
    ∃ (r : ℕ) (A : σ × σ → MvPolynomial σ K), (∀ t, (A t).IsHomogeneous r) ∧
      ∀ (x : σ → K), (∀ t, (J t).eval x = 0) → ∀ k,
        ∑ j, (A (k,j)).eval x * (G j).eval x = x k ^ (r+d) := by
  obtain ⟨r,A,B,hA,_,he⟩ := subvariety_nullstellensatz G J b hg hj hn
  refine ⟨r,A,hA,?_⟩
  intro x hx k
  simpa only [map_add, map_sum, map_mul, hx, mul_zero, sum_const_zero, add_zero, map_pow,
    eval_X] using congrArg (eval x) (he k)

variable {N : ℕ} {f : Pt K N → Pt K N}

theorem Presented.nullstellensatz (hf : Presented d f) :
    ∃ (r : ℕ) (A : Fin (N+1) × Fin (N+1) → MvPolynomial (Fin (N+1)) K)
      (G : Fin (N+1) → MvPolynomial (Fin (N+1)) K),
      (∀ t, (A t).IsHomogeneous r) ∧
      (∀ j, (G j).IsHomogeneous d) ∧
      (∀ x k, ∑ j, (A (k,j)).eval x * (G j).eval x = x k ^ (r+d)) ∧
      ∀ x (hx : x ≠ 0), ∃ h : (fun j => (G j).eval x) ≠ 0,
        f (Projectivization.mk K x hx) = Projectivization.mk K _ h := by
  obtain ⟨G,hg,hn,ha⟩ := hf
  obtain ⟨r,A,hA,h⟩ := subvariety_growth G (fun _ : Empty => 0) (fun _ => 0) hg
    (fun t => nomatch t) (fun x hx _ => hn (AlgebraicClosure K) x hx)
  exact ⟨r,A,G,hA,hg,fun x => h x (fun t => nomatch t),ha⟩

/-- If every Nth power of a variable can be reduced to a homogeneous
polynomial of lower degree, the resulting quotient algebra is finite.
Every monomial is reduced by strong induction on its total degree. -/
theorem finite_of_power_reduction {R : Type} [CommRing R] [Algebra K R]
    (π : MvPolynomial σ K →ₐ[K] R) (hs : Function.Surjective π)
    {n r : ℕ} (hr : r < n) (P : σ → MvPolynomial σ K)
    (hp : ∀ i, (P i).IsHomogeneous r) (he : ∀ i, π (X i ^ n) = π (P i)) :
    Module.Finite K R := by
  classical
  let φ := π.toLinearMap.comp (restrictDegree σ K n).subtype
  let W := LinearMap.range φ
  have reduce (l : ℕ) (e : σ →₀ ℕ) (hl : e.degree = l) (a : K) :
      π (monomial e a) ∈ W := by
    induction l using Nat.strong_induction_on generalizing e a with
    | ind l ih =>
      by_cases hall : ∀ i, e i ≤ n
      · have hb : monomial e a ∈ restrictDegree σ K n := by
          rw [mem_restrictDegree]
          intro s hs
          have hse : s = e := mem_singleton.mp (support_monomial_subset hs)
          exact hse.symm ▸ hall
        exact ⟨⟨_, hb⟩, rfl⟩
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨e', he'⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi.le)
      have hlt : r + e'.degree < l := by
        rw [he', map_add, Finsupp.degree_single] at hl
        omega
      let Q := P i * monomial e' a
      have hQ : Q.IsHomogeneous (r + e'.degree) :=
        (hp i).mul (isHomogeneous_monomial a rfl)
      rw [he', monomial_single_add, map_mul, he i, ← map_mul]
      change π Q ∈ W
      rw [Q.as_sum, map_sum]
      refine W.sum_mem fun b hb => ih _ hlt b ?_ _
      by_contra hbad
      exact (mem_support_iff.mp hb) (hQ.coeff_eq_zero hbad)
  apply Module.Finite.of_surjective φ
  intro z
  obtain ⟨p,rfl⟩ := hs z
  change π p ∈ W
  rw [p.as_sum, map_sum]
  exact W.sum_mem fun e _ => reduce _ e rfl _

/-- A locus where pure powers reduce to forms of smaller degree is finite.
The proof embeds its geometric points into the algebra homomorphisms of
the finite-dimensional algebra of polynomial functions on the locus. -/
theorem finite_locus_of_power_reduction (S : Set (σ → K))
    {n r : ℕ} (hr : r < n) (P : σ → MvPolynomial σ K)
    (hp : ∀ i, (P i).IsHomogeneous r) (he : ∀ x ∈ S, ∀ i, x i ^ n = (P i).eval x) :
    S.Finite := by
  let π : MvPolynomial σ K →ₐ[K] (S → K) :=
    AlgHom.pi (fun x : S => aeval x.val)
  have hh (i : σ) : π.rangeRestrict (X i ^ n) = π.rangeRestrict (P i) := by
    apply Subtype.ext
    funext x
    change (X i ^ n : MvPolynomial σ K).eval x.val = (P i).eval x.val
    rw [map_pow, eval_X]
    exact he _ x.property _
  have : Module.Finite K π.range :=
    finite_of_power_reduction π.rangeRestrict π.rangeRestrict_surjective hr P hp hh
  let f : S → (π.range →ₐ[K] K) :=
    fun x => (Pi.evalAlgHom K (fun _ : S => K) x).comp π.range.val
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    have h' := DFunLike.congr_fun h (π.rangeRestrict (X i))
    change (X i : MvPolynomial σ K).eval x.val = (X i : MvPolynomial σ K).eval y.val at h'
    rwa [eval_X, eval_X] at h'
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

/-- Every geometric affine fiber is finite. This only requires positive
degree and no common projective zero. -/
theorem finite_affine_fiber (hd : 0 < d) (G : σ → MvPolynomial σ K)
    (hg : ∀ j, (G j).IsHomogeneous d)
    (hn : ∀ x : σ → AlgebraicClosure K, x ≠ 0 →
      (fun j => eval₂ (algebraMap K (AlgebraicClosure K)) x (G j)) ≠ 0)
    (y : σ → AlgebraicClosure K) :
    {x : σ → AlgebraicClosure K |
      (fun j => eval₂ (algebraMap K (AlgebraicClosure K)) x (G j)) = y}.Finite := by
  obtain ⟨r,A,B,hA,_,he⟩ := subvariety_nullstellensatz G (fun _ : Empty => 0)
    (fun _ => 0) hg (fun t => nomatch t) (fun x hx _ => hn x hx)
  let φ := algebraMap K (AlgebraicClosure K)
  let P := fun i => ∑ j, C (y j) * MvPolynomial.map φ (A (i,j))
  have hp (i : σ) : (P i).IsHomogeneous r :=
    IsHomogeneous.sum _ _ _ (fun j _ => ((hA (i,j)).map φ).C_mul _)
  apply finite_locus_of_power_reduction _ (n := r+d) (by omega) P hp
  intro x hx i
  have hy : ∀ j, eval₂ φ x (G j) = y j := fun j => congrFun hx j
  have hh := congrArg (eval₂Hom φ x) (he i)
  simp only [Fintype.sum_empty, add_zero, map_sum, map_mul, map_pow, eval₂Hom_X',
    coe_eval₂Hom, hy] at hh
  rw [← hh]
  simp only [P, map_sum, map_mul, eval_C, eval_map]
  exact sum_congr rfl fun j _ => mul_comm _ _

open Height

/-- For one embedded polarized map we obtain a genuine growth certificate.
The numerical budget belongs to this presentation. A simultaneous bound
in terms of a minimized graph for a varying family is a separate question. -/
theorem subvariety_polarized [NumberField K] (Y : Set (Pt K N)) (g : Y → Y)
    (G : Fin (N+1) → MvPolynomial (Fin (N+1)) K)
    (J : τ → MvPolynomial (Fin (N+1)) K) (b : τ → ℕ)
    (hg : ∀ i, (G i).IsHomogeneous d) (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : Fin (N+1) → AlgebraicClosure K, x ≠ 0 → (∀ t, aeval x (J t) = 0) →
      (fun j => aeval x (G j)) ≠ 0)
    (hy : ∀ z : Y, ∀ t, (J t).eval z.val.rep = 0)
    (ha : ∀ z : Y, ∃ h : (fun j => (G j).eval z.val.rep) ≠ 0,
      (g z).val = Projectivization.mk K _ h) :
    ∃ B : ℝ, 0 ≤ B ∧ Nonempty (Polarized Y g d B) := by
  obtain ⟨r,A,hA,h⟩ := subvariety_growth G J b hg hj hn
  let B := Real.log (Nat.card (Fin (N+1)) ^ totalWeight K * max (mulHeightBound A) 1) /
    totalWeight K
  exact ⟨max 0 B, le_max_left _ _, ⟨⟨r,A,G,hA,fun z => h _ (hy z),ha,le_max_right _ _⟩⟩⟩

/-- The ambient map and every invariant restriction admit a growth
certificate, directly from the geometric definition of Presented. -/
theorem Presented.polarized [NumberField K] (hf : Presented d f)
    {Y : Set (Pt K N)} {g : Y → Y} (hg : ∀ z, (g z).val = f z.val) :
    ∃ B : ℝ, 0 ≤ B ∧ Nonempty (Polarized Y g d B) := by
  obtain ⟨G,hh,hn,ha⟩ := hf
  refine subvariety_polarized Y g G (fun _ : Empty => 0) (fun _ => 0)
    hh (fun t => nomatch t) (fun x hx _ => hn (AlgebraicClosure K) x hx)
    (fun _ t => nomatch t) ?_
  intro z
  obtain ⟨h,he⟩ := ha z.val.rep z.val.rep_nonzero
  rw [Projectivization.mk_rep] at he
  exact ⟨h, (hg z).trans he⟩

end
end MSPN

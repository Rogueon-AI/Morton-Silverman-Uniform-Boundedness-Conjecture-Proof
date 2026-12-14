import MSPN.PairChart
import MSPN.SparseCost

/-! # One sufficiently inexpensive pair of tensor evaluations suffices -/
namespace MSPN
open Filter Set OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k n : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

section Grid
variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] [IrreducibleSpace A]
  {M : Set X} {Z : Set A} {S : LinearSystem X (LimitField s)}

/-- The price for a tensor may be supplied by any method. Every one
of the needed grid labels is pulled back from the same dense open. -/
theorem Usable.price_column {r : S.Slot A} (use : Usable Z M r) (hdense : Dense Z)
    {Lw : ℝ} (width : 2 * (S.dim : ℝ) ≤ Lw)
    {H : ℕ → ℝ} {B : Matrix (S.Axis n) (S.Axis n) (LimitField s)} (det : B.det ≠ 0)
    (h : @Generically _ (slices (Fin n) X) (Copies n M) fun z =>
      ∀ᶠ i in limitFilter, ht (fun j => Ultrafield.rep (S.tensor B z j) i) ≤ H i) :
    @Generically _ (slices (Fin n) A) (Copies n Z) fun z =>
      ∀ᶠ E : ℝ in atTop, ∀ᶠ i in limitFilter,
        GridInput Lw (H i) E (fun t => ![Ultrafield.rep (r.value (z t)) i,1]) := by
  let _ := slices (Fin n) X
  let _ := slices (Fin n) A
  let _ : IrreducibleSpace (Fin n → A) := slice_irreducible
  let pred := fun (l : Fin n → Fin S.Count) (z : Fin n → A) =>
    ∀ᶠ i in limitFilter, ht (fun j => Ultrafield.rep (S.tensor B (r.select l z) j) i) ≤ H i
  have ok (l) : Generically (Copies n Z) (pred l) :=
    h.pull (r.select l)
      (slice_continuous _ (fun i => use.cont (S.enc.symm (l i))))
      (slice_dominant _ (fun i => use.dom (S.enc.symm (l i))))
      (fun _ hm i => use.marked _ (hm i))
  obtain ⟨O,hO,hne,hp⟩ := generic_finite (slice_dense hdense) ok
  obtain ⟨U,hU,hnu,hu⟩ := use.nz.copies hdense n
  refine ⟨O ∩ U,hO.inter hU,nonempty_preirreducible_inter hO hU hne hnu,?_⟩
  intro z hz ho
  have denom (j) : (r.data B z).denominator j ≠ 0 := by
    rw [r.data_denom]
    exact hu z hz ho.2 j
  filter_upwards [eventually_ge_atTop (r.data B z).error] with E he
  simp_rw [r.data_value B z]
  apply (r.data B z).gridInput_of_ultra S.positive width he det denom (fun _ => one_ne_zero)
  intro l
  rw [r.data_lift B z l]
  exact hp z hz ho.1 l

end Grid

private theorem compare_prices {K : Type} [Field K] [NumberField K]
    {p : Rates} {T H E : ℝ} (hn : 0 < n) (hT : 0 ≤ T) (hH : 1 ≤ H)
    (v : Fin n → Fin p.J → Fin 2 → K) (hv : ∀ i j, v i j ≠ 0)
    (lo : ∀ i, Lower p H E (v i))
    (up : ∀ j, GridInput p.L (T * H) E (fun i => v i j)) :
    ((n:ℝ) - p.factor * T) * H ≤ n * (1 + E) + p.r * (p.J * E) := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => lower_bound (hv i) (lo i))
  have h₂ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => GridInput.bound hn (mul_nonneg hT (zero_le_one.trans hH)) (up j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm
    (f := fun i j => ht (v i j))] at h₁
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  have h := h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))
  unfold Rates.factor
  linarith only [h]

theorem RatioChart.price_contradiction {U : InitialGraph C} (P : RatioChart U)
    {c : Fin U.F.P.size → LimitField s} (cheap : U.Cheap c)
    (big : Tendsto (scaleOf c) limitFilter atTop) (hn : 0 < n) {Lw : ℝ}
    (wide : ∀ b, 2 * ((P.S b).dim : ℝ) ≤ Lw) {T : ℝ} (hT : 0 ≤ T)
    (hsmall : (U.F.P.degree : ℝ) * U.F.J * Lw * T < (n : ℝ))
    (prod : ∀ side, ∃ B : Matrix ((P.S side).Axis n) ((P.S side).Axis n) (LimitField s),
      B.det ≠ 0 ∧ @Generically _ (slices (Fin n) P.X) (Copies n P.M) (fun z =>
        ∀ᶠ i in limitFilter, ht (fun j => Ultrafield.rep ((P.S side).tensor B z j) i)
          ≤ T * scaleOf c i)) : False := by
  let p : Rates := ⟨U.F.J,U.F.P.degree,Lw,2,0,0,0,1,
    le_trans (by positivity) (wide false),by norm_num,le_rfl,le_rfl,le_rfl,le_rfl⟩
  let _ := slices (Fin n) P.A
  let _ : IrreducibleSpace (Fin n → P.A) := slice_irreducible
  let x := fun (z : Fin n → P.A) (b : Fin n) (j : Fin U.F.J) => (P.slot j).value (z b)
  let property : Option (Fin U.F.J) → (Fin n → P.A) → Prop := fun j z =>
    match j with
    | none => ∀ b, Nonempty (U.F.P.Sample (x z b) U.F.G U.F.V)
    | some t => ∀ᶠ E : ℝ in atTop, ∀ᶠ i in limitFilter,
      GridInput Lw (T * scaleOf c i) E (fun b => ![Ultrafield.rep (x z b t) i,1])
  have ok : ∀ j, Generically (Copies n P.T) (property j) := by
    rintro (_|j)
    · exact P.sample.copies P.dense n
    · obtain ⟨B,det,h⟩ := prod (P.system j)
      exact (P.usable j).price_column P.dense (wide _) (H := fun i => T * scaleOf c i) det h
  obtain ⟨z,_,hz⟩ := generic_together (slice_dense P.dense) ok
  have lo (b : Fin n) := lower_sample (p := p) (Q := U.F.P) le_rfl cheap
    (x z b) ((hz none b).some)
  have hi (j : Fin U.F.J) : ∀ᶠ E : ℝ in atTop, ∀ᶠ i in limitFilter,
      GridInput Lw (T * scaleOf c i) E (fun b => ![Ultrafield.rep (x z b j) i,1]) :=
    hz (some j)
  obtain ⟨E,hlo,hhi⟩ := ((eventually_all.mpr lo).and (eventually_all.mpr hi)).exists
  have hp : 0 < (n:ℝ) - p.factor * T := sub_pos.mpr hsmall
  let bound := ((n:ℝ) * (1 + E) + p.r * (p.J * E)) / ((n:ℝ) - p.factor * T)
  obtain ⟨i,hbig,hl,hu⟩ := ((big.eventually (eventually_gt_atTop bound)).and
    ((eventually_all.mpr hlo).and (eventually_all.mpr hhi))).exists
  have h := compare_prices (p := p) hn hT (scaleOf_ge c i) (ratioLift (p := p) (x z) i)
    (fun _ _ => Function.ne_iff.mpr ⟨1,one_ne_zero⟩) hl hu
  exact (not_lt_of_ge h) ((div_lt_iff₀' hp).mp hbig)

end
end MSPN

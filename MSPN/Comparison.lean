import MSPN.GridInput
import MSPN.SingleAdjoint

/-!
A finite, arithmetic interface to the two geometric constructions.
All heights below are real functions defined using number-field places.
The existence of the geometric inputs is not assumed as an axiom.
-/
namespace MSPN
open scoped Classical
open Height Module
noncomputable section

/-- The count of ratios and the reconstruction degree are fixed before
selecting the number of copies, depth of iteration and tolerance. -/
structure Rates where
  J : ℕ
  r : ℕ
  L : ℝ
  e : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  X : ℝ
  hL : 0 ≤ L
  he : 1 < e
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hX : 1 ≤ X

def Rates.base (p : Rates) (D : ℕ) : ℝ := 10 * (D:ℝ)^5 * p.X + p.A

def Rates.cost (p : Rates) (D n m : ℕ) (ε : ℚ) : ℝ :=
  p.base D + n * (p.B / p.e^m) + (ε:ℝ) * n * p.C

def Rates.factor (p : Rates) : ℝ := (p.r:ℝ) * p.J * p.L

variable {K : Type} [Field K] [NumberField K] {D n m : ℕ} {ε : ℚ}
  {p : Rates} {H E : ℝ}

/-- Unprocessed Vojta/adjoint output at one tuple. G generates the point
field and consists of coordinate ratios. No bound on its size is required. -/
def SectionBound (p : Rates) (n m : ℕ) (ε : ℚ) (H E : ℝ)
    {ι : Type} [Finite ι] (w : ι → K) : Prop :=
  ∃ (G : Finset K) (F : IntermediateField ℚ K),
    F = IntermediateField.adjoin ℚ (G : Set K) ∧
    (∀ z ∈ G, RatioBound (p.X * H) z) ∧
    ht w ≤ Real.log (NumberField.discr F).natAbs / (finrank ℚ F : ℝ) +
      (p.A + n * (p.B / p.e^m) + (ε:ℝ)*n*p.C) * H + E

theorem section_bound {ι : Type} [Finite ι] {w : ι → K} (hd : finrank ℚ K ≤ D)
    (hH : 1 ≤ H) (h : SectionBound p n m ε H E w) :
    ht w ≤ p.cost D n m ε * H + E := by
  obtain ⟨G,F,hF,hG,hw⟩ := h
  have hdisc := normalized_point_discriminant hd G F hF
    (one_le_mul_of_one_le_of_one_le p.hX hH) hG
  unfold Rates.cost Rates.base
  linarith only [hw,hdisc]

/-- v is the list of numerator-denominator pairs in a single ratio
position across n copies. w lists the section tuples, including repetitions.
For the balanced grid b=(2a)^n, t=(2a)^(n-1). -/
def LinearUpper (p : Rates) (m : ℕ) (ε : ℚ) (H E : ℝ) (v : Fin n → Fin 2 → K) : Prop :=
  ∃ (b k t : ℕ) (w : Fin b → Fin k → K)
    (A : (Fin n → Fin 2) × (Fin b → Fin k) → K) (c : K),
    1 ≤ t ∧ (b:ℝ) ≤ p.L * t ∧ c ≠ 0 ∧
    (∀ i, w i ≠ 0) ∧ (∀ i, SectionBound p n m ε H E (w i)) ∧
    Real.log (Nat.card (Fin b → Fin k)) + ht A ≤ E ∧
    combine A w = c • ((box v) ^ t)

/-- y encodes the graph in the recovered basis. Its minimum height
property is used here. A is a fixed-size multihomogeneous expression,
expanded in a tensor of r copies of each ratio pair. -/
def Lower (p : Rates) (H E : ℝ) (v : Fin p.J → Fin 2 → K) : Prop :=
  ∃ (k : ℕ) (y : Fin k → K) (A : Fin k × (Fin p.r × Fin p.J → Fin 2) → K) (c : K),
    c ≠ 0 ∧ y ≠ 0 ∧ H - 1 ≤ ht y ∧
    Real.log (Nat.card (Fin p.r × Fin p.J → Fin 2)) + ht A ≤ E ∧
    combine A (fun t => v t.2) = c • y

theorem lower_bound {v : Fin p.J → Fin 2 → K} (hv : ∀ j, v j ≠ 0)
    (lo : Lower p H E v) :
    H - 1 ≤ E + p.r * ∑ j, ht (v j) := by
  obtain ⟨_,y,A,c,hc,_,hmin,hcost,he⟩ := lo
  exact hmin.trans ((reconstruction_bound A hv hc he).trans
    (add_le_add_left hcost _))

theorem linear_upper_bound (hd : finrank ℚ K ≤ D) (hε : 0 < ε) (hH : 1 ≤ H)
    (hE : 0 ≤ E) {v : Fin n → Fin 2 → K} (hv : ∀ i, v i ≠ 0)
    (up : LinearUpper p m ε H E v) :
    ∑ i, ht (v i) ≤ E + p.L * (p.cost D n m ε * H + E) := by
  obtain ⟨b,k,t,w,A,c,ht1,hb,hc,hw,hsec,hcost,he⟩ := up
  have h := encoded_bound A hw hc he
  rw [ht_box hv] at h
  have hsum : ∑ i, ht (w i) ≤ (b:ℝ) * (p.cost D n m ε * H + E) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => section_bound hd hH (hsec i))
  have ht1' : (1:ℝ) ≤ t := by exact_mod_cast ht1
  have hnn : 0 ≤ p.cost D n m ε * H + E := by
    have := p.hA
    have hB := p.hB
    have hC := p.hC
    have he' : 0 < p.e := zero_lt_one.trans p.he
    have hX : 0 < p.X := zero_lt_one.trans_le p.hX
    have hH' := zero_lt_one.trans_le hH
    unfold Rates.cost Rates.base
    positivity
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ht1')
  calc
    _ ≤ E + (b:ℝ) * (p.cost D n m ε * H + E) := h.trans (add_le_add hcost hsum)
    _ ≤ (t:ℝ) * E + (p.L * t) * (p.cost D n m ε * H + E) :=
      add_le_add (le_mul_of_one_le_left hE ht1') (mul_le_mul_of_nonneg_right hb hnn)
    _ = _ := by ring

/-- Raw grid data: section estimates are required only at the selected tuples. -/
def RawGrid (p : Rates) (m : ℕ) (ε : ℚ) (H E : ℝ) (v : Fin n → Fin 2 → K) : Prop :=
  ∃ g : GridData n K, 0 < g.a ∧ 2 * (g.a : ℝ) ≤ p.L ∧ g.error ≤ E ∧
    gridValue g.labels g.lift (fun _ => false) ≠ 0 ∧
    (∀ s, SectionBound p n m ε H E (g.lift (gridLabel g.labels s))) ∧
    (∀ s, v s = ![g.numerator s, g.denominator s] ∨
          v s = ![g.numerator s / g.denominator s, 1])

def Upper (p : Rates) (m : ℕ) (ε : ℚ) (H E : ℝ) (v : Fin n → Fin 2 → K) : Prop :=
  RawGrid p m ε H E v ∨ LinearUpper p m ε H E v

theorem upper_bound (hd : finrank ℚ K ≤ D) (hn : 0 < n) (hε : 0 < ε) (hH : 1 ≤ H)
    (hE : 0 ≤ E) {v : Fin n → Fin 2 → K} (hv : ∀ i, v i ≠ 0)
    (up : Upper p m ε H E v) :
    ∑ i, ht (v i) ≤ E + p.L * (p.cost D n m ε * H + E) := by
  rcases up with hg | hu
  · obtain ⟨g,ha,hL,he,h0,hsec,hr⟩ := hg
    have hnn : 0 ≤ p.cost D n m ε * H + E := by
      have := p.hA
      have hB := p.hB
      have hC := p.hC
      have he' : 0 < p.e := zero_lt_one.trans p.he
      have hX : 0 < p.X := zero_lt_one.trans_le p.hX
      have hH' := zero_lt_one.trans_le hH
      unfold Rates.cost Rates.base
      positivity
    exact GridInput.bound hn hnn
      ⟨g,ha,hL,he,h0,fun s => section_bound hd hH (hsec s),hr⟩
  · exact linear_upper_bound hd hε hH hE hv hu

/-- Both families of identities use one common configuration. -/
def Configuration (K : Type) [Field K] [NumberField K] (p : Rates)
    (n m : ℕ) (ε : ℚ) (H E : ℝ) : Prop :=
  ∃ v : Fin n → Fin p.J → Fin 2 → K, (∀ i j, v i j ≠ 0) ∧
    (∀ i, Lower p H E (v i)) ∧ (∀ j, Upper p m ε H E (fun i => v i j))

/-- Sum first over copies for the lower bounds and over ratio positions
for the upper bounds. No choice of a most expensive ratio or limsup. -/
theorem finite_comparison (hd : finrank ℚ K ≤ D) (hn : 0 < n) (hε : 0 < ε)
    (hH : 1 ≤ H) (hE : 0 ≤ E) (h : Configuration K p n m ε H E) :
    (n:ℝ) * (H-1) ≤ n * E + (p.r:ℝ) * (p.J *
      (E + p.L * (p.cost D n m ε * H + E))) := by
  obtain ⟨v,hv,lo,up⟩ := h
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => lower_bound (hv i) (lo i))
  have h₂ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => upper_bound hd hn hε hH hE (v := fun i => v i j)
      (fun i => hv i j) (up j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm
    (f := fun i j => ht (v i j))] at h₁
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁ h₂
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))

theorem divided_comparison (hd : finrank ℚ K ≤ D) (hn : 0 < n) (hε : 0 < ε)
    (hH : 1 ≤ H) (hE : 0 ≤ E) (h : Configuration K p n m ε H E) :
    H ≤ (p.factor * p.base D / n + p.factor * p.B / p.e^m +
           (ε:ℝ) * (p.factor * p.C + 1)) * H +
      (1 + E + p.r * (p.J * (E + p.L * E)) / n) := by
  have h₁ := finite_comparison hd hn hε hH hE h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 ≤ (n:ℝ) * ε * H := by
    have : 0 < H := zero_lt_one.trans_le hH
    positivity
  apply le_of_mul_le_mul_left _ hn'
  have he : 0 < p.e := zero_lt_one.trans p.he
  unfold Rates.cost at h₁
  unfold Rates.factor
  field_simp at h₁ ⊢
  nlinarith only [h₁, mul_nonneg hp (pow_nonneg he.le m)]

/-- Explicit remaining hypothesis. The representation layer must produce
the two sets of tensor identities on common samples of unbounded scale.
The error is allowed to depend on all three auxiliary choices. -/
def SuppliesConfigurations (D : ℕ) (p : Rates) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ ε : ℚ, 0 < ε →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ U : ℝ, ∃ H : ℝ, U < H ∧ 1 ≤ H ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K),
        finrank ℚ K ≤ D ∧ Configuration K p n m ε H E

theorem no_configurations (D : ℕ) (p : Rates) (h : SuppliesConfigurations D p) : False := by
  apply SingleAdjoint.contradiction_from_height_bounds
    (p.factor * p.base D) (p.factor * p.B) p.e p.he (fun _ => p.factor * p.C + 1)
  · intro n _
    have := p.hL
    have hc := p.hC
    unfold Rates.factor
    positivity
  intro n m hn hm ε hε
  obtain ⟨E,hE,hs⟩ := h n m hn hm ε hε
  refine ⟨1 + E + p.r * (p.J * (E + p.L * E)) / n, fun U => ?_⟩
  obtain ⟨H,hU,hH,K,_,_,hd,hcfg⟩ := hs U
  exact ⟨H,hU,divided_comparison hd hn hε hH hE hcfg⟩
end
end MSPN

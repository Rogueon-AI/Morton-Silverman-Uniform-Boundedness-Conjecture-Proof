import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import MSPN.Cramer
import MSPN.Presentation
import MSPN.Multiplication

/-!
# Recovering the Plücker coordinates of a graph from two systems of ratios

All choices of coordinate labels, wedge equations, pivots, and orderings
of monomials are combinatorial. We evaluate this entire calculation over
the integer polynomial ring first, with no number field specified.
-/
namespace MSPN
open Matrix Filter
open scoped Classical
noncomputable section

/-- Each input label is either a ratio or the normalizing coordinate 1.
There are q independent equations in the entries of an a-by-b array, h
free coordinates, s independent graph rows and t free graph coordinates.
A degree-R monomial in Segre coordinates is written as a word of length R.
The row and column orders place the selected pivots first. -/
structure GraphPattern (J : ℕ) where
  a : ℕ
  b : ℕ
  q : ℕ
  h : ℕ
  s : ℕ
  t : ℕ
  R : ℕ
  col : Fin a × Fin b ≃ Fin q ⊕ Fin h
  first : Fin q → Fin a
  second : Fin q → Fin a
  small : Fin q → Fin a → Option (Fin J)
  large : Fin q → Fin b → Option (Fin J)
  test : Fin s → Bool → Fin a
  target : Fin s → Bool → Fin b → Option (Fin J)
  word : Fin s ⊕ Fin t → Fin R → Fin h × Fin h

namespace GraphPattern
variable {J : ℕ} (P : GraphPattern J)
variable {K F : Type} [CommRing K] [CommRing F]

def read (x : Fin J → K) : Option (Fin J) → K
  | none => 1
  | some j => x j

@[simp] theorem map_read (f : K →+* F) (x : Fin J → K) (j : Option (Fin J)) :
    f (read x j) = read (f ∘ x) j := by cases j <;> simp [read]

/-- Coefficients of (Tᵛw)ᵣ uₗ − (Tᵛw)ₗ uᵣ for a chosen pair r,l. -/
def wedge (x : Fin J → K) : Matrix (Fin P.q) (Fin P.q ⊕ Fin P.h) K :=
  Matrix.of fun i c =>
    let k := P.col.symm c
    read x (P.large i k.2) *
      ((if k.1 = P.first i then read x (P.small i (P.second i)) else 0) -
       (if k.1 = P.second i then read x (P.small i (P.first i)) else 0))

def multipliers (x : Fin J → K) : Matrix (Fin P.q ⊕ Fin P.h) (Fin P.h) K :=
  cramerColumns (P.wedge x).toCols₁ (P.wedge x).toCols₂

/-- Apply the same list of multipliers to the large-system evaluation at
every target and read the component picked by the small-system test. -/
def point (x : Fin J → K) (j : Fin P.s) (side : Bool) (z : Fin P.h) : K :=
  ∑ k, P.multipliers x (P.col (P.test j side, k)) z * read x (P.target j side k)

/-- The evaluation rows in the degree-R Segre monomials. -/
def rows (x : Fin J → K) : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) K :=
  Matrix.of fun j c => ∏ r,
    P.point x j false (P.word c r).1 * P.point x j true (P.word c r).2

theorem map_wedge (f : K →+* F) (x : Fin J → K) :
    (P.wedge x).map f = P.wedge (f ∘ x) := by
  ext i c
  simp [wedge, apply_ite f]

theorem map_multipliers (f : K →+* F) (x : Fin J → K) :
    (P.multipliers x).map f = P.multipliers (f ∘ x) := by
  unfold multipliers
  rw [map_cramerColumns, ← P.map_wedge]
  rfl

theorem map_point (f : K →+* F) (x : Fin J → K) (j : Fin P.s) (side : Bool) (z : Fin P.h) :
    f (P.point x j side z) = P.point (f ∘ x) j side z := by
  unfold point
  rw [map_sum, ← P.map_multipliers]
  simp

theorem map_rows (f : K →+* F) (x : Fin J → K) :
    (P.rows x).map f = P.rows (f ∘ x) := by
  ext j c
  simp [rows, map_point]

abbrev Perm := Equiv.Perm (Fin P.s ⊕ Fin P.t)
def size : ℕ := Fintype.card P.Perm
def order : Fin P.size ≃ P.Perm := (Fintype.equivFin P.Perm).symm

def minors (M : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) K) (i : Fin P.size) : K :=
  (Equiv.Perm.sign (P.order i) : ℤ) * (M.submatrix id (P.order i ∘ Sum.inl)).det

theorem map_minors (f : K →+* F) (M : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) K)
    (i : Fin P.size) :
    f (P.minors M i) = P.minors (M.map f) i := by
  simp only [minors, map_mul, map_intCast, RingHom.map_det]
  rfl

/-- Integral polynomials in the original J ratios. -/
def polynomials : Fin P.size → MvPolynomial (Fin J) ℤ :=
  P.minors (P.rows MvPolynomial.X)

/-- A bound fixed before any points, fields or product sizes are chosen. -/
def degree : ℕ := Finset.univ.sup fun i => (P.polynomials i).totalDegree

theorem degree_le (i : Fin P.size) : (P.polynomials i).totalDegree ≤ P.degree :=
  Finset.le_sup (f := fun j => (P.polynomials j).totalDegree) (Finset.mem_univ i)

section Degree
open MvPolynomial

private theorem prod_degree {I : Type} [Fintype I] {r : ℕ}
    {v : I → MvPolynomial (Fin J) ℤ} (h : ∀ i, (v i).totalDegree ≤ r) :
    (∏ i, v i).totalDegree ≤ Fintype.card I * r := by
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem det_degree {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin J) ℤ))
    (h : ∀ i j, (M i j).totalDegree ≤ r) : M.det.totalDegree ≤ n * r := by
  rw [det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have hp := prod_degree (v := fun i => M (σ i) i) (fun i => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hp

private theorem read_degree (i : Option (Fin J)) :
    (read (X : Fin J → MvPolynomial (Fin J) ℤ) i).totalDegree ≤ 1 := by
  cases i <;> simp [read]

theorem wedge_degree (i : Fin P.q) (c : Fin P.q ⊕ Fin P.h) :
    (P.wedge (X : Fin J → MvPolynomial (Fin J) ℤ) i c).totalDegree ≤ 2 := by
  dsimp only [wedge, of_apply]
  apply (totalDegree_mul _ _).trans
  change _ ≤ (1:ℕ) + 1
  refine Nat.add_le_add (read_degree _) ((totalDegree_sub _ _).trans ?_)
  apply max_le <;> split <;> first | exact read_degree _ | simp

theorem multipliers_degree (k : Fin P.q ⊕ Fin P.h) (j : Fin P.h) :
    (P.multipliers (X : Fin J → MvPolynomial (Fin J) ℤ) k j).totalDegree ≤ P.q * 2 := by
  let M := P.wedge (X : Fin J → MvPolynomial (Fin J) ℤ)
  unfold multipliers
  rcases cramerColumns_minor M.toCols₁ M.toCols₂ k j with hz | ⟨e,he⟩
  · rw [hz]; simp
  have hh := det_degree (M.submatrix id e) (fun i l => P.wedge_degree i (e l))
  rw [fromCols_toCols] at he
  rcases he with h | h
  · rw [h]; exact hh
  · rw [h, totalDegree_neg]; exact hh

theorem point_degree (j : Fin P.s) (side : Bool) (z : Fin P.h) :
    (P.point (X : Fin J → MvPolynomial (Fin J) ℤ) j side z).totalDegree ≤ P.q * 2 + 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (P.multipliers_degree _ _) (read_degree _))

theorem rows_degree (j : Fin P.s) (c : Fin P.s ⊕ Fin P.t) :
    (P.rows (X : Fin J → MvPolynomial (Fin J) ℤ) j c).totalDegree ≤
      P.R * ((P.q * 2 + 1) + (P.q * 2 + 1)) := by
  dsimp only [rows, of_apply]
  let x := (X : Fin J → MvPolynomial (Fin J) ℤ)
  have hp := prod_degree (v := fun r => P.point x j false (P.word c r).1 *
    P.point x j true (P.word c r).2) (fun r =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (P.point_degree _ _ _) (P.point_degree _ _ _)))
  simpa only [Fintype.card_fin] using hp

/-- An explicit degree bound from two degree-one coordinates per wedge
coefficient, q rows in the first pivot, and s rows in the second. -/
theorem degree_bound : P.degree ≤ 2 * P.R * P.s * (2 * P.q + 1) := by
  unfold degree
  apply Finset.sup_le
  intro i _
  let M := P.rows (X : Fin J → MvPolynomial (Fin J) ℤ)
  have hh := det_degree (M.submatrix id (P.order i ∘ Sum.inl)) (fun j l =>
    P.rows_degree j (P.order i (.inl l)))
  refine LE.le.trans ?_ (show P.s * (P.R * ((P.q * 2 + 1) + (P.q * 2 + 1))) ≤
    2 * P.R * P.s * (2 * P.q + 1) by exact le_of_eq (by ring))
  change ((Equiv.Perm.sign (P.order i) : ℤ) *
    (M.submatrix id (P.order i ∘ Sum.inl)).det).totalDegree ≤ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign (P.order i)) with hs | hs <;> simpa [hs] using hh

end Degree

section Field
variable {L : Type} [Field L]

theorem chartValue_eq (x : Fin J → L) :
    chartValue P.polynomials x = P.minors (P.rows x) := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom L) x
  have hf : f ∘ MvPolynomial.X = x := by funext i; simp [f]
  funext i
  change f (P.minors (P.rows MvPolynomial.X) i) = _
  rw [map_minors, map_rows, hf]

theorem chartValue_ne_zero (x : Fin J → L) (hs : (P.rows x).toCols₁.det ≠ 0) :
    chartValue P.polynomials x ≠ 0 := by
  rw [chartValue_eq]
  intro he
  have h := congrFun he (P.order.symm 1)
  simp only [minors, Equiv.apply_symm_apply, map_one, Units.val_one, Int.cast_one,
    one_mul, Pi.zero_apply] at h
  exact hs h

/-- Maximal minors of an ordered kernel basis, with all orderings retained. -/
def plucker (M : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) L)
    (b : Module.Basis (Fin P.t) L (LinearMap.ker M.mulVecLin))
    (i : Fin P.size) : L :=
  (Matrix.of fun k l : Fin P.t => (b l).val (P.order i (.inr k))).det

/-- The vector of maximal minors of a genuine basis of the equation kernel
agrees with our fixed polynomial coordinates up to one nonzero scalar. -/
theorem chartValue_plucker (x : Fin J → L) (hs : (P.rows x).toCols₁.det ≠ 0) :
    ∃ (b : Module.Basis (Fin P.t) L (LinearMap.ker (P.rows x).mulVecLin))
      (c : L), c ≠ 0 ∧ P.plucker (P.rows x) b = c • chartValue P.polynomials x := by
  rw [chartValue_eq]
  generalize P.rows x = M at *
  rw [← fromCols_toCols M]
  refine ⟨cramerBasis _ _ hs, ?_⟩
  obtain ⟨c,hc,h⟩ := cramerBasis_plucker M.toCols₁ M.toCols₂ hs
  exact ⟨c,hc,funext fun i => h (P.order i)⟩

end Field

/-- The two stages use the same contraction of one array column. -/
def contract (v : (Fin P.q ⊕ Fin P.h) → K) (l : Fin P.a) (w : Fin P.b → K) : K :=
  ∑ k, v (P.col (l,k)) * w k

theorem wedge_action (x : Fin J → K) (v : (Fin P.q ⊕ Fin P.h) → K) (i : Fin P.q) :
    (P.wedge x *ᵥ v) i =
      P.contract v (P.first i) (fun k => read x (P.large i k)) *
        read x (P.small i (P.second i)) -
      P.contract v (P.second i) (fun k => read x (P.large i k)) *
        read x (P.small i (P.first i)) := by
  rw [mulVec, dotProduct, ← Equiv.sum_comp P.col, Fintype.sum_prod_type_right]
  simp only [wedge, of_apply, Equiv.symm_apply_apply, mul_sub, sub_mul,
    mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_sub_distrib, contract,
    Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_comm, mul_assoc]

section Sections

variable {L X : Type} [Field L] {U W V : Submodule L (X → L)}
  (u : Module.Basis (Fin P.a) L U) (w : Module.Basis (Fin P.b) L W)

/-- Read the entries of a linear map in pivot/free order. -/
def coeffs : (U →ₗ[L] W) ≃ₗ[L] (Fin P.q ⊕ Fin P.h → L) :=
  (LinearMap.toMatrix u w).trans {
    toFun := fun M c => M (P.col.symm c).2 (P.col.symm c).1
    invFun := fun v => Matrix.of fun i j => v (P.col (j,i))
    left_inv := by intro M; ext; simp
    right_inv := by intro v; funext c; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem contract_eval (T : U →ₗ[L] W) (l : Fin P.a) (y : X)
    (z : Fin P.b → L) (c : L) (hz : ∀ k, z k = c * (w k).val y) :
    P.contract (P.coeffs u w T) l z = c * (T (u l)).val y := by
  have hs := congrArg (fun s : W => s.val y) (w.sum_repr (T (u l)))
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul] at hs
  rw [← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : P.coeffs u w T (P.col (l,k)) = w.repr (T (u l)) k := by
    change LinearMap.toMatrix u w T (P.col.symm (P.col (l,k))).2
      (P.col.symm (P.col (l,k))).1 = _
    rw [Equiv.symm_apply_apply, LinearMap.toMatrix_apply]
  rw [he, hz, mul_left_comm]

theorem wedge_vanishes (x : Fin J → L)
    (hy : ∀ i, ∃ (y : X) (a b : L),
      (∀ k, read x (P.small i k) = a * (u k).val y) ∧
      (∀ k, read x (P.large i k) = b * (w k).val y))
    (T : U →ₗ[L] W) (hT : T ∈ LinearMap.ker (wedgeRows U W)) :
    P.wedge x *ᵥ P.coeffs u w T = 0 := by
  funext i
  obtain ⟨y,a,b,ha,hb⟩ := hy i
  rw [P.wedge_action, P.contract_eval u w T _ y _ b hb, P.contract_eval u w T _ y _ b hb,
    ha, ha, Pi.zero_apply, sub_eq_zero, mul_mul_mul_comm, mul_mul_mul_comm b _ a,
    (mem_wedge_kernel U W T).mp hT y]

/-- A nonzero q-row pivot and the dimension h of the multiplier space
force the selected wedge equations to recover the full multiplier kernel.
No assumption of injectivity of the adjoint maps is used. -/
theorem kernel_eq (x : Fin J → L)
    (hy : ∀ i, ∃ (y : X) (a b : L),
      (∀ k, read x (P.small i k) = a * (u k).val y) ∧
      (∀ k, read x (P.large i k) = b * (w k).val y))
    (hq : (P.wedge x).toCols₁.det ≠ 0)
    (hU : GeneratesAtPoints U) (hV : MultiplierExtension U W V)
    (hdim : Module.finrank L V = P.h) :
    (LinearMap.ker (wedgeRows U W)).map (P.coeffs u w).toLinearMap =
      LinearMap.ker (P.wedge x).mulVecLin := by
  have hrow : Module.finrank L (LinearMap.ker (P.wedge x).mulVecLin) = P.h := by
    generalize P.wedge x = M at *
    rw [← fromCols_toCols M, ← (cramerEquiv M.toCols₁ M.toCols₂ hq).finrank_eq]
    simp
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨T,hT,rfl⟩
    exact P.wedge_vanishes u w x hy T hT
  · rw [hrow, ← ((P.coeffs u w).submoduleMap (LinearMap.ker (wedgeRows U W))).finrank_eq,
      ← (multiplicationEquiv hU hV).finrank_eq, hdim]

/-- The same basis recovers every point in every graph row. Scalars may
vary with the point and come entirely from the two choices of lifts. -/
theorem recovered_points (x : Fin J → L)
    (hy : ∀ i, ∃ (y : X) (a b : L),
      (∀ k, read x (P.small i k) = a * (u k).val y) ∧
      (∀ k, read x (P.large i k) = b * (w k).val y))
    (hq : (P.wedge x).toCols₁.det ≠ 0)
    (hU : GeneratesAtPoints U) (hV : MultiplierExtension U W V)
    (hdim : Module.finrank L V = P.h)
    (hg : GeneratesAtPoints V) :
    ∃ e : Module.Basis (Fin P.h) L V, ∀ (j : Fin P.s) (side : Bool)
      (y : X) (c : L), c ≠ 0 → (u (P.test j side)).val y ≠ 0 →
      (∀ k, read x (P.target j side k) = c * (w k).val y) →
      P.point x j side ≠ 0 ∧
      P.point x j side = (c * (u (P.test j side)).val y) • (fun i => (e i).val y) := by
  have he := P.kernel_eq u w x hy hq hU hV hdim
  rw [← fromCols_toCols (P.wedge x)] at he
  let H := (P.coeffs u w).ofSubmodules _ _ he
  let B := (cramerBasis (P.wedge x).toCols₁ (P.wedge x).toCols₂ hq).map H.symm
  have hB (i : Fin P.h) : P.coeffs u w (B i).val = (P.multipliers x).col i := by
    change (H (B i)).val = _
    unfold B
    rw [Module.Basis.map_apply, H.apply_symm_apply, cramerBasis_apply]
    rfl
  obtain ⟨e,he⟩ := recovered_basis_coordinates hU hV hg B
  refine ⟨e, ?_⟩
  intro j side y c hc ht hw
  obtain ⟨hnz,hc',he'⟩ := he y _ ht c hc
  have hp : P.point x j side = (fun i => c * ((B i).val (u (P.test j side))).val y) := by
    funext i
    rw [← P.contract_eval u w (B i).val _ y (fun k => read x (P.target j side k)) c hw, hB]
    rfl
  rw [hp, he']
  exact ⟨smul_ne_zero hc' hnz, rfl⟩

end Sections

section Graph
variable {L X : Type} [Field L] {V : Submodule L (X → L)}

/-- Evaluation of the monomials on the graph in the chosen basis e.
The relation G can be restricted to the locus where the evaluations exist. -/
def evaluations (G : Set (X × X)) (e : Module.Basis (Fin P.h) L V) :
    Matrix G (Fin P.s ⊕ Fin P.t) L :=
  Matrix.of fun y c => ∏ r, (e (P.word c r).1).val y.val.1 * (e (P.word c r).2).val y.val.2

def equations (G : Set (X × X)) (e : Module.Basis (Fin P.h) L V) :
    Submodule L (Fin P.s ⊕ Fin P.t → L) :=
  LinearMap.ker (P.evaluations G e).mulVecLin

def coordinates (E : Submodule L (Fin P.s ⊕ Fin P.t → L))
    (B : Module.Basis (Fin P.t) L E) (i : Fin P.size) : L :=
  (Matrix.of fun k l : Fin P.t => (B l).val (P.order i (.inr k))).det

/-- One specialization of the two section spaces. The hypotheses only
reference the section values, the two pivots, and the dimensions. -/
structure Sample (x : Fin J → L) (G : Set (X × X)) (V : Submodule L (X → L)) where
  U : Submodule L (X → L)
  W : Submodule L (X → L)
  u : Module.Basis (Fin P.a) L U
  w : Module.Basis (Fin P.b) L W
  base : GeneratesAtPoints U
  generated : GeneratesAtPoints V
  extension : MultiplierExtension U W V
  dim : Module.finrank L V = P.h
  data : ∀ i, ∃ (y : X) (a b : L),
      (∀ k, read x (P.small i k) = a * (u k).val y) ∧
      (∀ k, read x (P.large i k) = b * (w k).val y)
  pivot : (P.wedge x).toCols₁.det ≠ 0
  pairs : Fin P.s → Bool → X
  graph : ∀ j, (pairs j false, pairs j true) ∈ G
  values : ∀ j side, ∃ c : L, c ≠ 0 ∧ (u (P.test j side)).val (pairs j side) ≠ 0 ∧
      ∀ k, read x (P.target j side k) = c * (w k).val (pairs j side)
  rowPivot : (P.rows x).toCols₁.det ≠ 0

/-- Independent lifts on the two sides of a graph pair scale the entire
Segre row by one factor. -/
theorem rows_recovered {x : Fin J → L} {G : Set (X × X)} (S : P.Sample x G V) :
    ∃ e : Module.Basis (Fin P.h) L V, ∀ j, ∃ c : L, c ≠ 0 ∧
      ∀ l, P.rows x j l = c * P.evaluations G e ⟨_,S.graph j⟩ l := by
  obtain ⟨e,he⟩ := P.recovered_points S.u S.w x S.data S.pivot S.base
    S.extension S.dim S.generated
  refine ⟨e, fun j => ?_⟩
  have hp (side : Bool) : ∃ c : L, c ≠ 0 ∧
      P.point x j side = c • (fun i => (e i).val (S.pairs j side)) := by
    obtain ⟨c,hc,ht,hw⟩ := S.values j side
    exact ⟨_, mul_ne_zero hc ht, (he j side _ c hc ht hw).2⟩
  obtain ⟨a,ha,h₀⟩ := hp false
  obtain ⟨b,hb,h₁⟩ := hp true
  refine ⟨(a*b)^P.R, pow_ne_zero _ (mul_ne_zero ha hb), ?_⟩
  intro l
  simp only [rows, of_apply, h₀, h₁, Pi.smul_apply, smul_eq_mul, evaluations]
  have hi : (a * b)^P.R = ∏ _ : Fin P.R, a * b := by simp
  rw [hi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _

/-- It suffices to exhibit t independent global equations in each basis.
Equality of the sampled kernel with the full equation space is a consequence. -/
theorem equations_eq {x : Fin J → L} {G : Set (X × X)} (S : P.Sample x G V)
    (hd : ∀ e : Module.Basis (Fin P.h) L V, P.t ≤ Module.finrank L (P.equations G e)) :
    ∃ e : Module.Basis (Fin P.h) L V, P.equations G e = LinearMap.ker (P.rows x).mulVecLin := by
  obtain ⟨e,he⟩ := P.rows_recovered S
  refine ⟨e, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · intro z hz
    change P.evaluations G e *ᵥ z = 0 at hz
    change P.rows x *ᵥ z = 0
    funext j
    obtain ⟨c,_,hc⟩ := he j
    have hh := congrFun hz ⟨_, S.graph j⟩
    simp only [mulVec, dotProduct, Pi.zero_apply] at hh ⊢
    simp only [hc, mul_assoc, ← Finset.mul_sum, hh, mul_zero]
  · have hs := S.rowPivot
    generalize P.rows x = M at hs ⊢
    rw [← fromCols_toCols M, ← (cramerEquiv M.toCols₁ M.toCols₂ hs).finrank_eq]
    simpa using hd e

/-- One nonzero scalar relates the universal polynomial list to all the
maximal minors of a single basis of the graph equations. -/
theorem recover_graph {x : Fin J → L} {G : Set (X × X)} (S : P.Sample x G V)
    (hd : ∀ e : Module.Basis (Fin P.h) L V, P.t ≤ Module.finrank L (P.equations G e)) :
    ∃ (e : Module.Basis (Fin P.h) L V) (B : Module.Basis (Fin P.t) L (P.equations G e))
      (c : L), c ≠ 0 ∧ P.coordinates (P.equations G e) B = c • chartValue P.polynomials x := by
  obtain ⟨e,he⟩ := P.equations_eq S hd
  refine ⟨e,?_⟩
  rw [he]
  exact P.chartValue_plucker x S.rowPivot

/-- The scale is bounded by the height of the graph equations in every
basis. In the proposed application this follows by height minimization. -/
def Realizes [NumberField L] (H : ℝ) (x : Fin J → L) : Prop :=
  ∃ (Y : Type) (G : Set (Y × Y)) (V : Submodule L (Y → L)),
    Nonempty (P.Sample x G V) ∧
    (∀ e : Module.Basis (Fin P.h) L V, P.t ≤ Module.finrank L (P.equations G e)) ∧
    ∀ (e : Module.Basis (Fin P.h) L V) B, H - 1 ≤ ht (P.coordinates (P.equations G e) B)

theorem chart_of_realizes [NumberField L] {x : Fin J → L} {H : ℝ} (hr : P.Realizes H x) :
    chartValue P.polynomials x ≠ 0 ∧ H - 1 ≤ ht (chartValue P.polynomials x) := by
  obtain ⟨Y,G,V,⟨S⟩,hd,hmin⟩ := hr
  obtain ⟨e,B,c,hc,h⟩ := P.recover_graph S hd
  refine ⟨P.chartValue_ne_zero x S.rowPivot, ?_⟩
  simpa only [h, ht_rescale _ hc] using hmin e B

end Graph

section Orbit

/-- Coordinates of a fixed list of s graph pairs in one original basis. -/
abbrev Pairs (L : Type) := Fin P.s → Bool → Fin P.h → L

/-- Apply one simultaneous linear transformation to the two sides of
all pairs, then take the maximal minors of their degree-R graph rows. -/
def orbitRows (D : P.Pairs K) (M : Matrix (Fin P.h) (Fin P.h) K) :
    Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) K :=
  Matrix.of fun j l => ∏ r, (M *ᵥ D j false) (P.word l r).1 * (M *ᵥ D j true) (P.word l r).2

def orbitCode (D : P.Pairs K) (M : Matrix (Fin P.h) (Fin P.h) K) : Fin P.size → K :=
  P.minors (P.orbitRows D M)

def admissible (D : P.Pairs K) (M : Matrix (Fin P.h) (Fin P.h) K) : Prop :=
  M.det ≠ 0 ∧ P.orbitCode D M ≠ 0

theorem map_orbitCode (D : P.Pairs K) (M : Matrix (Fin P.h) (Fin P.h) K)
    (φ : K →+* F) (i : Fin P.size) :
    φ (P.orbitCode D M i) =
      P.orbitCode (fun j b k => φ (D j b k)) (M.map φ) i := by
  unfold orbitCode
  rw [P.map_minors]
  have he : (P.orbitRows D M).map φ =
      P.orbitRows (fun j b k => φ (D j b k)) (M.map φ) := by
    ext j c
    simp [orbitRows, mulVec, dotProduct]
  rw [he]

theorem orbit_minimum {L : Type} [Field L] [NumberField L] (D : P.Pairs L)
    (hne : ∃ M, P.admissible D M) :
    ∃ M, P.admissible D M ∧ ∀ N, P.admissible D N → ht (P.orbitCode D M) ≤ ht (P.orbitCode D N) := by
  let A := { M // P.admissible D M }
  let g : A → Projectivization L (Fin P.size → L) :=
    fun M => Projectivization.mk L _ M.property.2
  have hn : (Set.range g).Nonempty := by
    obtain ⟨M,hM⟩ := hne
    exact ⟨_,Set.mem_range_self (f := g) ⟨M,hM⟩⟩
  let _ := projective_northcott_of_scalar (K := L) (Fin P.size)
  obtain ⟨_,⟨M,rfl⟩,hm⟩ := Northcott.exists_min_image
    Projectivization.logHeight (Set.range g) hn
  refine ⟨M.val, M.property, fun N hN => ?_⟩
  have h := hm _ (Set.mem_range_self (f := g) ⟨N,hN⟩)
  simp only [g, Projectivization.logHeight_mk] at h
  exact div_le_div_of_nonneg_right h (weight_pos L).le

/-- Any other full set of graph rows annihilating the same equations
gives proportional minors. The selected pivot need only work for A. -/
theorem minors_proportional {L : Type} [Field L]
    (A B : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) L)
    (hp : A.toCols₁.det ≠ 0)
    (hk : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    (hne : P.minors B ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ P.minors B = c • P.minors A := by
  let C := cramerColumns A.toCols₁ A.toCols₂
  have hC : A * C = 0 := by
    have h := fromCols_mul_cramerColumns A.toCols₁ A.toCols₂
    rw [fromCols_toCols] at h
    exact h
  have hB : B * C = 0 := by
    ext i j
    have hv : C.col j ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← col_mul_eq_mulVec_col, hC]
      rfl
    exact congrFun (show B *ᵥ C.col j = 0 from hk hv) i
  let D := B.toCols₁ * A.toCols₁.adjugate
  have hD : D * A = A.toCols₁.det • B := by
    have h1 : D * A.toCols₁ = A.toCols₁.det • B.toCols₁ := by
      unfold D
      rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    have h2 : D * A.toCols₂ = A.toCols₁.det • B.toCols₂ := by
      unfold C cramerColumns at hB
      rw [← fromCols_toCols B, fromCols_mul_fromRows, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.mul_one, ← Matrix.mul_assoc, neg_add_eq_zero] at hB
      exact hB
    calc
      D * A = fromCols (D * A.toCols₁) (D * A.toCols₂) := by
        rw [← mul_fromCols, fromCols_toCols]
      _ = _ := by rw [h1,h2]; ext i (j|j) <;> rfl
  let T := A.toCols₁.det⁻¹ • D
  have ht : T * A = B := by unfold T; rw [Matrix.smul_mul,hD,inv_smul_smul₀ hp]
  have h : P.minors B = T.det • P.minors A := by
    rw [← ht]
    funext k
    have htm : (T * A).submatrix id (P.order k ∘ Sum.inl) =
        T * A.submatrix id (P.order k ∘ Sum.inl) := rfl
    simp only [minors, htm, det_mul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
  exact ⟨T.det, fun hz => hne (by rw [h,hz,zero_smul]), h⟩

end Orbit

section Anchors

variable {L X : Type} [Field L] {G : Set (X × X)} {V : Submodule L (X → L)}
  (T : Fin P.s → G) (e₀ e : Module.Basis (Fin P.h) L V)

/-- A fixed list of marked graph pairs expressed in the original basis. -/
def anchors : P.Pairs L := fun j side k =>
  (e₀ k).val (if side then (T j).val.2 else (T j).val.1)

theorem change_basis_det : (e₀.toMatrix e)ᵀ.det ≠ 0 := by
  rw [det_transpose]
  have h := congrArg Matrix.det (e₀.toMatrix_mul_toMatrix_flip e)
  rw [det_mul, det_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- Changing the embedding applies exactly the simultaneous matrix action. -/
theorem orbitRows_anchors :
    P.orbitRows (P.anchors T e₀) (e₀.toMatrix e)ᵀ = (P.evaluations G e).submatrix T id := by
  have ht (j : Fin P.s) (side : Bool) (k : Fin P.h) :
      ((e₀.toMatrix e)ᵀ *ᵥ P.anchors T e₀ j side) k =
        (e k).val (if side then (T j).val.2 else (T j).val.1) := by
    let y := if side then (T j).val.2 else (T j).val.1
    have h := congrArg (fun s : V => s.val y) (e₀.sum_toMatrix_smul_self e k)
    simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct, transpose_apply, anchors, y] using h
  ext j l
  simp [orbitRows, ht, evaluations]

theorem anchor_admissible (h : P.minors ((P.evaluations G e).submatrix T id) ≠ 0) :
    P.admissible (P.anchors T e₀) (e₀.toMatrix e)ᵀ := by
  refine ⟨P.change_basis_det e₀ e,?_⟩
  rw [orbitCode, orbitRows_anchors]
  exact h

/-- Identify a recovered chart with the orbit of the one fixed set of
graph pairs T. The pairs used for reconstruction may be completely different. -/
theorem chartValue_orbit
    (hT : ∀ b : Module.Basis (Fin P.h) L V,
      P.minors ((P.evaluations G b).submatrix T id) ≠ 0)
    {x : Fin J → L} (S : P.Sample x G V)
    (hd : ∀ b : Module.Basis (Fin P.h) L V, P.t ≤ Module.finrank L (P.equations G b)) :
    ∃ M, P.admissible (P.anchors T e₀) M ∧
      ∃ c : L, c ≠ 0 ∧ P.orbitCode (P.anchors T e₀) M = c • chartValue P.polynomials x := by
  obtain ⟨b,hb⟩ := P.equations_eq S hd
  refine ⟨_,P.anchor_admissible T e₀ b (hT b), ?_⟩
  have hk : LinearMap.ker (P.rows x).mulVecLin ≤
      LinearMap.ker ((P.evaluations G b).submatrix T id).mulVecLin := by
    rw [← hb]
    intro v hv
    change P.evaluations G b *ᵥ v = 0 at hv
    exact funext fun i => congrFun hv (T i)
  obtain ⟨c,hc,h⟩ := P.minors_proportional _ _ S.rowPivot hk (hT b)
  refine ⟨c,hc,?_⟩
  rw [orbitCode, orbitRows_anchors, chartValue_eq, h]

/-- A degree-R word is present up to permutation of its factors. Listing
the ordinary monomial basis in any order suffices. -/
def Complete : Prop :=
  ∀ α : Fin P.R → Fin P.h × Fin P.h, ∃ l, ∃ σ : Equiv.Perm (Fin P.R), P.word l = α ∘ σ

/-- Each degree-R graph column in one basis is a linear combination of
the degree-R graph columns in any other basis. -/
theorem evaluations_span (full : P.Complete) :
    Submodule.span L (Set.range ((P.evaluations G e).submatrix T id).col) ≤
      Submodule.span L (Set.range ((P.evaluations G e₀).submatrix T id).col) := by
  let A := (P.evaluations G e).submatrix T id
  let B := (P.evaluations G e₀).submatrix T id
  let M := (e₀.toMatrix e)ᵀ
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  let coeff (r : Fin P.R) (k : Fin P.h × Fin P.h) := M (P.word l r).1 k.1 * M (P.word l r).2 k.2
  let term (α : Fin P.R → Fin P.h × Fin P.h) (j : Fin P.s) :=
    ∏ r, (e₀ (α r).1).val (T j).val.1 * (e₀ (α r).2).val (T j).val.2
  have expansion : A.col l = ∑ α, (∏ r, coeff r (α r)) • term α := by
    funext j
    change (P.evaluations G e).submatrix T id j l = _
    rw [← P.orbitRows_anchors T e₀ e]
    simp only [orbitRows, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, term]
    let φ (r : Fin P.R) (k : Fin P.h × Fin P.h) :=
      coeff r k * ((e₀ k.1).val (T j).val.1 * (e₀ k.2).val (T j).val.2)
    refine Eq.trans (b := ∏ r, ∑ k, φ r k) ?_ ?_
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [mulVec, dotProduct, Finset.sum_mul_sum, anchors, Bool.false_eq_true,
        ite_false, ite_true, φ, coeff, M]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        mul_mul_mul_comm _ _ _ _
    · rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib
  change A.col l ∈ Submodule.span L (Set.range B.col)
  rw [expansion]
  apply Submodule.sum_mem
  intro α _
  apply Submodule.smul_mem
  obtain ⟨k,σ,hσ⟩ := full α
  apply Submodule.subset_span
  refine ⟨k, ?_⟩
  funext j
  change (∏ r, (e₀ (P.word k r).1).val (T j).val.1 *
    (e₀ (P.word k r).2).val (T j).val.2) = term α j
  rw [hσ]
  exact Equiv.prod_comp σ (fun r => (e₀ (α r).1).val (T j).val.1 *
    (e₀ (α r).2).val (T j).val.2)

theorem minors_ne_of_span (A : Matrix (Fin P.s) (Fin P.s ⊕ Fin P.t) L)
    (hs : Submodule.span L (Set.range A.col) = ⊤) : P.minors A ≠ 0 := by
  obtain ⟨v,hv,_,hi⟩ := show ∃ v : Fin P.s → Fin P.s → L,
      (∀ i, v i ∈ Set.range A.col) ∧
      Submodule.span L (Set.range v) = ⊤ ∧ LinearIndependent L v from by
    have h := Submodule.exists_fun_fin_finrank_span_eq L (Set.range A.col)
    have hh : Module.finrank L (Submodule.span L (Set.range A.col)) = P.s := by
      rw [hs, finrank_top]
      simp
    rw [hh,hs] at h
    exact h
  choose f hf using hv
  have hinj : Function.Injective f := by
    intro i j h
    apply hi.injective
    rw [← hf, ← hf, h]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl f Sum.inl_injective hinj
  have hh : (A.submatrix id (σ ∘ Sum.inl)).col = v := by
    funext j
    change A.col (σ (Sum.inl j)) = v j
    rw [hσ, hf]
  have hd : (A.submatrix id (σ ∘ Sum.inl)).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff, hh]
    exact hi
  intro hz
  have hh' := congrFun hz (P.order.symm σ)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [minors, h, hd] at hh'

theorem anchors_all_bases (full : P.Complete)
    (hs : Submodule.span L (Set.range ((P.evaluations G e₀).submatrix T id).col) = ⊤) :
    P.minors ((P.evaluations G e).submatrix T id) ≠ 0 := by
  apply P.minors_ne_of_span
  exact top_unique (hs ▸ P.evaluations_span T e e₀ full)

end Anchors

section Ultra
open OAI.NumberTheory.Vojta.Geometry

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] {u : Ultrafilter ι}
  {x : Fin J → Ultrafield u F} {z : ∀ i, Fin J → F i}

/-- Take representatives coordinatewise. Only equality on a large set
will be used, so no compatibility of representative choices is assumed. -/
def realized (v : Fin P.size → Ultrafield u F) (i : ι) : Fin P.size → F i :=
  fun j => Ultrafield.rep (v j) i

def ultraPairs (u : Ultrafilter ι) (d : ∀ i, P.Pairs (F i)) : P.Pairs (Ultrafield u F) :=
  fun j b k => Ultrafield.mk fun i => d i j b k

def ultraMatrix (u : Ultrafilter ι) (m : ∀ i, Matrix (Fin P.h) (Fin P.h) (F i)) :
    Matrix (Fin P.h) (Fin P.h) (Ultrafield u F) :=
  Matrix.of fun a b => Ultrafield.mk fun i => m i a b

theorem orbitCode_ultra (d : ∀ i, P.Pairs (F i))
    (m : ∀ i, Matrix (Fin P.h) (Fin P.h) (F i)) (k : Fin P.size) :
    Ultrafield.mk (u := u) (fun i => P.orbitCode (d i) (m i) k) =
      P.orbitCode (P.ultraPairs u d) (P.ultraMatrix u m) k := by
  let M := Matrix.of fun a b i => m i a b
  let D : P.Pairs (∀ i, F i) := fun j b k i => d i j b k
  have h : P.orbitCode D M k = fun i => P.orbitCode (d i) (m i) k :=
    funext fun i => P.map_orbitCode D M (Pi.evalRingHom F i) k
  rw [← h, map_orbitCode]
  rfl

theorem det_ultra (m : ∀ i, Matrix (Fin P.h) (Fin P.h) (F i)) :
    Ultrafield.mk (u := u) (fun i => (m i).det) = (P.ultraMatrix u m).det := by
  let M := Matrix.of fun a b i => m i a b
  have h : M.det = fun i => (m i).det := funext fun i => (Pi.evalRingHom F i).map_det M
  rw [← h, RingHom.map_det]
  rfl

theorem admissible_ultra (d : ∀ i, P.Pairs (F i))
    (m : ∀ i, Matrix (Fin P.h) (Fin P.h) (F i)) :
    P.admissible (P.ultraPairs u d) (P.ultraMatrix u m) ↔ ∀ᶠ i in u, P.admissible (d i) (m i) := by
  unfold admissible
  rw [← P.det_ultra, Ultrafield.mk_ne_zero, eventually_and]
  apply and_congr_right
  intro _
  constructor
  · intro hn
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
    rw [← P.orbitCode_ultra] at hk
    exact (Ultrafield.mk_ne_zero.mp hk).mono fun i hi => Function.ne_iff.mpr ⟨k,hi⟩
  · intro he h
    have hz : ∀ᶠ i in u, ∀ k, P.orbitCode (d i) (m i) k = 0 := by
      apply eventually_all.mpr
      intro k
      apply Ultrafield.mk_eq_zero.mp
      rw [P.orbitCode_ultra, h]
      rfl
    obtain ⟨i,hi,hi'⟩ := (he.and hz).exists
    exact hi (funext hi')

theorem orbitCode_specializes (u : Ultrafilter ι) (d : ∀ i, P.Pairs (F i))
    (m : ∀ i, Matrix (Fin P.h) (Fin P.h) (F i)) :
    ∀ᶠ i in u, P.realized (P.orbitCode (P.ultraPairs u d) (P.ultraMatrix u m)) i =
      P.orbitCode (d i) (m i) := by
  have h : ∀ᶠ i in u, ∀ k, Ultrafield.rep
      (P.orbitCode (P.ultraPairs u d) (P.ultraMatrix u m) k) i =
      P.orbitCode (d i) (m i) k := by
    apply eventually_all.mpr
    intro k
    rw [← P.orbitCode_ultra]
    exact Ultrafield.eventually_rep_mk _ _
  exact h.mono fun i hi => funext hi

/-- A minimizing simultaneous change of basis over the ultrafield. Each
competitor gives an inequality on a large set, sufficient for every
subsequent finite argument. -/
theorem orbit_minimum_ultra [∀ i, NumberField (F i)] (D : P.Pairs (Ultrafield u F))
    (hne : ∃ M, P.admissible D M) :
    ∃ M, P.admissible D M ∧ ∀ N, P.admissible D N →
      ∀ᶠ i in u, ht (P.realized (P.orbitCode D M) i) ≤ ht (P.realized (P.orbitCode D N) i) := by
  let d : ∀ i, P.Pairs (F i) := fun i j b k => Ultrafield.rep (D j b k) i
  have hd : P.ultraPairs u d = D := by funext j b k; exact Ultrafield.mk_rep _
  have liftM : ∀ M, ∃ m, P.ultraMatrix (F := F) u m = M := by
    intro M
    refine ⟨fun i => Matrix.of fun a b => Ultrafield.rep (M a b) i, ?_⟩
    ext a b
    exact Ultrafield.mk_rep _
  rw [← hd] at hne ⊢
  obtain ⟨N,hN⟩ := hne
  obtain ⟨n,rfl⟩ := liftM N
  have ho := (P.admissible_ultra (u := u) d n).mp hN
  have H (i : ι) : ∃ M, P.admissible (d i) (n i) →
      P.admissible (d i) M ∧ ∀ B, P.admissible (d i) B →
        ht (P.orbitCode (d i) M) ≤ ht (P.orbitCode (d i) B) := by
    by_cases hi : P.admissible (d i) (n i)
    · obtain ⟨M,hm⟩ := P.orbit_minimum (d i) ⟨n i,hi⟩
      exact ⟨M,fun _ => hm⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose m hm using H
  refine ⟨P.ultraMatrix u m, (P.admissible_ultra d m).mpr
    (ho.mono fun i hi => (hm i hi).1), ?_⟩
  intro B hB
  obtain ⟨b,rfl⟩ := liftM B
  filter_upwards [ho, (P.admissible_ultra d b).mp hB, P.orbitCode_specializes u d m,
    P.orbitCode_specializes u d b] with i hi hb he he'
  rw [he,he']
  exact (hm i hi).2 _ hb

/-- Evaluation and the varying-field ultraproduct commute for the
entire graph code. There is no field map to an individual factor. -/
theorem chartValue_ultra (hz : ∀ j, Ultrafield.mk (fun i => z i j) = x j)
    (k : Fin P.size) :
    Ultrafield.mk (u := u) (fun i => chartValue P.polynomials (z i) k) =
      chartValue P.polynomials x k := by
  let v : Fin J → ∀ i, F i := fun j i => z i j
  let f := Ultrafield.mk (u := u) (F := F)
  let A := P.minors (P.rows v) k
  have hp (i : ι) : A i = chartValue P.polynomials (z i) k := by
    rw [chartValue_eq]
    change Pi.evalRingHom F i (P.minors (P.rows v) k) = _
    rw [map_minors, map_rows]
    rfl
  have hf : f ∘ v = x := funext hz
  rw [← funext hp, chartValue_eq]
  change f (P.minors (P.rows v) k) = _
  rw [map_minors, map_rows, hf]

variable {X : Type} {G : Set (X × X)} {V : Submodule (Ultrafield u F) (X → Ultrafield u F)}

/-- It is enough to identify the two systems of sections once over the
ultrafield. The same multiplier basis and graph basis specialize in every
coordinate with a single projective scalar on a common large set. -/
theorem recover_graph_ultra (hz : ∀ j, Ultrafield.mk (fun i => z i j) = x j)
    (S : P.Sample x G V)
    (hd : ∀ e : Module.Basis (Fin P.h) (Ultrafield u F) V,
      P.t ≤ Module.finrank (Ultrafield u F) (P.equations G e)) :
    ∃ (e : Module.Basis (Fin P.h) (Ultrafield u F) V)
      (B : Module.Basis (Fin P.t) (Ultrafield u F) (P.equations G e)),
      ∀ᶠ i in u, chartValue P.polynomials (z i) ≠ 0 ∧
        ∃ c : F i, c ≠ 0 ∧
          (fun k => Ultrafield.rep (P.coordinates (P.equations G e) B k) i) =
            c • chartValue P.polynomials (z i) := by
  obtain ⟨e,B,c,hc,he⟩ := P.recover_graph S hd
  refine ⟨e,B,?_⟩
  have hc' : ∀ᶠ i in u, Ultrafield.rep c i ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rw [Ultrafield.mk_rep]; exact hc)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (P.chartValue_ne_zero x S.rowPivot)
  have hn : ∀ᶠ i in u, chartValue P.polynomials (z i) k ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rw [P.chartValue_ultra hz]; exact hk)
  have hall : ∀ᶠ i in u, ∀ j, Ultrafield.rep (P.coordinates (P.equations G e) B j) i =
      Ultrafield.rep c i * chartValue P.polynomials (z i) j := by
    apply eventually_all.mpr
    intro j
    apply Ultrafield.mk_eq_mk.mp
    change Ultrafield.mk (Ultrafield.rep _) =
      Ultrafield.mk (u := u) (Ultrafield.rep c * fun i => chartValue P.polynomials (z i) j)
    rw [Ultrafield.mk_rep, map_mul, Ultrafield.mk_rep, P.chartValue_ultra hz, he]
    rfl
  filter_upwards [hn,hc',hall] with i hi hci hei
  exact ⟨Function.ne_iff.mpr ⟨k,hi⟩, _, hci, funext hei⟩

/-- Lower estimate at almost all indices, with the only height input
being graph minimality for fixed changes of bases over the ultrafield. -/
theorem lower_of_ultra [∀ i, NumberField (F i)] (p : Rates)
    (Q : GraphPattern p.J) (hr : Q.degree ≤ p.r)
    (H : ι → ℝ) {x : Fin p.J → Ultrafield u F} {z : ∀ i, Fin p.J → F i}
    (hz : ∀ j, Ultrafield.mk (fun i => z i j) = x j) (S : Q.Sample x G V)
    (hd : ∀ e : Module.Basis (Fin Q.h) (Ultrafield u F) V,
      Q.t ≤ Module.finrank (Ultrafield u F) (Q.equations G e))
    (hmin : ∀ (e : Module.Basis (Fin Q.h) (Ultrafield u F) V) B,
      ∀ᶠ i in u, H i - 1 ≤ ht (fun k => Ultrafield.rep (Q.coordinates (Q.equations G e) B k) i)) :
    ∀ᶠ E : ℝ in atTop, ∀ᶠ i in u, Lower p (H i) E (fun j => ![z i j,1]) := by
  obtain ⟨e,B,h⟩ := Q.recover_graph_ultra hz S hd
  filter_upwards [lower_of_chart (p := p) Q.polynomials
    (fun i => (Q.degree_le i).trans hr)] with E hE
  filter_upwards [h, hmin e B] with i hi hmi
  obtain ⟨hn,c,hc,hc'⟩ := hi
  rw [hc', ht_rescale _ hc] at hmi
  exact hE _ (z i) _ hn hmi

/-- The rest of the construction can take H to be the height of this
one graph code plus one. Minimality, nonvanishing and chart reconstruction
are all proved here, uniformly over the later choices of samples. -/
theorem minimizing_scale [∀ i, NumberField (F i)]
    (T : Fin P.s → G) (e₀ : Module.Basis (Fin P.h) (Ultrafield u F) V)
    (hT : ∀ b : Module.Basis (Fin P.h) (Ultrafield u F) V,
      P.minors ((P.evaluations G b).submatrix T id) ≠ 0)
    (hd : ∀ b : Module.Basis (Fin P.h) (Ultrafield u F) V,
      P.t ≤ Module.finrank (Ultrafield u F) (P.equations G b)) :
    ∃ M, P.admissible (P.anchors T e₀) M ∧
      ∀ (x : Fin J → Ultrafield u F) (z : ∀ i, Fin J → F i),
        (∀ j, Ultrafield.mk (fun i => z i j) = x j) → P.Sample x G V →
        ∀ᶠ i in u, chartValue P.polynomials (z i) ≠ 0 ∧
          ht (P.realized (P.orbitCode (P.anchors T e₀) M) i) ≤ ht (chartValue P.polynomials (z i)) := by
  let D := P.anchors T e₀
  obtain ⟨M,hm,hmin⟩ := P.orbit_minimum_ultra D ⟨_,P.anchor_admissible T e₀ e₀ (hT e₀)⟩
  refine ⟨M,hm,?_⟩
  intro x z hz S
  obtain ⟨N,hN,c,hc,he⟩ := P.chartValue_orbit T e₀ hT S hd
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (P.chartValue_ne_zero x S.rowPivot)
  have hn : ∀ᶠ i in u, chartValue P.polynomials (z i) k ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rw [P.chartValue_ultra hz]; exact hk)
  have hc' : ∀ᶠ i in u, Ultrafield.rep c i ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rw [Ultrafield.mk_rep]; exact hc)
  have hall : ∀ᶠ i in u, ∀ j, Ultrafield.rep (P.orbitCode D N j) i =
      Ultrafield.rep c i * chartValue P.polynomials (z i) j := by
    apply eventually_all.mpr
    intro j
    apply Ultrafield.mk_eq_mk.mp
    change Ultrafield.mk (Ultrafield.rep _) =
      Ultrafield.mk (u := u) (Ultrafield.rep c * fun i => chartValue P.polynomials (z i) j)
    rw [Ultrafield.mk_rep, map_mul, Ultrafield.mk_rep, P.chartValue_ultra hz]
    exact congrFun he j
  filter_upwards [hn,hc',hall,hmin N hN] with i hi hci hei hmi
  have hh : P.realized (P.orbitCode D N) i =
      Ultrafield.rep c i • chartValue P.polynomials (z i) := funext hei
  rw [hh,ht_rescale _ hci] at hmi
  exact ⟨Function.ne_iff.mpr ⟨k,hi⟩, hmi⟩

/-- Construct the scale once from s spanning graph pairs in a single
basis, then prove the row inequality for every later sample. -/
theorem minimizing_lower [∀ i, NumberField (F i)] (p : Rates)
    (Q : GraphPattern p.J) (hr : Q.degree ≤ p.r) (full : Q.Complete)
    (T : Fin Q.s → G) (e₀ : Module.Basis (Fin Q.h) (Ultrafield u F) V)
    (hs : Submodule.span (Ultrafield u F)
      (Set.range ((Q.evaluations G e₀).submatrix T id).col) = ⊤)
    (hd : ∀ b : Module.Basis (Fin Q.h) (Ultrafield u F) V,
      Q.t ≤ Module.finrank (Ultrafield u F) (Q.equations G b)) :
    ∃ M, Q.admissible (Q.anchors T e₀) M ∧
      let H := fun i => 1 + ht (Q.realized (Q.orbitCode (Q.anchors T e₀) M) i)
      ∀ᶠ E : ℝ in atTop, ∀ (x : Fin p.J → Ultrafield u F) (z : ∀ i, Fin p.J → F i),
        (∀ j, Ultrafield.mk (fun i => z i j) = x j) → Q.Sample x G V →
        ∀ᶠ i in u, Lower p (H i) E (fun j => ![z i j,1]) := by
  obtain ⟨M,hM,h⟩ := Q.minimizing_scale T e₀
    (fun e => Q.anchors_all_bases T e₀ e full hs) hd
  refine ⟨M,hM,?_⟩
  dsimp only
  filter_upwards [lower_of_chart (p := p) Q.polynomials
    (fun i => (Q.degree_le i).trans hr)] with E hE
  intro x z hz S
  filter_upwards [h x z hz S] with i hi
  exact hE _ (z i) _ hi.1 (by rw [add_sub_cancel_left]; exact hi.2)

end Ultra
end GraphPattern

namespace Model
variable {N d D : ℕ} {s : ∀ i, Large N d D i} (M : Model s)

/-- Input for the row bound expressed directly on graph samples.
The height comparison tests bases of the actual equation kernel, rather
than requiring an integer polynomial list or a bound for its coefficients. -/
def HasGraph (P : GraphPattern M.p.J) : Prop :=
  P.degree ≤ M.p.r ∧
  ∀ n, 0 < n → Generically (M.marks n) (fun z =>
    ∀ᶠ i in atTop, ∀ b, ∃ x : Fin M.p.J → (s (M.sub i)).K,
      M.val n z i b = (fun j => ![x j, 1]) ∧
      (P.rows x).toCols₁.det ≠ 0 ∧
      ∀ B, M.H i - 1 ≤ ht (P.plucker (P.rows x) B))

theorem hasChart_of_graph (P : GraphPattern M.p.J) (h : M.HasGraph P) : M.HasChart := by
  refine ⟨P.size, P.polynomials, fun i => (P.degree_le i).trans h.1, ?_⟩
  intro n hn
  obtain ⟨U,hu,hn',hok⟩ := h.2 n hn
  refine ⟨U,hu,hn',?_⟩
  intro z hz hzu
  filter_upwards [hok z hz hzu] with i hi
  intro b
  obtain ⟨x,hx,hs,hmin⟩ := hi b
  obtain ⟨B,c,hc,hB⟩ := P.chartValue_plucker x hs
  refine ⟨x,hx,P.chartValue_ne_zero x hs,?_⟩
  simpa only [hB, ht_rescale _ hc] using hmin B

/-- Each sample supplies sections of the two systems, two nonzero pivots,
and a graph height minimum. No polynomial chart is given as input. -/
def HasSectionSamples (P : GraphPattern M.p.J) : Prop :=
  P.degree ≤ M.p.r ∧
  ∀ n, 0 < n → Generically (M.marks n) (fun z =>
    ∀ᶠ i in atTop, ∀ b, ∃ x : Fin M.p.J → (s (M.sub i)).K,
      M.val n z i b = (fun j => ![x j, 1]) ∧ P.Realizes (M.H i) x)

theorem hasChart_of_sections (P : GraphPattern M.p.J) (h : M.HasSectionSamples P) :
    M.HasChart := by
  refine ⟨P.size, P.polynomials, fun i => (P.degree_le i).trans h.1, ?_⟩
  intro n hn
  obtain ⟨U,hu,hn',hok⟩ := h.2 n hn
  refine ⟨U,hu,hn',?_⟩
  intro z hz hzu
  filter_upwards [hok z hz hzu] with i hi
  intro b
  obtain ⟨x,hx,hR⟩ := hi b
  exact ⟨x,hx,P.chart_of_realizes hR⟩

end Model

theorem uniform_of_sections_and_grids {N d D : ℕ}
    (construct : ∀ s : ∀ i, Large N d D i, ∃ (M : Model s) (B : Lift M)
      (P : GraphPattern M.p.J), M.HasSectionSamples P ∧ (B.Controlled → M.HasGrids)) :
    Uniform N d D := by
  apply uniform_of_charts_and_grids
  intro s
  obtain ⟨M,B,P,h,hg⟩ := construct s
  exact ⟨M,B,M.hasChart_of_sections P h,hg⟩
end
end MSPN

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# One pivot determinant for the whole kernel basis

Section 13. Split the columns of a system into pivot columns A and free
columns B. The basis vectors below all use the same denominator det A.
The identities before division hold over any commutative ring, so one can
compute the matrix over the integer polynomial ring and then specialize.
-/

namespace MSPN
open Matrix
noncomputable section

variable {m n R : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
  [CommRing R] (A : Matrix m m R) (B : Matrix m n R)

/-- Columns of Cramer solutions with the common determinant cleared. -/
def cramerColumns : Matrix (m ⊕ n) n R :=
  fromRows (-(A.adjugate * B)) (A.det • (1 : Matrix n n R))

/-- Each pivot entry is a negative replacement minor. -/
theorem cramerColumns_pivot (i : m) (j : n) :
    cramerColumns A B (.inl i) j = -(A.updateCol i (B.col j)).det := by
  change -((A.adjugate *ᵥ B.col j) i) = _
  rw [← cramer_eq_adjugate_mulVec, cramer_apply]

/-- The free-coordinate block is the same pivot determinant times the identity. -/
theorem cramerColumns_free (i j : n) :
    cramerColumns A B (.inr i) j = if i = j then A.det else 0 := by
  simp [cramerColumns, Matrix.one_apply]

/-- A fixed selection of the input columns expresses each nonzero entry as
a signed maximal minor of the full row matrix. No row is omitted. -/
theorem cramerColumns_minor (k : m ⊕ n) (j : n) :
    cramerColumns A B k j = 0 ∨ ∃ e : m ↪ m ⊕ n,
      cramerColumns A B k j = ((fromCols A B).submatrix id e).det ∨
      cramerColumns A B k j = -((fromCols A B).submatrix id e).det := by
  cases k with
  | inl i =>
    let f : m → m ⊕ n := fun l => if l = i then .inr j else .inl l
    have hf : Function.Injective f := by
      intro u v he
      by_cases hu : u = i <;> by_cases hv : v = i
      · exact hu.trans hv.symm
      · simp [f, hu, hv] at he
      · simp [f, hu, hv] at he
      · simpa [f, hu, hv] using he
    refine .inr ⟨⟨f, hf⟩, .inr ?_⟩
    have hM : A.updateCol i (B.col j) = (fromCols A B).submatrix id f := by
      ext u v
      by_cases hv : v = i <;> simp [f, hv]
    rw [cramerColumns_pivot, hM]
    rfl
  | inr i =>
    by_cases hi : i = j
    · refine .inr ⟨⟨Sum.inl, Sum.inl_injective⟩, .inl ?_⟩
      rw [cramerColumns_free, ite_eq_left hi]
      rfl
    · exact .inl (by rw [cramerColumns_free, ite_eq_right hi])

/-- Clearing the determinant commutes with every change of coefficient ring,
even when the pivot degenerates at the new point. -/
theorem map_cramerColumns {S : Type*} [CommRing S] (f : R →+* S) :
    (cramerColumns A B).map f = cramerColumns (A.map f) (B.map f) := by
  ext (i | i) j
  · rw [map_apply, cramerColumns_pivot, cramerColumns_pivot, map_neg, RingHom.map_det,
      RingHom.mapMatrix_apply, map_updateCol]
    rfl
  · simp [cramerColumns_free, apply_ite f, ← RingHom.mapMatrix_apply, RingHom.map_det]

/-- Changing the equations by row operations multiplies the *whole*
collection of basis entries by a single determinant. -/
theorem cramerColumns_row_change (P : Matrix m m R) :
    cramerColumns (P * A) (P * B) = P.det • cramerColumns A B := by
  ext (i | i) j
  · rw [Matrix.smul_apply, cramerColumns_pivot, cramerColumns_pivot,
      col_mul_eq_mulVec_col, ← Matrix.mul_updateCol, det_mul, smul_eq_mul, mul_neg]
  · by_cases hij : i = j <;> simp [cramerColumns_free, hij, det_mul]

variable [Fintype n]

theorem fromCols_mul_cramerColumns :
    fromCols A B * cramerColumns A B = 0 := by
  rw [cramerColumns, fromCols_mul_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, neg_add_cancel]

/-- Add arbitrary rows D to the equations. Their determinant on the kernel
basis is obtained from the determinant of the enlarged square system. -/
theorem det_mul_cramerColumns (D : Matrix n (m ⊕ n) R) :
    A.det * (D * cramerColumns A B).det =
      (fromRows (fromCols A B) D).det * A.det ^ Fintype.card n := by
  let E := fromRows (1 : Matrix m m R) (0 : Matrix n m R)
  have hE : fromCols A B * E = A := by
    rw [show E = fromRows (1 : Matrix m m R) (0 : Matrix n m R) from rfl,
      fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hdet : (fromCols E (cramerColumns A B)).det = A.det ^ Fintype.card n := by
    unfold E cramerColumns
    rw [fromCols_fromRows_eq_fromBlocks, det_fromBlocks_zero₂₁,
      det_one, one_mul, det_smul, det_one, mul_one]
  have hh := det_mul (fromRows (fromCols A B) D) (fromCols E (cramerColumns A B))
  rw [fromRows_mul_fromCols, hE, fromCols_mul_cramerColumns, det_fromBlocks_zero₁₂,
    hdet] at hh
  exact hh

/-- Complementary minors, with the common factors retained. For a
nonzero pivot the two Plücker vectors differ by one nonzero scalar,
independent of the choice of ordered complementary columns. -/
theorem cramerColumns_complementary_minor (e : Equiv.Perm (m ⊕ n)) :
    A.det * ((cramerColumns A B).submatrix (e ∘ Sum.inr) id).det =
      (Equiv.Perm.sign e : ℤ) *
        ((fromCols A B).submatrix id (e ∘ Sum.inl)).det * A.det ^ Fintype.card n := by
  let D := (1 : Matrix (m ⊕ n) (m ⊕ n) R).submatrix (e ∘ Sum.inr) id
  let M := fromRows (fromCols A B) D
  have hD : D * cramerColumns A B = (cramerColumns A B).submatrix (e ∘ Sum.inr) id :=
    one_submatrix_mul (e ∘ Sum.inr) (Equiv.refl _) _
  have hM : M.submatrix id e =
      fromBlocks ((fromCols A B).submatrix id (e ∘ Sum.inl))
        ((fromCols A B).submatrix id (e ∘ Sum.inr)) 0 1 := by
    ext (i | i) (j | j) <;> simp [M, D, Matrix.one_apply]
  have hdet := det_permute' e.symm (M.submatrix id e)
  rw [submatrix_submatrix, Function.id_comp, Equiv.self_comp_symm, submatrix_id_id,
    hM, det_fromBlocks_zero₂₁, det_one, mul_one, Equiv.Perm.sign_symm] at hdet
  rw [← hD, det_mul_cramerColumns]
  exact congrArg (fun x => x * A.det ^ Fintype.card n) hdet

theorem cramerColumns_mulVec_free (y : n → R) :
    ((cramerColumns A B *ᵥ y) ∘ Sum.inr) = A.det • y := by
  rw [cramerColumns, fromRows_mulVec, smul_mulVec, one_mulVec]
  rfl

/-- On a kernel vector, taking the free coordinates and multiplying back
recovers the entire vector scaled by the pivot determinant. -/
theorem cramerColumns_mulVec_kernel {v : m ⊕ n → R} (h : fromCols A B *ᵥ v = 0) :
    cramerColumns A B *ᵥ (v ∘ Sum.inr) = A.det • v := by
  rw [fromCols_mulVec] at h
  have hh := congrArg (fun x => A.adjugate *ᵥ x) h
  rw [mulVec_add, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    mulVec_mulVec, mulVec_zero] at hh
  rw [cramerColumns, fromRows_mulVec, neg_mulVec, smul_mulVec, one_mulVec,
    ← eq_neg_of_add_eq_zero_left hh]
  funext i
  cases i <;> rfl

/-- The cleared solutions map freely chosen coefficient vectors into the kernel. -/
def cramerParam : (n → R) →ₗ[R] LinearMap.ker (fromCols A B).mulVecLin :=
  (cramerColumns A B).mulVecLin.codRestrict _ (by
    intro y
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply,
      mulVec_mulVec, fromCols_mul_cramerColumns, zero_mulVec])

section Field

variable {K : Type*} [Field K] (A : Matrix m m K) (B : Matrix m n K) (hA : A.det ≠ 0)

/-- The inverse reads the free coordinates and divides by the common pivot. -/
def cramerEquiv (hA : A.det ≠ 0) :
    (n → K) ≃ₗ[K] LinearMap.ker (fromCols A B).mulVecLin where
  __ := cramerParam A B
  invFun v := A.det⁻¹ • (v.val ∘ Sum.inr)
  left_inv y := by
    change A.det⁻¹ • ((cramerColumns A B *ᵥ y) ∘ Sum.inr) = y
    rw [cramerColumns_mulVec_free, inv_smul_smul₀ hA]
  right_inv v := by
    apply Subtype.ext
    change cramerColumns A B *ᵥ (A.det⁻¹ • (v.val ∘ Sum.inr)) = v.val
    rw [mulVec_smul, cramerColumns_mulVec_kernel A B v.property, inv_smul_smul₀ hA]

/-- A single ordered kernel basis, with one column for each free coordinate. -/
def cramerBasis (hA : A.det ≠ 0) : Module.Basis n K (LinearMap.ker (fromCols A B).mulVecLin) :=
  (Pi.basisFun K n).map (cramerEquiv A B hA)

theorem cramerBasis_apply (j : n) :
    (cramerBasis A B hA j).val = (cramerColumns A B).col j := by
  rw [cramerBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  exact mulVec_single_one _ _

/-- All maximal minors of the kernel basis represent the projective point
given by signed complementary minors of the original rows. -/
theorem cramerBasis_plucker :
    ∃ c : K, c ≠ 0 ∧ ∀ e : Equiv.Perm (m ⊕ n),
      (Matrix.of fun i j : n => (cramerBasis A B hA j).val (e (.inr i))).det =
        c * ((Equiv.Perm.sign e : ℤ) * ((fromCols A B).submatrix id (e ∘ Sum.inl)).det) := by
  refine ⟨A.det ^ Fintype.card n / A.det, div_ne_zero (pow_ne_zero _ hA) hA, ?_⟩
  intro e
  simp only [cramerBasis_apply]
  change ((cramerColumns A B).submatrix (e ∘ Sum.inr) id).det = _
  rw [div_mul_eq_mul_div, eq_div_iff hA, mul_comm _ A.det, cramerColumns_complementary_minor,
    mul_comm _ (A.det ^ Fintype.card n)]

include hA in
/-- Transfer the same ordered solutions back to an abstract subspace V.
For example V can be the kernel of the wedge equations, with u listing
the matrix entries in the chosen order of pivot and free coordinates. -/
theorem exists_cramerBasis_of_coordinates {E : Type*} [AddCommGroup E] [Module K E]
    (V : Submodule K E) (u : E ≃ₗ[K] (m ⊕ n → K))
    (h : ∀ v, v ∈ V ↔ fromCols A B *ᵥ u v = 0) :
    ∃ b : Module.Basis n K V, ∀ j, u (b j).val = (cramerColumns A B).col j := by
  have hm : V.map u.toLinearMap = LinearMap.ker (fromCols A B).mulVecLin := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (h v).mp hv
    · intro hy
      refine ⟨u.symm y, (h _).mpr ?_, u.apply_symm_apply y⟩
      rw [u.apply_symm_apply]
      exact hy
  let e := u.ofSubmodules V _ hm
  refine ⟨(cramerBasis A B hA).map e.symm, fun j => ?_⟩
  rw [Module.Basis.map_apply]
  change (e (e.symm (cramerBasis A B hA j))).val = _
  rw [e.apply_symm_apply, cramerBasis_apply]

end Field

section Polynomials

variable {σ : Type*}

/-- In a determinant with polynomial entries, the degree of each row
contributes once. This also allows different degrees in different rows. -/
theorem det_homogeneous_of_rows (M : Matrix m m (MvPolynomial σ R)) (d : m → ℕ)
    (h : ∀ i j, (M i j).IsHomogeneous (d i)) :
    M.det.IsHomogeneous (∑ i, d i) := by
  rw [← det_transpose, det_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro π _
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i => Mᵀ (π i) i) d (fun i _ => h i (π i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · simpa [hs] using hp
  · simpa [hs] using hp.neg

omit [Fintype n] in
/-- The entire cleared kernel basis has a common homogeneous degree. -/
theorem cramerColumns_homogeneous (A : Matrix m m (MvPolynomial σ R))
    (B : Matrix m n (MvPolynomial σ R)) (d : m → ℕ)
    (h : ∀ i j, ((fromCols A B) i j).IsHomogeneous (d i)) (k : m ⊕ n) (j : n) :
    (cramerColumns A B k j).IsHomogeneous (∑ i, d i) := by
  rcases cramerColumns_minor A B k j with hz | ⟨e, he⟩
  · rw [hz]
    exact MvPolynomial.isHomogeneous_zero σ R _
  have hm := det_homogeneous_of_rows ((fromCols A B).submatrix id e) d
    (fun i l => h i (e l))
  rcases he with he | he
  · exact he.symm ▸ hm
  · exact he.symm ▸ hm.neg

/-- Universal integer polynomials in the entries of the original row matrix. -/
def cramerPolynomials (m n : Type*) [Fintype m] [DecidableEq m] [DecidableEq n] :
    Matrix (m ⊕ n) n (MvPolynomial (m × (m ⊕ n)) ℤ) :=
  let M := Matrix.mvPolynomialX m (m ⊕ n) ℤ
  cramerColumns M.toCols₁ M.toCols₂

omit [Fintype n] in
theorem cramerPolynomials_homogeneous (k : m ⊕ n) (j : n) :
    (cramerPolynomials m n k j).IsHomogeneous (Fintype.card m) := by
  let M := Matrix.mvPolynomialX m (m ⊕ n) ℤ
  have h : ∀ i l, ((fromCols M.toCols₁ M.toCols₂) i l).IsHomogeneous 1 := by
    rw [fromCols_toCols]
    exact fun i l => MvPolynomial.isHomogeneous_X ℤ (i, l)
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using!
    cramerColumns_homogeneous M.toCols₁ M.toCols₂ (fun _ => 1) h k j

omit [Fintype n] in
theorem eval_cramerPolynomials :
    (cramerPolynomials m n).map (MvPolynomial.eval₂ (Int.castRingHom R)
      (fun z : m × (m ⊕ n) => fromCols A B z.1 z.2)) = cramerColumns A B := by
  let M := Matrix.mvPolynomialX m (m ⊕ n) ℤ
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun z : m × (m ⊕ n) => fromCols A B z.1 z.2)
  change (cramerColumns M.toCols₁ M.toCols₂).map ev = _
  rw [map_cramerColumns]
  have h : M.map ev = fromCols A B := Matrix.mvPolynomialX_map_eval₂ _ _
  change cramerColumns (M.map ev).toCols₁ (M.map ev).toCols₂ = _
  rw [h, toCols₁_fromCols, toCols₂_fromCols]

/-- Evaluating these fixed polynomials produces the entries of a basis as
soon as the prescribed pivot minor is nonzero. -/
theorem cramerBasis_entry {K : Type*} [Field K] (A : Matrix m m K) (B : Matrix m n K)
    (hA : A.det ≠ 0) (j : n) (k : m ⊕ n) :
    (cramerBasis A B hA j).val k =
      MvPolynomial.eval₂ (Int.castRingHom K) (fun z : m × (m ⊕ n) => fromCols A B z.1 z.2)
        (cramerPolynomials m n k j) := by
  rw [cramerBasis_apply, ← eval_cramerPolynomials A B]
  rfl

end Polynomials

end
end MSPN

import MSPN.GridHeight
import MSPN.Arithmetic

/-! A concrete grid witness for the upper height estimate of §11. -/

namespace MSPN
open Height
noncomputable section

/-- Data for a single ratio position on all `n` copies. The finite label
set is enumerated by `Fin b`. Its size is independent of the matrix size. -/
structure GridData (n : ℕ) (K : Type) where
  a : ℕ
  b : ℕ
  x : Fin n → Fin a → Fin b
  z : Fin n → Fin b
  star : Fin n → Fin b
  i : Fin n → Fin a
  l : Fin n → Fin a
  columns : Fin n → Fin b → Fin a → K
  C : Matrix (Fin n → Fin a) (Fin n → Fin a) K
  scale : (Fin n → Fin b) → K

variable {n : ℕ} {K : Type} [Field K]

namespace GridData
variable (g : GridData n K)

def labels (s : Fin n) : Bool → Bool × Fin g.a → Fin g.b :=
  pairLabel (g.x s) (g.z s) (g.star s) (g.i s) (g.l s)

def lift (c : Fin n → Fin g.b) (r : Fin n → Fin g.a) : K :=
  g.scale c * ∑ k : Fin n → Fin g.a, g.C r k * ∏ s, g.columns s (c s) (k s)

def D (s : Fin n) := replacementDet (g.columns s) (g.x s)

def numerator (s : Fin n) : K := g.D s (g.i s) (g.z s) * g.D s (g.l s) (g.star s)

def denominator (s : Fin n) : K := g.D s (g.l s) (g.z s) * g.D s (g.i s) (g.star s)

def error : ℝ :=
  (2 : ℝ)^n * Real.log (Nat.factorial (g.a ^ n)) / (2 * g.a)^(n-1)

end GridData

variable [NumberField K]

/-- The section tuples of the grid have height at most H. The constants
L and E cover the linear coefficient and factorial term respectively.
Each pair can use homogeneous coordinates or an affine normalization. -/
def GridInput (L H E : ℝ) (v : Fin n → Fin 2 → K) : Prop :=
  ∃ g : GridData n K, 0 < g.a ∧ 2 * (g.a : ℝ) ≤ L ∧ g.error ≤ E ∧
    gridValue g.labels g.lift (fun _ => false) ≠ 0 ∧
    (∀ p, ht (g.lift (gridLabel g.labels p)) ≤ H) ∧
    (∀ s, v s = ![g.numerator s, g.denominator s] ∨
          v s = ![g.numerator s / g.denominator s, 1])

theorem GridInput.bound {L H E : ℝ} {v : Fin n → Fin 2 → K}
    (hn : 0 < n) (hH : 0 ≤ H) (h : GridInput L H E v) :
    (∑ i, ht (v i)) ≤ E + L * H := by
  obtain ⟨g, ha, hL, hE, h₀, hw, hv⟩ := h
  have hgrid : (∑ s, logHeight₁ (g.numerator s / g.denominator s) /
      (totalWeight K : ℝ)) ≤ 2 * (g.a : ℝ) * H + g.error :=
    grid_height_bound hn ha g.x g.z g.star g.i g.l g.columns g.C g.scale H h₀ hw
  have hp (s : Fin n) :
      ht (v s) = logHeight₁ (g.numerator s / g.denominator s) / (totalWeight K : ℝ) := by
    unfold ht
    rcases hv s with hpair | hratio
    · rw [hpair, logHeight₁_div_eq_logHeight]
    · rw [hratio, logHeight₁_eq_logHeight]
  simp_rw [hp]
  rw [add_comm E]
  exact hgrid.trans (add_le_add (mul_le_mul_of_nonneg_right hL hH) hE)

end
end MSPN

import MSPN.BasicLift

namespace MSPN
open MvPolynomial Projectivization

/-- Presentation with a degree cutoff, before descent to the graph field. -/
structure RawForms {K : Type} [Field K] {q : ℕ} (W : Set (Pt K q))
    (g : Pt K q → Pt K q) (d R : ℕ) where
  t : ℕ
  b : Fin t → ℕ
  P : Fin (q+1) → MvPolynomial (Fin (q+1)) K
  J : Fin t → MvPolynomial (Fin (q+1)) K
  hP : ∀ i, (P i).IsHomogeneous d
  hJ : ∀ j, (J j).IsHomogeneous (b j)
  hb : ∀ j, b j ≤ R
  hn : ∀ x : Fin (q+1) → AlgebraicClosure K, x ≠ 0 →
    (∀ j, aeval x (J j) = 0) → (fun i => aeval x (P i)) ≠ 0
  he : ∀ x (hx : x ≠ 0), mk K x hx ∈ W ↔ ∀ j, eval x (J j) = 0
  ha : ∀ x (hx : x ≠ 0), mk K x hx ∈ W →
    ∃ h : (fun j => eval x (P j)) ≠ 0, g (mk K x hx) = mk K _ h
  hm : Set.MapsTo g W W

end MSPN

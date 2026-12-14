import MSPN.HomogeneousScale
import MSPN.NullForms
import MSPN.ProjectiveTopology

/-! Finite fibers for positive-degree endomorphisms on projective points.
We rescale in an algebraic closure to prescribe the value of the affine lift,
and prove that any such rescaled lifts distinguish the original points. -/
namespace MSPN
open MvPolynomial Set Projectivization
variable {K L : Type} [Field K] [Field L] {N d : ℕ}

theorem eq_of_scaled_reps (φ : K →+* L) {x y : Pt K N} {a b : L} (ha : a ≠ 0)
    (he : a • (φ ∘ x.rep) = b • (φ ∘ y.rep)) : x = y := by
  have eq (i : Fin (N+1)) : a * φ (x.rep i) = b * φ (y.rep i) := congrFun he i
  have wedge (i j : Fin (N+1)) : x.rep i * y.rep j = x.rep j * y.rep i := by
    apply φ.injective
    apply mul_left_cancel₀ ha
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, eq, eq, mul_assoc, mul_assoc, mul_comm (φ (y.rep i))]
  obtain ⟨j,hj⟩ : ∃ j, y.rep j ≠ 0 := Function.ne_iff.mp y.rep_nonzero
  suffices mk K x.rep x.rep_nonzero = mk K y.rep y.rep_nonzero by simpa using this
  apply (mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨x.rep j / y.rep j, ?_⟩
  funext i
  change x.rep j / y.rep j * y.rep i = x.rep i
  rw [div_mul_eq_mul_div, wedge, mul_div_cancel_right₀ _ hj]

theorem Presented.finite_fibers {f : Pt K N → Pt K N} (hf : Presented d f)
    (hd : 0 < d) (y : Pt K N) : (f ⁻¹' {y}).Finite := by
  classical
  obtain ⟨P,hP,hn,hf⟩ := hf
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let T := {v : Fin (N+1) → L | (fun j => eval₂ φ v (P j)) = φ ∘ y.rep}
  have ht : T.Finite := finite_affine_fiber hd P hP (hn L) (φ ∘ y.rep)
  let S := f ⁻¹' {y}
  have lift (x : S) : ∃ a : L, a ≠ 0 ∧ a • (φ ∘ x.val.rep) ∈ T := by
    obtain ⟨h,he⟩ := hf x.val.rep x.val.rep_nonzero
    have hx : f x.val = y := x.property
    rw [mk_rep, hx] at he
    have eq := (mk_eq_mk_iff' K y.rep _ y.rep_nonzero h).mp (y.mk_rep.trans he)
    obtain ⟨c,hc⟩ := eq
    have hc0 : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      exact y.rep_nonzero hc.symm
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (φ c) hd
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, zero_pow hd.ne'] at ha
      exact ((map_ne_zero φ).mpr hc0) ha.symm
    refine ⟨a,ha0,?_⟩
    show (fun j => eval₂ φ (a • (φ ∘ x.val.rep)) (P j)) = φ ∘ y.rep
    funext j
    have hh : c * eval x.val.rep (P j) = y.rep j := congrFun hc j
    rw [eval₂_homogeneous_smul (hP j), ha, ← eval₂_comp, ← map_mul, hh]
    rfl
  choose a hnz ha using lift
  let F (x : S) : T := ⟨_,ha x⟩
  have hi : Function.Injective F := by
    intro x z h
    exact Subtype.ext (eq_of_scaled_reps φ (b := a z) (hnz x) (congrArg Subtype.val h))
  let _ : Finite T := ht
  exact Finite.of_injective _ hi

theorem Presented.periodic_component {f : Pt K N → Pt K N} {S : Set (Pt K N)}
    (hf : Presented d f) (hd : 0 < d) (hi : S.Infinite) (hs : MapsTo f S S) :
    let _ := projectiveZariski K N
    ∃ (W : Set (Pt K N)) (p : ℕ), 0 < p ∧ IsClosed W ∧ IsIrreducible W ∧
      (S ∩ W).Infinite ∧ closure (S ∩ W) = W ∧ closure (f^[p] '' W) = W :=
  projective_periodic_component hf (hf.finite_fibers hd) hi hs

end MSPN

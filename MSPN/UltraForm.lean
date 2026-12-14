import MSPN.Target
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
Algebraic specialization over the ultraproduct of the original fields.
The extension to the ultraproduct of their closures is used only to check
the geometric base locus. It is never used as a field of arithmetic points.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] (u : Ultrafilter ι)

/-- Algebraically closed fields stay algebraically closed under the varying
field ultraproduct. Lift the polynomial, then keep one positive-degree term. -/
theorem ultrafield_closed [∀ i, IsAlgClosed (F i)] :
    IsAlgClosed (Ultrafield u F) := by
  apply IsAlgClosed.of_exists_root
  intro p _ hir
  let φ := Ultrafield.mk (u := u) (F := F)
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective φ Ultrafield.mk_surjective p
  let n := (q.map φ).natDegree
  have hn : 0 < n := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hir)
  have h : φ (q.coeff n) ≠ 0 := by
    rw [← Polynomial.coeff_map, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hir.ne_zero
  let θ := Pi.evalRingHom F
  have ex : ∀ᶠ i in u, ∃ t : F i, (q.map (θ i)).eval t = 0 := by
    filter_upwards [Ultrafield.mk_ne_zero.mp h] with i hi
    have hni : (q.map (θ i)).coeff n ≠ 0 := by rw [Polynomial.coeff_map]; exact hi
    have hp := Polynomial.le_degree_of_ne_zero hni
    apply IsAlgClosed.exists_root
    exact ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hn) hp)
  let x : ∀ i, F i := fun i =>
    if hi : ∃ t : F i, (q.map (θ i)).eval t = 0 then hi.choose else 0
  refine ⟨φ x, ?_⟩
  rw [Polynomial.eval_map_apply]
  apply Ultrafield.mk_eq_zero.mpr
  filter_upwards [ex] with i hi
  change θ i (q.eval x) = 0
  rw [← Polynomial.eval_map_apply]
  change (q.map (θ i)).eval (x i) = 0
  simp only [x,dite_eq_left hi]
  exact hi.choose_spec

open MvPolynomial
variable {σ : Type} [Fintype σ] {d : ℕ}

/-- Use a single finite set of monomials regardless of which coefficients vanish. -/
def jointForm (d : ℕ) (p : ∀ i, MvPolynomial σ (F i)) : MvPolynomial σ (∀ i, F i) :=
  ∑ m ∈ (Finsupp.finite_of_degree_eq (σ := σ) d).toFinset,
    monomial m (fun i => (p i).coeff m)

theorem jointForm_proj (p : ∀ i, MvPolynomial σ (F i)) (h : ∀ i, (p i).IsHomogeneous d)
    (i : ι) : MvPolynomial.map (Pi.evalRingHom F i) (jointForm d p) = p i := by
  simp only [jointForm, map_sum, map_monomial, Pi.evalRingHom_apply]
  refine Eq.trans ?_ (as_sum (p i)).symm
  symm
  apply Finset.sum_subset
  · intro m hm
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra ne
    exact (mem_support_iff.mp hm) ((h i).coeff_eq_zero ne)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, map_zero]

def ultraForm (d : ℕ) (p : ∀ i, MvPolynomial σ (F i)) : MvPolynomial σ (Ultrafield u F) :=
  MvPolynomial.map Ultrafield.mk (jointForm d p)

theorem ultraForm_homogeneous (p : ∀ i, MvPolynomial σ (F i)) :
    (ultraForm u d p).IsHomogeneous d := by
  simp only [ultraForm, jointForm, map_sum, map_monomial]
  apply IsHomogeneous.sum
  intro m hm
  exact isHomogeneous_monomial _ (by simpa using hm)

theorem eval_ultraForm {G : ι → Type} [∀ i, Field (G i)]
    (p : ∀ i, MvPolynomial σ (F i)) (h : ∀ i, (p i).IsHomogeneous d)
    (ψ : ∀ i, F i →+* G i) (x : ∀ i, σ → G i) :
    eval₂ (Ultrafield.map ψ) (fun j => Ultrafield.mk (fun i => x i j)) (ultraForm u d p) =
      Ultrafield.mk (u := u) (fun i => eval₂ (ψ i) (x i) (p i)) := by
  let φ := RingHom.pi fun i => (ψ i).comp (Pi.evalRingHom F i)
  let y : σ → ∀ i, G i := fun j i => x i j
  let a := eval₂Hom φ y (jointForm d p)
  have he (i : ι) : a i = eval₂ (ψ i) (x i) (p i) := by
    change Pi.evalRingHom G i (eval₂Hom φ y (jointForm d p)) = _
    rw [map_eval₂Hom, ← jointForm_proj p h i, eval₂_map]
    rfl
  rw [← funext he]
  unfold ultraForm
  rw [eval₂_map]
  exact (map_eval₂Hom φ y (Ultrafield.mk (u := u)) (jointForm d p)).symm

theorem eval_ultraForm_id (p : ∀ i, MvPolynomial σ (F i)) (h : ∀ i, (p i).IsHomogeneous d)
    (x : ∀ i, σ → F i) :
    eval (fun j => Ultrafield.mk (fun i => x i j)) (ultraForm u d p) =
      Ultrafield.mk (u := u) (fun i => eval (x i) (p i)) := by
  have e : Ultrafield.map (u := u) (fun i => RingHom.id (F i)) = RingHom.id _ := by
    ext z
    obtain ⟨z,rfl⟩ := Ultrafield.mk_surjective z
    rfl
  simpa only [e,eval₂_id] using eval_ultraForm u p h (fun i => RingHom.id (F i)) x

/-- A test over one algebraically closed extension suffices for the geometric base locus. -/
theorem base_free_descent {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (p : σ → MvPolynomial σ K)
    (hn : ∀ x : σ → L, x ≠ 0 → (fun j => eval₂ (algebraMap K L) x (p j)) ≠ 0)
    (E : Type) [Field E] [Algebra K E] (x : σ → E) (hx : x ≠ 0) :
    (fun j => eval₂ (algebraMap K E) x (p j)) ≠ 0 := by
  intro he
  let I := Ideal.span (Set.range p)
  have hi : I ≤ RingHom.ker (aeval x : MvPolynomial σ K →ₐ[K] E).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact congrFun he j
  apply hx
  funext j
  have hj : X j ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    intro z hz
    have hz0 : z = 0 := by
      by_contra bad
      apply hn z bad
      funext k
      exact (mem_zeroLocus_iff.mp hz) (p k) (Ideal.subset_span (Set.mem_range_self k))
    rw [aeval_X,hz0]
    rfl
  obtain ⟨n,hn⟩ := hj
  have h0 : aeval x ((X j : MvPolynomial σ K) ^ n) = 0 := hi hn
  rw [map_pow, aeval_X] at h0
  exact eq_zero_of_pow_eq_zero h0

/-- The degree-d endomorphism condition survives passing to varying fields. -/
theorem ultraForm_no_zero (p : ∀ i, σ → MvPolynomial σ (F i))
    (h : ∀ i j, (p i j).IsHomogeneous d)
    (hn : ∀ i (L : Type) [Field L] [Algebra (F i) L] (x : σ → L), x ≠ 0 →
      (fun j => eval₂ (algebraMap (F i) L) x (p i j)) ≠ 0)
    (E : Type) [Field E] [Algebra (Ultrafield u F) E] (x : σ → E) (hx : x ≠ 0) :
    (fun j => eval₂ (algebraMap (Ultrafield u F) E) x
      (ultraForm u d (fun i => p i j))) ≠ 0 := by
  let G := fun i => AlgebraicClosure (F i)
  let ψ := fun i => algebraMap (F i) (G i)
  let L := Ultrafield u G
  let _ : IsAlgClosed L := ultrafield_closed (F := G) u
  let _ : Algebra (Ultrafield u F) L := (Ultrafield.map ψ).toAlgebra
  refine base_free_descent (L := L) (fun j => ultraForm u d (fun i => p i j)) ?_ E x hx
  intro y hy bad
  let z : ∀ i, σ → G i := fun i j => Ultrafield.rep (y j) i
  have eq : y = (fun j => Ultrafield.mk (u := u) (fun i => z i j)) :=
    funext fun j => (Ultrafield.mk_rep _).symm
  rw [eq] at bad
  have ev : ∀ᶠ i in u, ∀ j, eval₂ (ψ i) (z i) (p i j) = 0 := by
    apply eventually_all.mpr
    intro j
    apply Ultrafield.mk_eq_zero.mp
    rw [← eval_ultraForm u (fun i => p i j) (fun i => h i j) ψ z]
    exact congrFun bad j
  apply hy
  rw [eq]
  funext j
  apply Ultrafield.mk_eq_zero.mpr
  filter_upwards [ev] with i hi
  by_contra hne
  exact hn i (G i) (z i) (Function.ne_iff.mpr ⟨j,hne⟩) (funext hi)

end
end MSPN

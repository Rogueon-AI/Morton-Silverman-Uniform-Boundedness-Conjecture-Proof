import MSPN.Component
import MSPN.Target
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Noetherian topology and polarized dynamics on rational projective points

Give the cone of nonzero vectors the topology induced by their evaluation
ideals in the spectrum of the polynomial ring. Use the quotient topology on
projective points. A polynomial substitution acts on the spectrum by comap,
so every presented endomorphism is continuous in this topology.
-/

namespace MSPN
open TopologicalSpace Set MvPolynomial
noncomputable section

abbrev NonzeroCone (K : Type) [Field K] (N : ℕ) := { x : Fin (N+1) → K // x ≠ 0 }

variable {K : Type} [Field K] {N d : ℕ}

def evaluationPoint (x : NonzeroCone K N) : PrimeSpectrum (MvPolynomial (Fin (N+1)) K) :=
  PrimeSpectrum.comap (eval x.val) ⟨⊥, inferInstance⟩

@[instance_reducible] def coneZariski (K : Type) [Field K] (N : ℕ) :
    TopologicalSpace (NonzeroCone K N) :=
  induced evaluationPoint inferInstance

@[instance_reducible] def projectiveZariski (K : Type) [Field K] (N : ℕ) :
    TopologicalSpace (Pt K N) :=
  coinduced (Projectivization.mk' K) (coneZariski K N)

theorem cone_noetherian (K : Type) [Field K] (N : ℕ) :
    @NoetherianSpace (NonzeroCone K N) (coneZariski K N) := by
  let _ := coneZariski K N
  exact (Topology.IsInducing.induced (evaluationPoint (K := K) (N := N))).noetherianSpace

theorem projective_noetherian (K : Type) [Field K] (N : ℕ) :
    @NoetherianSpace (Pt K N) (projectiveZariski K N) := by
  let _ := coneZariski K N
  let _ := cone_noetherian K N
  let _ := projectiveZariski K N
  exact noetherianSpace_of_surjective (Projectivization.mk' K : NonzeroCone K N → Pt K N)
    continuous_coinduced_rng (fun x => ⟨⟨x.rep,x.rep_nonzero⟩,x.mk_rep⟩)

theorem continuous_cone_polynomial (P : Fin (N+1) → MvPolynomial (Fin (N+1)) K)
    (hn : ∀ x : NonzeroCone K N, (fun i => eval x.val (P i)) ≠ 0) :
    let _ := coneZariski K N
    Continuous (fun x : NonzeroCone K N =>
      (⟨fun i => eval x.val (P i), hn x⟩ : NonzeroCone K N)) := by
  let _ := coneZariski K N
  let G (x : NonzeroCone K N) : NonzeroCone K N := ⟨fun i => eval x.val (P i),hn x⟩
  have eq : evaluationPoint ∘ G =
      PrimeSpectrum.comap (bind₁ P).toRingHom ∘ evaluationPoint := by
    funext x
    have ev : eval (G x).val = (eval x.val).comp (bind₁ P).toRingHom := by
      apply RingHom.ext
      intro q
      exact (eval₂Hom_bind₁ (RingHom.id K) x.val P q).symm
    change evaluationPoint (G x) = PrimeSpectrum.comap _ (evaluationPoint x)
    rw [evaluationPoint,ev,PrimeSpectrum.comap_comp_apply]
    rfl
  change Continuous G
  apply continuous_induced_rng.mpr
  rw [eq]
  exact (PrimeSpectrum.continuous_comap _).comp continuous_induced_dom

theorem Presented.continuous_zariski {f : Pt K N → Pt K N} (hf : Presented d f) :
    @Continuous (Pt K N) (Pt K N) (projectiveZariski K N) (projectiveZariski K N) f := by
  obtain ⟨P,_,_,h⟩ := hf
  let _ := coneZariski K N
  let _ := projectiveZariski K N
  have hn (x : NonzeroCone K N) : (fun i => eval x.val (P i)) ≠ 0 :=
    (h x.val x.property).choose
  let G (x : NonzeroCone K N) : NonzeroCone K N := ⟨fun i => eval x.val (P i),hn x⟩
  let π : NonzeroCone K N → Pt K N := Projectivization.mk' K
  have hπ : Continuous π := continuous_coinduced_rng
  have eq : f ∘ π = π ∘ G := funext fun x => (h x.val x.property).choose_spec
  apply continuous_coinduced_dom.mpr
  change Continuous (f ∘ π)
  rw [eq]
  exact hπ.comp (continuous_cone_polynomial P hn)

/-- The extracted support lives over the original point field. -/
theorem projective_periodic_component {f : Pt K N → Pt K N} {S : Set (Pt K N)}
    (hf : Presented d f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (hi : S.Infinite) (hs : MapsTo f S S) :
    let _ := projectiveZariski K N
    ∃ (W : Set (Pt K N)) (p : ℕ), 0 < p ∧ IsClosed W ∧ IsIrreducible W ∧
      (S ∩ W).Infinite ∧ closure (S ∩ W) = W ∧ closure (f^[p] '' W) = W := by
  let _ := projectiveZariski K N
  let _ := projective_noetherian K N
  exact periodic_component hf.continuous_zariski hfin hi hs

end
end MSPN

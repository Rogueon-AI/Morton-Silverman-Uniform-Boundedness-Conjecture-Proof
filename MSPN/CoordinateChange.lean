import MSPN.BasicLift

/-!
# Changes of homogeneous coordinates

A linear equivalence gives a homeomorphism on projective points. Acting on
the first factor of a Segre product is again linear in Segre coordinates,
so the graph equations are preserved by homogeneous substitution.
-/
namespace MSPN
open MvPolynomial Projectivization
open scoped Classical
noncomputable section
variable {K L σ τ : Type} [Field K] [CommSemiring L] {q N : ℕ}

section Forms
variable [Fintype σ] [DecidableEq σ] (T : (σ → K) →ₗ[K] (τ → K))

def linearForms (i : τ) : MvPolynomial σ K :=
  ∑ j, C (T (Pi.single j 1) i) * X j

theorem linearForms_homogeneous (i : τ) : (linearForms T i).IsHomogeneous 1 := by
  unfold linearForms
  apply IsHomogeneous.sum
  exact fun j _ => (isHomogeneous_X K j).C_mul _

theorem eval₂_linearForms (φ : K →+* L) (x : σ → L) (i : τ) :
    eval₂ φ x (linearForms T i) = ∑ j, φ (T (Pi.single j 1) i) * x j := by
  unfold linearForms
  simp only [eval₂_sum,eval₂_mul,eval₂_C,eval₂_X]

@[simp] theorem eval_linearForms (x : σ → K) (i : τ) :
    eval x (linearForms T i) = T x i := by
  have e : ∑ j, x j • (Pi.single j 1 : σ → K) = x := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg (fun z => T z i) e
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [linearForms,map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  rw [map_mul,eval_C,eval_X,mul_comm]

end Forms

section Change
variable (T : (Fin (q+1) → K) ≃ₗ[K] (Fin (q+1) → K))

private theorem continuous_projectivity :
    @Continuous (Pt K q) (Pt K q) (projectiveZariski K q) (projectiveZariski K q)
      (Projectivization.map T.toLinearMap T.injective) := by
  let _ := coneZariski K q
  let _ := projectiveZariski K q
  let π : NonzeroCone K q → Pt K q := Projectivization.mk' K
  let G : NonzeroCone K q → NonzeroCone K q :=
    fun x => ⟨T x.val, (map_ne_zero_iff _ T.injective).mpr x.property⟩
  have hc : Continuous G := by
    have he : (fun x : NonzeroCone K q => fun i => eval x.val (linearForms T.toLinearMap i)) =
        (fun x : NonzeroCone K q => T x.val) := by
      funext x i
      exact eval_linearForms _ _ _
    have hn : ∀ x : NonzeroCone K q,
        (fun i => eval x.val (linearForms T.toLinearMap i)) ≠ 0 := by
      intro x
      rw [congrFun he x]
      exact (G x).property
    have h := continuous_cone_polynomial _ hn
    have eq : (fun x : NonzeroCone K q => (⟨_,hn x⟩ : NonzeroCone K q)) = G :=
      funext fun x => Subtype.ext (congrFun he x)
    rw [eq] at h
    exact h
  have hπ : Continuous π := continuous_coinduced_rng
  apply continuous_coinduced_dom.mpr
  exact hπ.comp hc

private theorem inverse_projectivity :
    Function.LeftInverse (Projectivization.map T.symm.toLinearMap T.symm.injective)
      (Projectivization.map T.toLinearMap T.injective) := by
  intro z
  induction z using Projectivization.ind with | h x hx =>
  rw [Projectivization.map_mk,Projectivization.map_mk]
  simp

/-- A projective change of coordinates on rational points, including
its continuity and that of its inverse in the Zariski topology. -/
def projectivity (T : (Fin (q+1) → K) ≃ₗ[K] (Fin (q+1) → K)) :
    @Homeomorph (Pt K q) (Pt K q) (projectiveZariski K q) (projectiveZariski K q) := by
  let _ := projectiveZariski K q
  exact {
    toFun := Projectivization.map T.toLinearMap T.injective
    invFun := Projectivization.map T.symm.toLinearMap T.symm.injective
    left_inv := inverse_projectivity T
    right_inv := inverse_projectivity T.symm
    continuous_toFun := continuous_projectivity T
    continuous_invFun := continuous_projectivity T.symm }

attribute [local instance] projectiveZariski

@[simp] theorem projectivity_mk (x : Fin (q+1) → K) (hx : x ≠ 0) :
    projectivity T (mk K x hx) = mk K (T x) ((map_ne_zero_iff _ T.injective).mpr hx) :=
  rfl

@[simp] theorem projectivity_symm : (projectivity T).symm = projectivity T.symm := rfl

end Change

attribute [local instance] projectiveZariski

/-- Apply a linear map to each column of an array of Segre coordinates. -/
def segreLeft (τ : Type) (T : (σ → K) →ₗ[K] (σ → K)) :
    (σ × τ → K) →ₗ[K] (σ × τ → K) where
  toFun z k := T (fun i => z (i,k.2)) k.1
  map_add' x y := by
    funext k
    exact congrFun (map_add T (fun i => x (i,k.2)) (fun i => y (i,k.2))) k.1
  map_smul' a x := by
    funext k
    exact congrFun (map_smul T a (fun i => x (i,k.2))) k.1

theorem segreLeft_apply (T : (σ → K) →ₗ[K] (σ → K)) (x : σ → K) (y : τ → K) :
    segreLeft τ T (fun k => x k.1 * y k.2) = (fun k => T x k.1 * y k.2) := by
  funext k
  change T (fun i => x i * y k.2) k.1 = _
  have eq : (fun i => x i * y k.2) = y k.2 • x := funext fun _ => mul_comm _ _
  rw [eq,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Projective coordinate changes in the source preserve a finite
homogeneous Segre presentation of the graph, with identical degree. -/
theorem SegreGraph.change {X : Set (Pt K q)} {ν : Pt K q → Pt K N}
    (h : SegreGraph X ν) (T : (Fin (q+1) → K) ≃ₗ[K] (Fin (q+1) → K)) :
    SegreGraph (projectivity T '' X) (ν ∘ (projectivity T).symm) := by
  obtain ⟨t,r,P,hP,he⟩ := h
  let S := segreLeft (Fin (N+1)) T.symm.toLinearMap
  refine ⟨t,r,fun i => bind₁ (linearForms S) (P i),?_,?_⟩
  · intro i
    have h := (hP i).aeval (linearForms S) (linearForms_homogeneous S)
    rw [one_mul] at h
    exact h
  intro x hx y hy hw
  have hz : (projectivity T).symm (mk K x hx) ∈ X := by
    obtain ⟨z,hz,h⟩ := hw
    rwa [← h, Homeomorph.symm_apply_apply]
  rw [Function.comp_apply, projectivity_symm,projectivity_mk]
  rw [projectivity_symm,projectivity_mk] at hz
  rw [he _ _ y hy hz]
  apply forall_congr'
  intro i
  have ev : eval (fun k : Fin (q+1) × Fin (N+1) => x k.1 * y k.2)
      (bind₁ (linearForms S) (P i)) =
      eval (S (fun k => x k.1 * y k.2)) (P i) := by
    have h := eval₂Hom_bind₁ (RingHom.id K)
      (fun k : Fin (q+1) × Fin (N+1) => x k.1 * y k.2) (linearForms S) (P i)
    exact h.trans (by
      change eval (fun j => eval _ (linearForms S j)) (P i) = _
      simp only [eval_linearForms])
  rw [ev]
  unfold S
  rw [segreLeft_apply]
  rfl

end
end MSPN

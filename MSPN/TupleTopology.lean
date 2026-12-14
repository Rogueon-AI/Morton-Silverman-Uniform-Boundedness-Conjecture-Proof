import MSPN.ProjectiveTopology
import MSPN.Avoidance

/-!
# The algebraic topology on independent projective tuples

Use the spectrum of one polynomial ring in all coordinate blocks,
followed by the quotient by the independent choices of representatives.
All coordinate slices and all polynomial selections are continuous.
-/

namespace MSPN
open TopologicalSpace Set MvPolynomial Projectivization
noncomputable section
variable {K : Type} [Field K] {I J : Type} {N d : ℕ}

private def pointIdeal {A σ : Type} (u : A → σ → K) (x : A) :
    PrimeSpectrum (MvPolynomial σ K) :=
  PrimeSpectrum.comap (eval (u x)) ⟨⊥, inferInstance⟩

/-- Polynomial substitution on any two spaces presented as quotients of
subsets of affine point spaces. -/
private theorem continuous_via_cones {A B U V σ τ : Type}
    (u : A → σ → K) (v : B → τ → K) (p : A → U) (q : B → V)
    (F : U → V) (G : A → B) (P : τ → MvPolynomial σ K)
    (eq : ∀ x, F (p x) = q (G x))
    (ev : ∀ x i, v (G x) i = eval (u x) (P i)) :
    @Continuous U V (coinduced p (induced (pointIdeal u) inferInstance))
      (coinduced q (induced (pointIdeal v) inferInstance)) F := by
  let _ := induced (pointIdeal u) inferInstance
  let _ := induced (pointIdeal v) inferInstance
  let _ := coinduced q (induced (pointIdeal v) inferInstance)
  have hq : Continuous q := continuous_coinduced_rng
  apply continuous_coinduced_dom.mpr
  rw [show F ∘ p = q ∘ G from funext eq]
  apply hq.comp
  apply continuous_induced_rng.mpr
  have E : pointIdeal v ∘ G =
      PrimeSpectrum.comap (bind₁ P).toRingHom ∘ pointIdeal u := by
    funext x
    have h : eval (v (G x)) = (eval (u x)).comp (bind₁ P).toRingHom := by
      rw [funext (ev x)]
      exact RingHom.ext fun s => (eval₂Hom_bind₁ (RingHom.id K) (u x) P s).symm
    change pointIdeal v (G x) = _
    rw [pointIdeal,h,PrimeSpectrum.comap_comp_apply]
    rfl
  rw [E]
  exact (PrimeSpectrum.continuous_comap _).comp continuous_induced_dom

def tupleCoordinates (x : I → NonzeroCone K N) (j : I × Fin (N+1)) : K := (x j.1).val j.2

def tuplePoints (x : I → NonzeroCone K N) (i : I) : Pt K N := mk' K (x i)

@[instance_reducible] def tupleZariski (K : Type) [Field K] (N : ℕ) (I : Type) :
    TopologicalSpace (I → Pt K N) :=
  coinduced tuplePoints (induced (pointIdeal tupleCoordinates) inferInstance)

theorem tuple_slice [DecidableEq I] (x : I → Pt K N) (i : I) :
    @Continuous (Pt K N) (I → Pt K N) (projectiveZariski K N) (tupleZariski K N I)
      (fun z => Function.update x i z) := by
  let r (j : I) : NonzeroCone K N := ⟨(x j).rep,(x j).rep_nonzero⟩
  let G (z : NonzeroCone K N) := Function.update r i z
  let P (j : I × Fin (N+1)) : MvPolynomial (Fin (N+1)) K :=
    if j.1 = i then X j.2 else C ((x j.1).rep j.2)
  apply continuous_via_cones (fun z : NonzeroCone K N => z.val) tupleCoordinates
    (mk' K) tuplePoints _ G P
  · intro z
    funext j
    by_cases h : j = i
    · subst j
      simp [tuplePoints,G]
    · simp [tuplePoints,G,r,h]
  · rintro z ⟨j,k⟩
    by_cases h : j = i
    · subst j
      simp [tupleCoordinates,G,P]
    · simp [tupleCoordinates,G,P,r,h]

/-- An everywhere defined lift on the punctured affine cone. -/
def PolynomialLift (f : Pt K N → Pt K N) : Prop :=
  ∃ P : Fin (N+1) → MvPolynomial (Fin (N+1)) K,
    ∀ x : NonzeroCone K N, ∃ h : (fun i => eval x.val (P i)) ≠ 0,
      f (mk' K x) = mk K _ h

theorem Presented.polynomialLift {f : Pt K N → Pt K N} (hf : Presented d f) :
    PolynomialLift f := by
  obtain ⟨P,_,_,h⟩ := hf
  exact ⟨P,fun x => h x.val x.property⟩

theorem PolynomialLift.iterate {f : Pt K N → Pt K N} (hf : PolynomialLift f) (n : ℕ) :
    PolynomialLift f^[n] := by
  induction n with
  | zero =>
    refine ⟨X, ?_⟩
    intro x
    rw [show (fun i => eval x.val (X i)) = x.val from funext fun _ => eval_X _]
    exact ⟨x.property,rfl⟩
  | succ n ih =>
    obtain ⟨P,hP⟩ := hf
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨fun i => bind₁ Q (P i), ?_⟩
    intro x
    obtain ⟨hx,e⟩ := hQ x
    have h : (fun i => eval x.val (bind₁ Q (P i))) =
        (fun i => eval (fun j => eval x.val (Q j)) (P i)) :=
      funext fun i => eval₂Hom_bind₁ (RingHom.id K) x.val Q (P i)
    rw [h,Function.iterate_succ_apply',e]
    exact hP ⟨_,hx⟩

theorem tuple_polynomial_selection (s : J → I) (f : J → Pt K N → Pt K N)
    (h : ∀ j, PolynomialLift (f j)) :
    @Continuous (I → Pt K N) (J → Pt K N) (tupleZariski K N I) (tupleZariski K N J)
      (fun x j => f j (x (s j))) := by
  unfold PolynomialLift at h
  choose P hn he using h
  let G (x : I → NonzeroCone K N) (j : J) : NonzeroCone K N := ⟨_,hn j (x (s j))⟩
  let Q (jk : J × Fin (N+1)) := rename (Prod.mk (s jk.1)) (P jk.1 jk.2)
  apply continuous_via_cones tupleCoordinates tupleCoordinates tuplePoints tuplePoints _ G Q
  · exact fun x => funext fun j => he j (x (s j))
  · rintro x ⟨j,k⟩
    exact (eval_rename_prod_mk (tupleCoordinates x) (s j) (P j k)).symm

@[instance_reducible] def supportZariski (W : Set (Pt K N)) (I : Type) :
    TopologicalSpace (I → W) :=
  induced (fun x i => (x i).val) (tupleZariski K N I)

variable {W : Set (Pt K N)}

theorem support_slice [DecidableEq I] (x : I → W) (i : I) :
    let _ := projectiveZariski K N
    let _ := supportZariski W I
    Continuous (fun z : W => Function.update x i z) := by
  let _ := projectiveZariski K N
  let _ := tupleZariski K N I
  let _ := supportZariski W I
  apply continuous_induced_rng.mpr
  have eq : (fun x : I → W => fun i => (x i).val) ∘ (fun z => Function.update x i z) =
      (fun z => Function.update (fun j => (x j).val) i z) ∘ Subtype.val := by
    funext z j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  rw [eq]
  exact (tuple_slice _ _).comp continuous_subtype_val

theorem support_selection (s : J → I) (f : J → Pt K N → Pt K N)
    (h : ∀ j, PolynomialLift (f j)) (hs : ∀ j, MapsTo (f j) W W) :
    @Continuous (I → W) (J → W) (supportZariski W I) (supportZariski W J)
      (fun x j => ⟨f j (x (s j)).val,hs j (x (s j)).property⟩) := by
  let _ := tupleZariski K N I
  let _ := tupleZariski K N J
  let _ := supportZariski W I
  apply continuous_induced_rng.mpr
  exact (tuple_polynomial_selection s f h).comp
    (continuous_induced_dom (f := fun x : I → W => fun i => (x i).val))

end
end MSPN

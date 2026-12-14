import MSPN.NullForms
import MSPN.GeometricEquations
import MSPN.FiniteRatios

/-!
# Proportional homogeneous presentations on a projective support

A pointwise scalar comparing two systems of sections of the same degree
acts by multiplication on the evaluations of all sufficiently high
degree forms. Such a multiplier has finite range, since every value
is in the spectrum of this finite-dimensional operator. Irreducibility
then forces one scalar to work on the entire support.
-/
namespace MSPN
open MvPolynomial Projectivization
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {σ τ Ω : Type} {d n q : ℕ}

/-- If multiplication by a function sends each nth power of a coordinate
to a form of degree n, it preserves the evaluations of high degree forms.
It suffices to take degree (card σ) * n + 1. -/
theorem homogeneous_multiplier_space [Fintype σ]
    (x : Ω → σ → K) (hx : ∀ t, x t ≠ 0) (a : Ω → K)
    (B : σ → MvPolynomial σ K) (hB : ∀ i, (B i).IsHomogeneous n)
    (he : ∀ t i, eval (x t) (B i) = a t * x t i ^ n) :
    ∃ V : Submodule K (Ω → K), Module.Finite K V ∧
      (∀ t, ∃ v ∈ V, v t ≠ 0) ∧ (∀ v ∈ V, a * v ∈ V) := by
  let M := Fintype.card σ * n + 1
  let π : MvPolynomial σ K →ₐ[K] (Ω → K) := AlgHom.pi fun t => aeval (x t)
  let V := (homogeneousSubmodule σ K M).map π.toLinearMap
  refine ⟨V, Module.Finite.of_fg ((homogeneousSubmodule_fg σ K M).map π.toLinearMap), ?_, ?_⟩
  · intro t
    obtain ⟨i,hi⟩ : ∃ i, x t i ≠ 0 := Function.ne_iff.mp (hx t)
    refine ⟨π (X i ^ M), ⟨_,isHomogeneous_X_pow i M,rfl⟩, ?_⟩
    change eval (x t) (X i ^ M) ≠ 0
    rw [map_pow,eval_X]
    exact pow_ne_zero _ hi
  · rintro _ ⟨p,hp,rfl⟩
    change p.IsHomogeneous M at hp
    change a * π p ∈ V
    rw [p.as_sum,map_sum,Finset.mul_sum]
    refine V.sum_mem fun m hm => ?_
    have hdeg : m.degree = M := by
      by_contra bad
      exact (mem_support_iff.mp hm) (hp.coeff_eq_zero bad)
    obtain ⟨i,hi⟩ : ∃ i, n ≤ m i := by
      by_contra! h
      have hle : m.degree ≤ Fintype.card σ * n := by
        rw [Finsupp.degree_eq_sum]
        exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).le)).trans
          (by simp)
      exact (Nat.not_succ_le_self _) (hdeg ▸ hle)
    obtain ⟨u,hu⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
    have hQ : (B i * monomial u (p.coeff m)).IsHomogeneous M := by
      rw [hu,map_add,Finsupp.degree_single] at hdeg
      exact hdeg ▸ (hB i).mul (isHomogeneous_monomial _ (rfl : u.degree = u.degree))
    refine ⟨_,hQ,?_⟩
    funext t
    change eval (x t) (B i * monomial u (p.coeff m)) = a t * eval (x t) (monomial m (p.coeff m))
    rw [hu,monomial_single_add,map_mul,map_mul,he,map_pow,eval_X,mul_assoc]

/-- The locus where two systems of forms agree after scaling is closed.
This includes the case of degree zero. -/
theorem scalar_locus_closed
    (P Q : Fin (q+1) → MvPolynomial (Fin (q+1)) K)
    (hp : ∀ i, (P i).IsHomogeneous d) (hq : ∀ i, (Q i).IsHomogeneous d) (c : K) :
    @IsClosed _ (projectiveZariski K q) {x : Pt K q |
      ∀ i, eval x.rep (Q i) = c * eval x.rep (P i)} := by
  let R := fun i => Q i - C c * P i
  have hR (i) : (R i).IsHomogeneous d := by
    exact (hq i).sub ((hp i).C_mul c)
  apply isClosed_coinduced.mpr
  apply isClosed_induced_iff.mpr
  refine ⟨_,PrimeSpectrum.isClosed_zeroLocus (Set.range R), ?_⟩
  ext x
  rw [Set.mem_preimage,PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.mem_preimage,
    mk'_eq_mk, Set.mem_ofPred_eq]
  apply forall_congr'
  intro i
  change eval x.val (R i) = 0 ↔ _
  rw [← homogeneous_zero_mk (hR i) x.val x.property]
  simp only [R,map_sub,map_mul,eval_C,sub_eq_zero]

/-- The geometric no-common-zero condition implies finiteness of the
possible pointwise multipliers, with no irreducibility assumption. -/
theorem finite_scalar_range [Fintype σ] [Fintype τ]
    (P Q : σ → MvPolynomial σ K) (J : τ → MvPolynomial σ K) (b : τ → ℕ)
    (hp : ∀ i, (P i).IsHomogeneous d) (hq : ∀ i, (Q i).IsHomogeneous d)
    (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : σ → AlgebraicClosure K, x ≠ 0 →
      (∀ t, aeval x (J t) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (x : Ω → σ → K) (hx : ∀ z, x z ≠ 0) (hw : ∀ z t, eval (x z) (J t) = 0)
    (a : Ω → K) (ha : ∀ z i, eval (x z) (Q i) = a z * eval (x z) (P i)) :
    (Set.range a).Finite := by
  obtain ⟨r,A,hA,he⟩ := subvariety_growth P J b hp hj hn
  let B := fun k => ∑ j, A (k,j) * Q j
  have hB : ∀ k, (B k).IsHomogeneous (r+d) := by
    intro k
    apply IsHomogeneous.sum
    exact fun j _ => (hA (k,j)).mul (hq j)
  have hb : ∀ z k, eval (x z) (B k) = a z * x z k ^ (r+d) := by
    intro z k
    unfold B
    rw [← he (x z) (hw z) k, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,ha,mul_left_comm]
  obtain ⟨V,hV,hbase,hstable⟩ := homogeneous_multiplier_space x hx a B hB hb
  exact finite_multiplier_range hbase hstable

/-- It is enough to test the equations and proportionality on a single
representative of each projective point of W. -/
theorem scalar_rigidity_rep [Fintype τ] {W : Set (Pt K q)}
    (hW : @IsIrreducible _ (projectiveZariski K q) W)
    (P Q : Fin (q+1) → MvPolynomial (Fin (q+1)) K)
    (J : τ → MvPolynomial (Fin (q+1)) K) (b : τ → ℕ)
    (hp : ∀ i, (P i).IsHomogeneous d) (hq : ∀ i, (Q i).IsHomogeneous d)
    (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : Fin (q+1) → AlgebraicClosure K, x ≠ 0 →
      (∀ t, aeval x (J t) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (hw : ∀ z ∈ W, ∀ t, eval z.rep (J t) = 0)
    (ha : ∀ z ∈ W, ∃ c : K, ∀ i, eval z.rep (Q i) = c * eval z.rep (P i)) :
    ∃ c : K, ∀ z ∈ W, ∀ i, eval z.rep (Q i) = c * eval z.rep (P i) := by
  let _ := projectiveZariski K q
  choose a he using fun z : W => ha z.val z.property
  have hf := finite_scalar_range P Q J b hp hq hj hn (fun z : W => z.val.rep)
    (fun z => z.val.rep_nonzero) (fun z => hw z.val z.property) a he
  let L := fun c : K => {z : Pt K q | ∀ i, eval z.rep (Q i) = c * eval z.rep (P i)}
  have hl := hf.image L
  have hc : ∀ Z ∈ hl.toFinset, IsClosed Z := by
    intro Z hZ
    obtain ⟨c,_,rfl⟩ := hl.mem_toFinset.mp hZ
    exact scalar_locus_closed P Q hp hq c
  have cover : W ⊆ ⋃₀ (hl.toFinset : Set (Set (Pt K q))) := by
    rw [hl.coe_toFinset]
    intro z hz
    exact ⟨L (a ⟨z,hz⟩),⟨a ⟨z,hz⟩,Set.mem_range_self _,rfl⟩,he ⟨z,hz⟩⟩
  obtain ⟨Z,hZ,hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp hW _ hc cover
  obtain ⟨c,_,rfl⟩ := hl.mem_toFinset.mp hZ
  exact ⟨c,fun _ hz => hsub hz⟩

/-- Scalar rigidity on an irreducible support. The equations J need only
vanish on W. The forms Q are allowed to have common zeros. -/
theorem scalar_rigidity [Fintype τ] {W : Set (Pt K q)}
    (hW : @IsIrreducible _ (projectiveZariski K q) W)
    (P Q : Fin (q+1) → MvPolynomial (Fin (q+1)) K)
    (J : τ → MvPolynomial (Fin (q+1)) K) (b : τ → ℕ)
    (hp : ∀ i, (P i).IsHomogeneous d) (hq : ∀ i, (Q i).IsHomogeneous d)
    (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : Fin (q+1) → AlgebraicClosure K, x ≠ 0 →
      (∀ t, aeval x (J t) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (hw : ∀ x (hx : x ≠ 0), mk K x hx ∈ W → ∀ t, eval x (J t) = 0)
    (ha : ∀ x (hx : x ≠ 0), mk K x hx ∈ W →
      ∃ c : K, ∀ i, eval x (Q i) = c * eval x (P i)) :
    ∃ c : K, ∀ x (hx : x ≠ 0), mk K x hx ∈ W →
      ∀ i, eval x (Q i) = c * eval x (P i) := by
  obtain ⟨c,hc⟩ := scalar_rigidity_rep hW P Q J b hp hq hj hn
    (fun z hz => hw z.rep z.rep_nonzero (by rwa [z.mk_rep]))
    (fun z hz => ha z.rep z.rep_nonzero (by rwa [z.mk_rep]))
  refine ⟨c,?_⟩
  intro x hx hz i
  have h := homogeneous_zero_mk ((hq i).sub ((hp i).C_mul c)) x hx
  simp only [map_sub,map_mul,eval_C,sub_eq_zero] at h
  exact h.mp (hc _ hz i)

/-- Wedge equations against a nonzero vector express proportionality,
even if the second vector vanishes. -/
theorem scalar_of_wedge {v w : σ → K} (hv : v ≠ 0)
    (h : ∀ i j, w i * v j = w j * v i) :
    ∃ c : K, ∀ i, w i = c * v i := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  refine ⟨w j / v j,fun i => ?_⟩
  rw [div_mul_eq_mul_div,← h i j,mul_div_cancel_right₀ _ hj]

/-- The base-free condition over an algebraic closure suffices at all
rational points of the homogeneous zero set. -/
theorem base_free_at_point [Fintype σ] [Fintype τ]
    (P : σ → MvPolynomial σ K) (J : τ → MvPolynomial σ K) (b : τ → ℕ)
    (hp : ∀ i, (P i).IsHomogeneous d)
    (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : σ → AlgebraicClosure K, x ≠ 0 →
      (∀ t, aeval x (J t) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (x : σ → K) (hx : x ≠ 0) (h : ∀ t, eval x (J t) = 0) :
    (fun i => eval x (P i)) ≠ 0 := by
  obtain ⟨r,A,_,he⟩ := subvariety_growth P J b hp hj hn
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.mp hx
  intro bad
  have hv (i) : eval x (P i) = 0 := congrFun bad i
  apply pow_ne_zero (r+d) hk
  rw [← he _ h k]
  simp only [hv,mul_zero,Finset.sum_const_zero]

/-- The wedge test can be performed only on the chosen representatives.
The resulting scalar works on all representatives of all points. -/
theorem scalar_rigidity_of_wedge [Fintype τ] {W : Set (Pt K q)}
    (hW : @IsIrreducible _ (projectiveZariski K q) W)
    (P Q : Fin (q+1) → MvPolynomial (Fin (q+1)) K)
    (J : τ → MvPolynomial (Fin (q+1)) K) (b : τ → ℕ)
    (hp : ∀ i, (P i).IsHomogeneous d) (hq : ∀ i, (Q i).IsHomogeneous d)
    (hj : ∀ t, (J t).IsHomogeneous (b t))
    (hn : ∀ x : Fin (q+1) → AlgebraicClosure K, x ≠ 0 →
      (∀ t, aeval x (J t) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (hw : ∀ z ∈ W, ∀ t, eval z.rep (J t) = 0)
    (ha : ∀ z ∈ W, ∀ i j,
      eval z.rep (Q i) * eval z.rep (P j) = eval z.rep (Q j) * eval z.rep (P i)) :
    ∃ c : K, ∀ x (hx : x ≠ 0), mk K x hx ∈ W →
      ∀ i, eval x (Q i) = c * eval x (P i) := by
  obtain ⟨c,hc⟩ := scalar_rigidity_rep hW P Q J b hp hq hj hn hw
    (fun z hz => scalar_of_wedge
      (base_free_at_point P J b hp hj hn _ z.rep_nonzero (hw z hz)) (ha z hz))
  refine ⟨c,?_⟩
  intro x hx hz i
  have h := homogeneous_zero_mk ((hq i).sub ((hp i).C_mul c)) x hx
  simp only [map_sub,map_mul,eval_C,sub_eq_zero] at h
  exact h.mp (hc _ hz i)

/-- A scalar relation on W remains valid on the entire geometric closure.
The extension is arbitrary and the scalar comes from the original field. -/
theorem scalar_relation_geometric {L : Type} [Field L] [Algebra K L] {W : Set (Pt K q)}
    {P Q : Fin (q+1) → MvPolynomial (Fin (q+1)) K} {c : K}
    (hd : 0 < d) (hp : ∀ i, (P i).IsHomogeneous d) (hq : ∀ i, (Q i).IsHomogeneous d)
    (hc : ∀ x (hx : x ≠ 0), mk K x hx ∈ W → ∀ i, eval x (Q i) = c * eval x (P i))
    (x : Fin (q+1) → L) (hx : x ≠ 0)
    (hw : mk L x hx ∈ @closure _ (projectiveZariski L q) (baseChangePt L '' W)) (i) :
    aeval x (Q i) = algebraMap K L c * aeval x (P i) := by
  have hs : Q i - C c * P i ∈ supportEquations W := by
    refine ⟨⟨d,hd,(hq i).sub ((hp i).C_mul c)⟩,fun y hy hyW => ?_⟩
    rw [map_sub,map_mul,eval_C,hc _ hy hyW,sub_self]
  have h : aeval x (Q i - C c * P i) = 0 := (geometric_closure_iff W x hx).mp hw _ hs
  rwa [map_sub,map_mul,aeval_C,sub_eq_zero] at h

/-- A tuple nonzero somewhere on W, proportional by a single scalar
to a base-free tuple, is base-free everywhere on the geometric closure. -/
theorem scalar_base_free {W : Set (Pt K q)}
    {P Q : Fin (q+1) → MvPolynomial (Fin (q+1)) K} {c : K}
    (hd : 0 < d) (hp : ∀ i, (P i).IsHomogeneous d) (hq : ∀ i, (Q i).IsHomogeneous d)
    (hc : ∀ x (hx : x ≠ 0), mk K x hx ∈ W → ∀ i, eval x (Q i) = c * eval x (P i))
    (hz : ∃ z ∈ W, (fun i => eval z.rep (Q i)) ≠ 0)
    (x : Fin (q+1) → AlgebraicClosure K) (hx : x ≠ 0)
    (hw : mk _ x hx ∈ @closure _ (projectiveZariski (AlgebraicClosure K) q)
      (baseChangePt (AlgebraicClosure K) '' W))
    (hn : (fun i => aeval x (P i)) ≠ 0) :
    (fun i => aeval x (Q i)) ≠ 0 := by
  obtain ⟨z,hz,hneq⟩ := hz
  have hne : c ≠ 0 := by
    intro h
    apply hneq
    funext i
    rw [hc _ z.rep_nonzero (by rwa [z.mk_rep]),h,zero_mul,Pi.zero_apply]
  have hφ : algebraMap K (AlgebraicClosure K) c ≠ 0 := (map_ne_zero _).mpr hne
  intro bad
  apply hn
  funext i
  exact (mul_eq_zero.mp ((scalar_relation_geometric hd hp hq hc x hx hw i).symm.trans
    (congrFun bad i))).resolve_left hφ

/-- Homogeneous equations tested on any dense family of vectors extend
to the whole support, with no choice of compatible representatives. -/
theorem equation_on_dense {W : Set (Pt K q)}
    (x : Ω → Fin (q+1) → K) (hx : ∀ g, x g ≠ 0)
    (hdense : W ⊆ @closure _ (projectiveZariski K q) (Set.range fun g => mk K (x g) (hx g)))
    {p : MvPolynomial (Fin (q+1)) K} (hp : p.IsHomogeneous d)
    (he : ∀ g, eval (x g) p = 0) :
    ∀ z (hz : z ≠ 0), mk K z hz ∈ W → eval z p = 0 := by
  let _ := projectiveZariski K q
  let F := fun _ : Fin (q+1) => p
  let L := {z : Pt K q | ∀ i, eval z.rep (F i) = (0:K) * eval z.rep (F i)}
  have hc : IsClosed L := scalar_locus_closed F F (fun _ => hp) (fun _ => hp) 0
  have hsub : Set.range (fun g => mk K (x g) (hx g)) ⊆ L := by
    rintro _ ⟨g,rfl⟩ i
    rw [zero_mul]
    exact (homogeneous_zero_mk hp _ _).mpr (he g)
  intro z hz h
  have heq := closure_minimal hsub hc (hdense h) (0 : Fin (q+1))
  rw [zero_mul] at heq
  exact (homogeneous_zero_mk hp _ _).mp heq

/-- The comparison tuple and the original tuple can both be tested
against arbitrary lifts of their common projective image on a dense
family. The multiplier may vanish for the comparison tuple. -/
theorem proportional_on_dense {W : Set (Pt K q)}
    (x y : Ω → Fin (q+1) → K) (hx : ∀ g, x g ≠ 0)
    (hdense : W ⊆ @closure _ (projectiveZariski K q) (Set.range fun g => mk K (x g) (hx g)))
    {P Q : Fin (q+1) → MvPolynomial (Fin (q+1)) K}
    (hp : ∀ i, (P i).IsHomogeneous d) (hq : ∀ i, (Q i).IsHomogeneous d)
    (hn : ∀ z (hz : z ≠ 0), mk K z hz ∈ W → (fun i => eval z (P i)) ≠ 0)
    (ha : ∀ g, ∃ c : K, (fun i => eval (x g) (P i)) = c • y g)
    (hb : ∀ g, ∃ c : K, (fun i => eval (x g) (Q i)) = c • y g) :
    ∀ z (hz : z ≠ 0), mk K z hz ∈ W → ∃ c : K, ∀ i, eval z (Q i) = c * eval z (P i) := by
  intro z hz hw
  apply scalar_of_wedge (hn z hz hw)
  intro i j
  let R := Q i * P j - Q j * P i
  have hR : R.IsHomogeneous (d+d) :=
    ((hq i).mul (hp j)).sub ((hq j).mul (hp i))
  have he (g : Ω) : eval (x g) R = 0 := by
    obtain ⟨a,ea⟩ := ha g
    obtain ⟨b,eb⟩ := hb g
    have ep (k) : eval (x g) (P k) = a * y g k := congrFun ea k
    have eq (k) : eval (x g) (Q k) = b * y g k := congrFun eb k
    simp only [R,map_sub,map_mul,ep,eq,sub_eq_zero]
    ac_rfl
  have h := equation_on_dense x hx hdense hR he z hz hw
  simpa only [R,map_sub,map_mul,sub_eq_zero] using h

end
end MSPN

import MSPN.GraphDescent
import MSPN.ProjectForms

/-!
# Coefficient descent for homogeneous equations and projective tuples

A complete list of Segre monomials of bidegree (R,R) tests equations on
pairs of nonzero vectors. When the space of relations descends to E,
coefficient projections preserve lower-degree equations, including the
vanishing of wedge products that express proportionality.
-/

namespace MSPN.WedgeDescent
open Matrix MvPolynomial
open scoped Classical
noncomputable section

variable {G ι σ K : Type} [Fintype ι] [Fintype σ] [Field K]
  {E : Subfield K} {R d : ℕ} {w : ι → Fin R → σ × σ}
  {x y : G → σ → K} {A : Matrix G ι K}

def wordRows (w : ι → Fin R → σ × σ) (x y : G → σ → K) : Matrix G ι K :=
  Matrix.of fun g i => ∏ r, x g (w i r).1 * y g (w i r).2

def Complete (w : ι → Fin R → σ × σ) : Prop :=
  ∀ a : Fin R → σ × σ, ∃ i, ∃ π : Equiv.Perm (Fin R), w i = a ∘ π

def Descends (E : Subfield K) (A : Matrix G ι K) : Prop :=
  ∀ (l : K →ₗ[E] E) (v : ι → K), A *ᵥ v = 0 → A *ᵥ (fun i => E.subtype (l (v i))) = 0

theorem descends_of_span {τ : Type} (Q : Matrix ι τ E)
    (hq : Submodule.span K (Set.range (Q.map E.subtype).col) = LinearMap.ker A.mulVecLin) :
    Descends E A := by
  intro l v hv
  let U := Submodule.span K (Set.range (Q.map E.subtype).col)
  have hv' : v ∈ U := by unfold U; rw [hq]; exact hv
  clear hv
  have h : ∀ a : K, (fun i => E.subtype (l (a * v i))) ∈ U := by
    induction hv' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      intro a
      have he : (fun i => E.subtype (l (a * (Q.map E.subtype).col j i))) =
          E.subtype (l a) • (Q.map E.subtype).col j := by
        funext i
        change E.subtype (l (a * E.subtype (Q i j))) = E.subtype (l a) * E.subtype (Q i j)
        rw [mul_comm a]
        change E.subtype (l (Q i j • a)) = _
        rw [map_smul, smul_eq_mul, map_mul, mul_comm]
      rw [he]
      exact U.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
    | zero => intro a; simp only [Pi.zero_apply, mul_zero, map_zero]; exact U.zero_mem
    | add v w _ _ hv hw =>
      intro a
      simpa [Pi.add_def, mul_add] using U.add_mem (hv a) (hw a)
    | smul b v _ hv =>
      intro a
      simpa [mul_assoc] using hv (a*b)
  have hm : (fun i => E.subtype (l (v i))) ∈ U := by simpa using h 1
  exact (show _ ∈ LinearMap.ker A.mulVecLin by rw [← hq]; exact hm)

/-- A monomial with a chosen multiplier is one word of the desired length. -/
theorem padded_word (m : σ →₀ ℕ) (hm : d = ∑ i ∈ m.support, m i)
    (hd : d ≤ R) (j : σ) :
    ∃ a : Fin R → σ, ∀ z : σ → K,
      (∏ r, z (a r)) = (∏ i, z i ^ m i) * z j ^ (R-d) := by
  let T := (Σ i, Fin (m i)) ⊕ Fin (R-d)
  have hsum : (∑ i, m i) = d :=
    (m.sum_fintype (fun _ n => n) (by simp)).symm.trans hm.symm
  have hc : Fintype.card (Fin R) = Fintype.card T := by
    simp [T, hsum, Nat.add_sub_of_le hd]
  let e := Fintype.equivOfCardEq hc
  let a : T → σ := Sum.elim Sigma.fst (fun _ => j)
  refine ⟨a ∘ e, fun z => ?_⟩
  refine (Equiv.prod_comp e (fun t => z (a t))).trans ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  simp [a]

theorem last_word (hR : 1 ≤ R) (i k : σ) :
    ∃ a : Fin R → σ, ∀ z : σ → K, (∏ r, z (a r)) = z i * z k ^ (R-1) := by
  obtain ⟨a,ha⟩ := padded_word (K := K) (Finsupp.single i 1) (by simp) hR k
  refine ⟨a, fun z => ?_⟩
  rw [ha, ← Finsupp.prod_fintype _ (fun i n => z i ^ n) (by simp)]
  simp

/-- Both values come from a common row calculation, before and after
applying an E-linear functional to the coefficients. -/
def Encoded (A : Matrix G ι K) (l : K →ₗ[E] E) (f f' : G → K) : Prop :=
  ∃ v : ι → K, A *ᵥ v = f ∧ A *ᵥ (fun i => E.subtype (l (v i))) = f'

variable {l : K →ₗ[E] E} {f f' g g' : G → K}

theorem Encoded.zero (h : Encoded A l f f') (desc : Descends E A)
    (hf : ∀ a, f a = 0) : ∀ a, f' a = 0 := by
  obtain ⟨v,rfl,rfl⟩ := h
  exact fun a => congrFun (desc l v (funext hf)) a

theorem Encoded.sub (hf : Encoded A l f f') (hg : Encoded A l g g') :
    Encoded A l (fun a => f a - g a) (fun a => f' a - g' a) := by
  obtain ⟨v,rfl,rfl⟩ := hf
  obtain ⟨z,rfl,rfl⟩ := hg
  refine ⟨v-z, mulVec_sub _ _ _, ?_⟩
  simpa only [Pi.sub_def, map_sub] using
    (mulVec_sub A (fun i => E.subtype (l (v i))) (fun i => E.subtype (l (z i))))

theorem encoded_sum {τ : Type} (s : Finset τ) (f f' : τ → G → K)
    (h : ∀ m ∈ s, Encoded A l (f m) (f' m)) :
    Encoded A l (fun a => ∑ m ∈ s, f m a) (fun a => ∑ m ∈ s, f' m a) := by
  unfold Encoded at h
  choose! v hv hv' using h
  refine ⟨∑ m ∈ s, v m, ?_, ?_⟩
  · rw [mulVec_sum]
    funext a
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun m hm => congrFun (hv m hm) a
  · have he : (fun i => E.subtype (l ((∑ m ∈ s, v m) i))) =
        ∑ m ∈ s, fun i => E.subtype (l (v m i)) := by funext i; simp
    rw [he, mulVec_sum]
    funext a
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun m hm => congrFun (hv' m hm) a

omit [Fintype σ] in
theorem encoded_word (full : Complete w) (x y : G → σ → K)
    (l : K →ₗ[E] E) (a b : Fin R → σ) (c : K) :
    Encoded (wordRows w x y) l
      (fun g => c * ((∏ r, x g (a r)) * ∏ r, y g (b r)))
      (fun g => E.subtype (l c) * ((∏ r, x g (a r)) * ∏ r, y g (b r))) := by
  obtain ⟨j,π,hπ⟩ := full (fun r => (a r,b r))
  have he (z : K) : wordRows w x y *ᵥ Pi.single j z =
      fun g => z * ((∏ r, x g (a r)) * ∏ r, y g (b r)) := by
    rw [mulVec_single]
    funext g
    change (∏ r, x g (w j r).1 * y g (w j r).2) * z = _
    rw [hπ,mul_comm,← Finset.prod_mul_distrib]
    exact congrArg (z * ·) (Equiv.prod_comp π (fun r => x g (a r) * y g (b r)))
  refine ⟨Pi.single j c, he c,?_⟩
  have hs : (fun i => E.subtype (l ((Pi.single j c : ι → K) i))) = (Pi.single j (E.subtype (l c)) : ι → K) := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  rw [hs,he]

theorem eval_projForm_eq (l : K →ₗ[E] E) (p : MvPolynomial σ K) (z : σ → K) :
    eval z (projForm l p) =
      ∑ m ∈ p.support, E.subtype (l (p.coeff m)) * ∏ i, z i ^ m i := by
  rw [eval_eq']
  simp only [coeff_projForm]
  apply Finset.sum_subset
  · intro m hm
    by_contra ht
    exact (mem_support_iff.mp hm) (by simp [notMem_support_iff.mp ht])
  · intro m _ hm
    rw [← coeff_projForm, notMem_support_iff.mp hm, zero_mul]

theorem encoded_padded (full : Complete w) (x y : G → σ → K)
    (hR : 1 ≤ R) (hd : d ≤ R) (l : K →ₗ[E] E) {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous d) (i j k : σ) :
    Encoded (wordRows w x y) l
      (fun g => eval (x g) p * y g i * (x g j ^ (R-d) * y g k ^ (R-1)))
      (fun g => eval (x g) (projForm l p) * y g i * (x g j ^ (R-d) * y g k ^ (R-1))) := by
  simp only [eval_projForm_eq]
  simp only [eval_eq', Finset.sum_mul]
  apply encoded_sum p.support
    (fun m g => p.coeff m * (∏ r, x g r ^ m r) * y g i * (x g j ^ (R-d) * y g k ^ (R-1)))
    (fun m g => E.subtype (l (p.coeff m)) * (∏ r, x g r ^ m r) * y g i *
      (x g j ^ (R-d) * y g k ^ (R-1)))
  intro m hm
  obtain ⟨a,ha⟩ := padded_word (K := K) m (hp.degree_eq_sum_deg_support hm) hd j
  obtain ⟨b,hb⟩ := last_word (K := K) hR i k
  have h := encoded_word full x y l a b (p.coeff m)
  simp only [ha,hb] at h
  have reorder (c x y z w : K) : c * (x * z * (y * w)) = c * x * y * (z * w) := by
    ac_rfl
  simp_rw [reorder] at h
  exact h

/-- Coefficient projections preserve vanishing on the first vectors,
even when the vectors have coordinates outside E. -/
theorem vanish (full : Complete w) (desc : Descends E (wordRows w x y))
    (hx : ∀ g, x g ≠ 0) (hy : ∀ g, y g ≠ 0) (hR : 1 ≤ R) (hd : d ≤ R)
    (l : K →ₗ[E] E) {p : MvPolynomial σ K} (hp : p.IsHomogeneous d)
    (hv : ∀ g, eval (x g) p = 0) :
    ∀ g, eval (x g) (projForm l p) = 0 := by
  intro g
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hx g)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (hy g)
  have h := (encoded_padded full x y hR hd l hp k j k).zero desc (by simp [hv]) g
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (mul_ne_zero (pow_ne_zero _ hj) (pow_ne_zero _ hk)))).resolve_right hk

/-- The projected tuple satisfies every wedge equation with the original
second vector. No nonvanishing is required of the tuple. -/
theorem wedge (full : Complete w) (desc : Descends E (wordRows w x y))
    (hx : ∀ g, x g ≠ 0) (hy : ∀ g, y g ≠ 0) (hR : 1 ≤ R) (hd : d ≤ R)
    (l : K →ₗ[E] E) {p : σ → MvPolynomial σ K} (hp : ∀ i, (p i).IsHomogeneous d)
    (hv : ∀ g i j, eval (x g) (p i) * y g j = eval (x g) (p j) * y g i) :
    ∀ g i j, eval (x g) (projForm l (p i)) * y g j =
      eval (x g) (projForm l (p j)) * y g i := by
  intro g i j
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (hx g)
  obtain ⟨b,hb⟩ := Function.ne_iff.mp (hy g)
  have e := (encoded_padded full x y hR hd l (hp i) j a b).sub
    (encoded_padded full x y hR hd l (hp j) i a b)
  have h := e.zero desc (fun t => by rw [hv t i j,sub_self]) g
  rw [← sub_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)))

/-- For every coefficient projection the evaluated tuple belongs to the
same line, with the scalar zero allowed both before and after projection. -/
theorem proportional (full : Complete w) (desc : Descends E (wordRows w x y))
    (hx : ∀ g, x g ≠ 0) (hy : ∀ g, y g ≠ 0) (hR : 1 ≤ R) (hd : d ≤ R)
    (l : K →ₗ[E] E) {p : σ → MvPolynomial σ K} (hp : ∀ i, (p i).IsHomogeneous d)
    (hv : ∀ g, ∃ c : K, (fun i => eval (x g) (p i)) = c • y g) :
    ∀ g, ∃ c : K, (fun i => eval (x g) (projForm l (p i))) = c • y g := by
  have hw (g : G) (i j : σ) : eval (x g) (p i) * y g j = eval (x g) (p j) * y g i := by
    obtain ⟨c,hc⟩ := hv g
    have he (a : σ) : eval (x g) (p a) = c * y g a := congrFun hc a
    rw [he,he,mul_right_comm]
  intro g
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hy g)
  refine ⟨eval (x g) (projForm l (p j)) / y g j, ?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact (eq_div_iff hj).mpr (wedge full desc hx hy hR hd l hp hw g i j)

end
end MSPN.WedgeDescent

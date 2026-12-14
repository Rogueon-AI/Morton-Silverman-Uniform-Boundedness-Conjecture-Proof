import MSPN.WedgeDescent

/-!
# Transport of descended graph equations

Row tests are invariant under relabeling, nonzero changes of representatives,
and surjective reparametrizations of the set of graph points.
-/

namespace MSPN.WedgeDescent
open Matrix Projectivization
open scoped Classical
noncomputable section

variable {G ι σ K : Type} [Fintype ι] [Field K]
  {E : Subfield K} {R : ℕ} {w : ι → Fin R → σ × σ}
  {x y : G → σ → K}

section Transport

variable {τ : Type}

def reindexWord (w : ι → Fin R → σ × σ) (e : σ ≃ τ) : ι → Fin R → τ × τ :=
  fun i r => (e (w i r).1, e (w i r).2)

omit [Fintype ι] in
theorem Complete.reindex (h : Complete w) (e : σ ≃ τ) :
    Complete (reindexWord w e) := by
  intro a
  obtain ⟨j,π,hπ⟩ := h (fun r => (e.symm (a r).1,e.symm (a r).2))
  exact ⟨j,π,by funext r; simp [reindexWord,hπ]⟩

theorem Descends.reindex (h : Descends E (wordRows w x y)) (e : σ ≃ τ) :
    Descends E (wordRows (reindexWord w e) (fun g => x g ∘ e.symm) (fun g => y g ∘ e.symm)) := by
  simpa [wordRows, reindexWord] using h

theorem Descends.rescale (h : Descends E (wordRows w x y)) {x' y' : G → σ → K}
    (hx : ∀ g, ∃ a : K, a ≠ 0 ∧ x' g = a • x g)
    (hy : ∀ g, ∃ b : K, b ≠ 0 ∧ y' g = b • y g) :
    Descends E (wordRows w x' y') := by
  have he (v : ι → K) : wordRows w x' y' *ᵥ v = 0 ↔ wordRows w x y *ᵥ v = 0 := by
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro g
    obtain ⟨a,ha,hxg⟩ := hx g
    obtain ⟨b,hb,hyg⟩ := hy g
    have hg (i : ι) : wordRows w x' y' g i = (a*b)^R * wordRows w x y g i := by
      simp only [wordRows, of_apply,hxg,hyg,Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_mul_mul_comm a _ b _, Finset.prod_mul_distrib]
      simp [mul_pow]
    simp only [mulVec, dotProduct, hg, Pi.zero_apply, mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ (mul_ne_zero ha hb)))
  exact fun l v hv => (he _).mpr (h l v ((he _).mp hv))

theorem Descends.pullback {G' : Type} (h : Descends E (wordRows w x y)) (f : G' → G)
    (hf : Function.Surjective f) :
    Descends E (wordRows w (x ∘ f) (y ∘ f)) := by
  intro l v hv
  have he : wordRows w x y *ᵥ v = 0 := by
    funext g
    obtain ⟨g,rfl⟩ := hf g
    exact congrFun hv g
  exact funext fun g => congrFun (h l v he) (f g)

omit [Fintype ι] in
theorem rep_rescales {z : σ → K} (hz : z ≠ 0) {p : Projectivization K (σ → K)}
    (hp : mk K z hz = p) : ∃ c : K, c ≠ 0 ∧ p.rep = c • z := by
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' K _ _ p.rep_nonzero hz).mp (p.mk_rep.trans hp.symm)
  refine ⟨c,?_,hc.symm⟩
  intro h
  rw [h,zero_smul] at hc
  exact p.rep_nonzero hc.symm

/-- Pass to any prescribed projective points represented by the evaluation
vectors, then take their chosen representatives. -/
theorem Descends.representatives (h : Descends E (wordRows w x y))
    (hx : ∀ g, x g ≠ 0) (hy : ∀ g, y g ≠ 0)
    (p q : G → Projectivization K (σ → K))
    (hp : ∀ g, mk K (x g) (hx g) = p g)
    (hq : ∀ g, mk K (y g) (hy g) = q g) :
    Descends E (wordRows w (fun g => (p g).rep) (fun g => (q g).rep)) :=
  h.rescale (fun g => rep_rescales (hx g) (hp g)) (fun g => rep_rescales (hy g) (hq g))

end Transport

end
end MSPN.WedgeDescent

namespace MSPN.GraphPattern
open WedgeDescent OAI.NumberTheory.Vojta.Geometry Module
open scoped Classical

/-- Direct passage from a graph code to stability under every coefficient
projection, in a single common basis for both coordinates. -/
theorem code_descends {J : ℕ} (P : GraphPattern J) {X I : Type} {u : Ultrafilter I}
    {F : I → Type} [∀ i, Field (F i)] (G : Set (X × X))
    {V : Submodule (Ultrafield u F) (X → Ultrafield u F)}
    (b : Module.Basis (Fin P.h) (Ultrafield u F) V)
    {c : Fin P.size → Ultrafield u F}
    (full : P.Complete)
    (hd : finrank (Ultrafield u F) (P.equations G b) = P.t)
    (hc : P.IsGraphCode G b c) :
    let S := Subfield.closure (codeRatios u (P.realized c))
    ∃ e : Module.Basis (Fin P.h) (Ultrafield u F) V,
      Descends S (wordRows P.word
        (fun g : G => fun i => (e i).val g.val.1)
        (fun g : G => fun i => (e i).val g.val.2)) := by
  obtain ⟨e,Q,hQ⟩ := P.code_equation_generators G b full hd hc
  exact ⟨e,descends_of_span (A := P.evaluations G e) Q hQ⟩

/-- The coordinate count need only agree with the projective dimension by
an equivalence. The output basis is indexed by the new coordinate type. -/
theorem code_descends_reindex {J : ℕ} (P : GraphPattern J) {X I : Type} {u : Ultrafilter I}
    {F : I → Type} [∀ i, Field (F i)] (G : Set (X × X))
    {V : Submodule (Ultrafield u F) (X → Ultrafield u F)}
    (b : Module.Basis (Fin P.h) (Ultrafield u F) V)
    {c : Fin P.size → Ultrafield u F}
    (full : P.Complete)
    (hd : finrank (Ultrafield u F) (P.equations G b) = P.t)
    (hc : P.IsGraphCode G b c) {τ : Type} (e : Fin P.h ≃ τ) :
    let S := Subfield.closure (codeRatios u (P.realized c))
    ∃ B : Module.Basis τ (Ultrafield u F) V,
      WedgeDescent.Complete (reindexWord P.word e) ∧
      Descends S (wordRows (reindexWord P.word e)
        (fun g : G => fun i => (B i).val g.val.1)
        (fun g : G => fun i => (B i).val g.val.2)) := by
  obtain ⟨B,hB⟩ := P.code_descends G b full hd hc
  refine ⟨B.reindex e,(show WedgeDescent.Complete P.word from full).reindex e,?_⟩
  simpa only [Module.Basis.reindex_apply,Function.comp_def] using hB.reindex e

end MSPN.GraphPattern

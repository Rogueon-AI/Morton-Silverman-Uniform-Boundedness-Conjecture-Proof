import MSPN.WedgeDescent

/-!
# Projective consequences of descent of the graph equations

The two laws hold for every representative of every point of the first
projection, independently of how the rows of the graph are scaled.
-/
namespace MSPN
open MvPolynomial Projectivization WedgeDescent

variable {K : Type} [Field K] {q : ℕ}

structure ProjectionLaws (E : Subfield K) (W : Set (Pt K q))
    (P : Fin (q+1) → MvPolynomial (Fin (q+1)) K) (R : ℕ) : Prop where
  vanish : ∀ (p : MvPolynomial (Fin (q+1)) K) (d : ℕ), d ≤ R → p.IsHomogeneous d →
    (∀ x (hx : x ≠ 0), Projectivization.mk K x hx ∈ W → eval x p = 0) →
    ∀ l : K →ₗ[E] E, ∀ x (hx : x ≠ 0), Projectivization.mk K x hx ∈ W → eval x (projForm l p) = 0
  scalar : ∀ l : K →ₗ[E] E, ∀ x (hx : x ≠ 0), Projectivization.mk K x hx ∈ W →
    ∃ c : K, ∀ i, eval x (projForm l (P i)) = c * eval x (P i)

/-- A complete system of graph words whose relation space descends to E
implies both laws for any degree-d presentation of the graph map. -/
theorem ProjectionLaws.of_graph {G ι : Type} [Fintype ι] {R d : ℕ} {E : Subfield K}
    {W : Set (Pt K q)} {P : Fin (q+1) → MvPolynomial (Fin (q+1)) K}
    {g : Pt K q → Pt K q}
    (w : ι → Fin R → Fin (q+1) × Fin (q+1)) (x y : G → Fin (q+1) → K)
    (desc : Descends E (wordRows w x y)) (full : Complete w)
    (hR : 1 ≤ R) (hd : d ≤ R) (hP : ∀ i, (P i).IsHomogeneous d)
    (hx : ∀ z, x z ≠ 0) (hy : ∀ z, y z ≠ 0)
    (hW : Set.range (fun z => Projectivization.mk K (x z) (hx z)) = W)
    (hg : ∀ z, g (Projectivization.mk K (x z) (hx z)) = Projectivization.mk K (y z) (hy z))
    (ha : ∀ v (hv : v ≠ 0), Projectivization.mk K v hv ∈ W →
      ∃ h : (fun j => eval v (P j)) ≠ 0, g (Projectivization.mk K v hv) = Projectivization.mk K _ h) :
    ProjectionLaws E W P R := by
  have mem (z : G) : Projectivization.mk K (x z) (hx z) ∈ W := hW ▸ Set.mem_range_self z
  have lift (v : Fin (q+1) → K) (hv : v ≠ 0) (hm : Projectivization.mk K v hv ∈ W) :
      ∃ (z : G) (a : K), a • x z = v := by
    rw [← hW] at hm
    obtain ⟨z,hz⟩ := hm
    exact ⟨z,(mk_eq_mk_iff' _ _ _ hv (hx z)).mp hz.symm⟩
  constructor
  · intro p e he hp hh l v hv hm
    obtain ⟨z,a,rfl⟩ := lift v hv hm
    have hz := WedgeDescent.vanish full desc hx hy hR he l hp
      (fun t => hh _ (hx t) (mem t)) z
    rw [eval_homogeneous_smul (projForm_homogeneous l hp),hz,mul_zero]
  · intro l v hv hm
    obtain ⟨z,a,rfl⟩ := lift v hv hm
    have equiv (t : G) : ∃ c : K, (fun i => eval (x t) (P i)) = c • y t := by
      obtain ⟨hn,h⟩ := ha _ (hx t) (mem t)
      obtain ⟨c,hc⟩ := (mk_eq_mk_iff' _ _ _ hn (hy t)).mp (h.symm.trans (hg t))
      exact ⟨c,hc.symm⟩
    obtain ⟨b,hb⟩ := WedgeDescent.proportional full desc hx hy hR hd l hP equiv z
    obtain ⟨hn,h⟩ := ha _ (hx z) (mem z)
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' _ _ _ (hy z) hn).mp ((hg z).symm.trans h)
    refine ⟨b * c, fun i => ?_⟩
    have eb : eval (x z) (projForm l (P i)) = b * y z i := congrFun hb i
    have ec : c * eval (x z) (P i) = y z i := congrFun hc i
    rw [eval_homogeneous_smul (projForm_homogeneous l (hP i)),
      eval_homogeneous_smul (hP i),eb,← ec]
    ac_rfl

end MSPN

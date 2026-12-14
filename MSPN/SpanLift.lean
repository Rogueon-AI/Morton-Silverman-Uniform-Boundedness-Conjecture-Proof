import MSPN.SpanMap
import MSPN.RawLift

/-!
# The polarized lift on the linear span

The defining equations include the transverse components of the image
tuple. Their vanishing over extensions forces the compressed tuple to
be base-point free everywhere on that subscheme.
-/
namespace MSPN
open MvPolynomial Set Projectivization
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K L : Type} [Field K] [Field L] {q N d R m n : ℕ}

namespace SpanMap

variable (T : SpanMap K q N)

theorem scalar_inj (φ : K →+* L) {x : Fin (q+1) → L} (hx : x ≠ 0) :
    (fun i => eval₂ φ x (linearForms T.A i)) ≠ 0 := by
  intro h
  have hz (i : Fin (N+1)) : ∑ j, φ (T.A (Pi.single j 1) i) * x j = 0 := by
    have hi : eval₂ φ x (linearForms T.A i) = 0 := congrFun h i
    rwa [eval₂_linearForms] at hi
  apply hx
  funext i
  have coeff (j : Fin (q+1)) :
      ∑ k, T.B (Pi.single k 1) i * T.A (Pi.single j 1) k = (Pi.single j 1 : _ → K) i := by
    have he : eval₂ (RingHom.id K) (T.A (Pi.single j 1)) (linearForms T.B i) =
        (Pi.single j 1 : _ → K) i :=
      (eval_linearForms T.B _ i).trans (congrFun (T.left _) i)
    rwa [eval₂_linearForms] at he
  have hsum : ∑ k, φ (T.B (Pi.single k 1) i) *
      (∑ j, φ (T.A (Pi.single j 1) k) * x j) = 0 := by simp [hz]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.sum_mul, ← map_sum, coeff] at hsum
  simpa [Pi.single_apply] using hsum

def pull (p : MvPolynomial (Fin (N+1)) K) :=
  bind₁ (linearForms T.A) p

theorem eval_pull (x) (p : MvPolynomial (Fin (N+1)) K) :
    eval x (T.pull p) = eval (T.A x) p := by
  have h : eval x (T.pull p) = eval (fun i => eval x (linearForms T.A i)) p :=
    eval₂Hom_bind₁ (RingHom.id K) x _ p
  simpa using h

theorem pull_hom {p : MvPolynomial (Fin (N+1)) K} (hp : p.IsHomogeneous d) :
    (T.pull p).IsHomogeneous d := by
  have h := hp.aeval _ (linearForms_homogeneous T.A)
  rw [one_mul] at h
  exact h

theorem compress {W : Set (Pt K N)} {g : Pt K N → Pt K N}
    (hc : T.Covers W) (hg : Presented d g) (hm : MapsTo g W W)
    (J : Fin m → MvPolynomial (Fin (N+1)) K)
    (hJ : ∀ j, (J j).IsHomogeneous n)
    (he : ∀ x (hx : x ≠ 0), Projectivization.mk K x hx ∈ W ↔ ∀ j, eval x (J j) = 0)
    (hn : n ≤ R) (hd : d ≤ R) :
    Nonempty (RawForms (T.emb ⁻¹' W) (T.inv ∘ g ∘ T.emb) d R) := by
  obtain ⟨P,hP,base,act⟩ := hg
  let U := fun i => T.pull (P i)
  let V := fun i => bind₁ U (linearForms T.B i)
  let Z := fun i => U i - bind₁ V (linearForms T.A i)
  have hU : ∀ i, (U i).IsHomogeneous d := fun i => T.pull_hom (hP i)
  have hV (i) : (V i).IsHomogeneous d := by
    have h := (linearForms_homogeneous T.B i).aeval U hU
    rw [mul_one] at h
    exact h
  have hZ (i) : (Z i).IsHomogeneous d := by
    have h := (linearForms_homogeneous T.A i).aeval V hV
    rw [mul_one] at h
    exact (hU i).sub h
  have evU (x : Fin (q+1) → K) :
      (fun i => eval x (U i)) = (fun i => eval (T.A x) (P i)) :=
    funext fun _ => T.eval_pull x _
  have evV (x : Fin (q+1) → K) :
      (fun i => eval x (V i)) = T.B (fun i => eval x (U i)) := by
    funext i
    exact (show eval x (V i) = eval (fun j => eval x (U j)) (linearForms T.B i) from
      eval₂Hom_bind₁ (RingHom.id K) x _ _).trans (eval_linearForms _ _ _)
  have hact {x} {hx : x ≠ 0} (h : Projectivization.mk K x hx ∈ T.emb ⁻¹' W) :
      ∃ hz : (fun i => eval x (U i)) ≠ 0,
        g (T.emb (Projectivization.mk K x hx)) = Projectivization.mk K _ hz ∧
        T.A (T.B (fun i => eval x (U i))) = (fun i => eval x (U i)) := by
    have h' := hm h
    rw [T.emb_mk] at h' ⊢
    rw [evU]
    obtain ⟨hz,ha⟩ := act _ (T.nz hx)
    rw [ha] at h'
    exact ⟨hz,ha,T.covers_vector hc h'⟩
  let e := (Fintype.equivFin (Fin m ⊕ Fin (N+1))).symm
  let J' := Sum.elim (fun j => T.pull (J j)) Z
  let b := Sum.elim (fun _ : Fin m => n) (fun _ : Fin (N+1) => d)
  refine ⟨⟨_,b ∘ e,V,J' ∘ e,hV,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    simp only [Function.comp_apply]
    cases e i with
    | inl j => exact T.pull_hom (hJ j)
    | inr j => exact hZ j
  · intro i
    simp only [Function.comp_apply]
    cases e i with
    | inl _ => exact hn
    | inr _ => exact hd
  · intro x hx hj hz
    let φ := algebraMap K (AlgebraicClosure K)
    let y := fun j => eval₂ φ x (linearForms T.A j)
    apply base _ y (T.scalar_inj φ hx)
    funext i
    have hi : aeval x (Z i) = 0 := by
      have h := hj (e.symm (Sum.inr i))
      rw [Function.comp_apply,e.apply_symm_apply] at h
      exact h
    dsimp only [Z] at hi
    rw [map_sub,sub_eq_zero] at hi
    have h0 : aeval x (bind₁ V (linearForms T.A i)) =
        eval₂ φ (fun j => aeval x (V j)) (linearForms T.A i) :=
      eval₂Hom_bind₁ φ x V _
    have hy : aeval x (U i) = eval₂ φ y (P i) := eval₂Hom_bind₁ φ x _ _
    rw [← hy,hi,h0,hz,eval₂_linearForms]
    simp
  · intro x hx
    constructor
    · intro h i
      obtain ⟨_,_,eq⟩ := hact h
      rw [Function.comp_apply]
      cases e i with
      | inl j =>
        change eval x (T.pull (J j)) = _
        rw [eval_pull]
        rw [mem_preimage,T.emb_mk] at h
        exact (he _ _).mp h j
      | inr i =>
        have hh : eval x (bind₁ V (linearForms T.A i)) =
            eval (fun j => eval x (V j)) (linearForms T.A i) :=
          eval₂Hom_bind₁ (RingHom.id K) x _ _
        change eval x (U i - bind₁ V (linearForms T.A i)) = _
        rw [map_sub,hh,eval_linearForms,evV,eq,sub_self]
    · intro h
      rw [mem_preimage,T.emb_mk,he]
      intro j
      have hh := h (e.symm (Sum.inl j))
      rw [Function.comp_apply,e.apply_symm_apply] at hh
      exact (T.eval_pull x (J j)).symm.trans hh
  · intro x hx h
    obtain ⟨hz,ha,eq⟩ := hact h
    rw [evV]
    have hn' : T.B (fun i => eval x (U i)) ≠ 0 := by
      intro hh
      rw [hh,map_zero] at eq
      exact hz eq.symm
    refine ⟨hn',T.emb_inj ?_⟩
    rw [Function.comp_apply,Function.comp_apply,T.inverse_on hc (hm h),ha,T.emb_mk]
    exact (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,(one_smul _ _).trans eq⟩
  · intro x hx
    rw [mem_preimage,Function.comp_apply,Function.comp_apply,T.inverse_on hc (hm hx)]
    exact hm hx

end SpanMap

namespace SpanMap

variable {D : ℕ} {s : ∀ i, Large N d D i} (T : SpanMap (LimitField s) q N)

theorem raw (C : Core s) (hc : T.Covers C.W)
    (hn : C.deg ≤ R) (hd : d^C.period ≤ R) :
    ∃ L : RawLift C q R, L.X = T.emb ⁻¹' C.W ∧ L.ν = T.emb ∧
      L.g = T.inv ∘ C.g^[C.period] ∘ T.emb := by
  obtain ⟨F⟩ := T.compress hc (C.presented.iterate C.period) C.mapsTo_component
    C.eqs C.homogeneous C.equations hn hd
  have hi := C.irreducible.image T.inv (T.continuous_inv hc)
  rw [T.inv_image hc] at hi
  refine ⟨⟨_,_,T.emb,C.closed.preimage T.continuous,hi,T.lift hc C.closed C.irreducible,
    T.segre _,?_,?_,F⟩,rfl,rfl,rfl⟩
  · intro y
    exact (Set.finite_singleton (T.inv y)).subset fun x hx =>
      (T.inverse x).symm.trans (congrArg T.inv hx.2)
  · intro x hx
    exact T.inverse_on hc (C.mapsTo_component hx)

end SpanMap
end
end MSPN

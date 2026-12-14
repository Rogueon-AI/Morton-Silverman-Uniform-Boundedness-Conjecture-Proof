import MSPN.ProjectedSystem
import MSPN.GraphProjections

/-!
# Descending a polarized map to a subfield

We add the differences Qᵢ − cPᵢ to the defining equations before projecting
them. Thus proportionality on rational points also gives base-freeness on
geometric points cut out by the new equations.
-/
namespace MSPN
open MvPolynomial Projectivization OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {d : ℕ}

theorem Polarization.of_projections {I : Type} {u : Ultrafilter I}
    {F : I → Type} [∀ i, Field (F i)] {q t : ℕ}
    {W : Set (Pt (Ultrafield u F) q)}
    {g : Pt (Ultrafield u F) q → Pt (Ultrafield u F) q}
    {S : Set (Ultrafield u F)} {b : Fin t → ℕ}
    (P : Fin (q+1) → MvPolynomial (Fin (q+1)) (Ultrafield u F))
    (J : Fin t → MvPolynomial (Fin (q+1)) (Ultrafield u F))
    (hP : ∀ i, (P i).IsHomogeneous d) (hJ : ∀ j, (J j).IsHomogeneous (b j))
    {R : ℕ} (hd : d ≤ R) (hb : ∀ j, b j ≤ R)
    (hW : @IsIrreducible _ (projectiveZariski (Ultrafield u F) q) W)
    (law : ProjectionLaws (Subfield.closure S) W P R)
    (hn : ∀ x : Fin (q+1) → AlgebraicClosure (Ultrafield u F), x ≠ 0 →
      (∀ j, aeval x (J j) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (he : ∀ x (hx : x ≠ 0), Projectivization.mk _ x hx ∈ W ↔ ∀ j, eval x (J j) = 0)
    (ha : ∀ x (hx : x ≠ 0), Projectivization.mk _ x hx ∈ W →
      ∃ h : (fun j => eval x (P j)) ≠ 0,
        g (Projectivization.mk _ x hx) = Projectivization.mk _ _ h)
    (hm : Set.MapsTo g W W) :
    Nonempty (Polarization W g S d) := by
  let E := Subfield.closure S
  obtain ⟨l,c,hc,hval⟩ := projected_scalar E hW P J b hP hJ hn
    (fun x hx => (he x hx).mp) (fun x hx h => (ha x hx h).choose) law.scalar
  let Q := fun i => projForm l (P i)
  let A := Sum.elim J (fun i => Q i - C c * P i)
  let a := Sum.elim b (fun _ : Fin (q+1) => d)
  have hA : ∀ i, (A i).IsHomogeneous (a i) := by
    rintro (j|i)
    · exact hJ j
    · exact (projForm_homogeneous l (hP i)).sub ((hP i).C_mul c)
  have leA : ∀ i, a i ≤ R := Sum.rec hb (fun _ => hd)
  have hz : ∀ i, ∀ x (hx : x ≠ 0), Projectivization.mk _ x hx ∈ W → eval x (A i) = 0 := by
    rintro (j|i) x hx h
    · exact (he x hx).mp h j
    · change eval x (projForm l (P i) - C c * P i) = 0
      rw [map_sub,map_mul,eval_C,hval x hx h,sub_self]
  obtain ⟨n,B,a',hB,coeff,src,recover⟩ := projected_system E A a hA
  refine Polarization.of_coefficients Q B (fun i => projForm_homogeneous _ (hP i)) hB
    (fun i => projForm_coeffs _ _) coeff ?_ ?_ ?_ hm
  · intro x hx hzero hbad
    have h := recover _ x hzero
    apply hn x hx (fun j => h (.inl j))
    funext i
    have hh : aeval x (Q i - C c * P i) = 0 := h (.inr i)
    rw [map_sub,map_mul,aeval_C,show aeval x (Q i) = 0 from congrFun hbad i,
      zero_sub, neg_eq_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left ((map_ne_zero _).mpr hc)
  · intro x hx
    constructor
    · intro hw i
      obtain ⟨j,u',hh⟩ := src i
      rw [hh]
      exact law.vanish _ _ (leA j) (hA j) (hz j) u' x hx hw
    · intro h
      apply (he x hx).mpr
      intro j
      have h' := recover (Ultrafield u F) x (fun i => by rw [aeval_eq_eval]; exact h i)
      rw [← aeval_eq_eval]
      exact h' (.inl j)
  · intro x hx hw
    obtain ⟨hnz,hg⟩ := ha x hx hw
    have eq : (fun i => eval x (Q i)) = c • (fun i => eval x (P i)) :=
      funext (hval x hx hw)
    have hv : (fun i => eval x (Q i)) ≠ 0 := eq.symm ▸ smul_ne_zero hc hnz
    refine ⟨hv,hg.trans ?_⟩
    exact ((mk_eq_mk_iff' _ _ _ _ _).mpr ⟨c,eq.symm⟩).symm

end
end MSPN

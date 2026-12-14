import MS.Sample
import MS.Orbit

/-! Uniformity in the order of quantifiers of the argument in §10. -/
namespace Morton
open MortOrbit
noncomputable section

variable {R I : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {P : I → Type*} [∀ i, DecidableEq (P i)]

/-- We allow both the intermediate field and its place set to vary with
the sample. The degree bound on the exceptional equation and the additive
constant have to work for the whole family, once m is fixed. -/
def Realizable (f : (i : I) → P i → P i) (h : (i : I) → P i → R)
    (H : I → R) (d : ℕ) (A B J logD : R) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ e : ℕ, ∃ C : R, ∀ (i : I) (t : ℕ) (η : R),
    1 ≤ t → 0 < η → η ≤ 1 → ∀ S : Finset (P i), (∀ p ∈ S, h i p ≤ η * H i) →
    ∃ (K ν : Type) (_ : Field K) (T : Finset (P i)),
      Nonempty (Sample K ν S T (f i) d t m e B A (H i) η (t * logD) C J)

def BoundedPart (h : (i : I) → P i → R) (H : I → R) : Prop :=
  ∀ X : R, ∃ N : ℕ, ∀ i, H i ≤ X → ∀ S : Finset (P i),
    (∀ p ∈ S, h i p ≤ H i) → S.card ≤ N

def Conclusion (f : (i : I) → P i → P i) (h : (i : I) → P i → R)
    (H : I → R) (d : ℕ) : Prop :=
  ∃ η : R, 0 < η ∧ η ≤ 1 ∧ ∃ L : ℕ,
    (∀ i, ∀ S : Finset (P i), (∀ p ∈ S, h i p ≤ η * H i) → S.card ≤ L) ∧
    ∀ i, (∀ p, Preperiodic (f i) p ↔ h i p = 0) ∧
      (∃ S : Finset (P i), S.card ≤ L ∧ ∀ p, p ∈ S ↔ Preperiodic (f i) p) ∧
      (∀ p, ¬Preperiodic (f i) p → (η / (d : R)^L) * H i < h i p)

theorem uniform (f : (i : I) → P i → P i) (h : (i : I) → P i → R)
    (H : I → R) (d : ℕ) (hd : 2 ≤ d)
    (arch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R))
    (root : ∀ x : R, 0 ≤ x → ∃ s : R, 0 ≤ s ∧ s^2 = x)
    (hH : ∀ i, 1 ≤ H i) (hnn : ∀ i p, 0 ≤ h i p)
    (hscale : ∀ i p, h i (f i p) = (d : R) * h i p)
    (A B J logD : R) (hlog : 0 ≤ logD)
    (northcott : BoundedPart h H) (data : Realizable f h H d A B J logD) :
    Conclusion f h H d := by
  let r : R := 4 * ((2*d+1 : ℕ) : R) * ((d : R) + 1)
  have hr : 0 < r := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) one_pos)
  let a := r⁻¹
  have ha : 0 < a := inv_pos.mpr hr
  have ha' : r * a ≤ 1 := (mul_inv_cancel₀ hr.ne').le
  obtain ⟨m,c,ρ,b,η,t,logM,hm,hc,hc2,hρ,hb,hη,hη1,ht,hl,budget,err,gap⟩ :=
    MortParameters.exists_parameters arch hd ha A B logD
  subst logM
  obtain ⟨e,C,hs⟩ := data m hm
  obtain ⟨N,hn⟩ := northcott (max (4 * (1 + J)) C)
  let L := max N (max (max (4*d) (d^t)) (8*(d+1)*max (e+1) (2^m*e)))
  have small : ∀ i, ∀ S : Finset (P i), (∀ p ∈ S, h i p ≤ η * H i) → S.card ≤ L := by
    intro i S hS
    by_cases hlow : H i ≤ max (4 * (1 + J)) C
    · apply le_trans _ (le_max_left _ _)
      apply hn i hlow S
      intro p hp
      exact (hS p hp).trans (mul_le_of_le_one_left (zero_le_one.trans (hH i)) hη1)
    obtain ⟨K,ν,inst,T,⟨W⟩⟩ := hs i t η ht hη hη1 S hS
    have hbig := le_of_not_ge hlow
    apply le_trans _ (le_max_right _ _)
    exact W.bound root hd ht hm (hH i) (mul_nonneg (Nat.cast_nonneg _) hlog)
      ((le_max_left _ _).trans hbig) ((le_max_right _ _).trans hbig)
      ha ha' hb hρ hc hc2 budget err gap
  refine ⟨η,hη,hη1,L,small,fun i => ?_⟩
  obtain ⟨hz,he,hw⟩ := MortOrbit.family f h H d L η hd hη hH hnn hscale small i
  exact ⟨hz,he,fun p hp => MortOrbit.normalize hd (hw p hp)⟩

end
end Morton

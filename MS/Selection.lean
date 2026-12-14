import MS.Transfer
import MS.Discriminant

/-! Choose a field from the actual sample. No bounded discriminant
assumption is imposed on the original field. -/
namespace Morton
open MortBasis MortAbsolute Interpolation NumberField Height Finset Transfer
open scoped Classical
noncomputable section
variable {d D : ℕ} {A B η : ℝ}

variable {K : Type} [Field K] [NumberField K]
lemma projection_bound (a b : ℕ → K) (i j : CoeffIndex d) :
    logHeight₁ (coeffVector d a b i / coeffVector d a b j) / Module.finrank ℚ K ≤
      coefficientHeight d a b := by
  unfold coefficientHeight
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [logHeight₁_div_eq_logHeight]
  have he : ![coeffVector d a b i,coeffVector d a b j] =
      coeffVector d a b ∘ ![i,j] := by ext k; fin_cases k <;> rfl
  rw [he]
  exact logHeight_comp_le _ _

lemma coord_height (p : Option K) :
    logHeight₁ (lift p).1 / Module.finrank ℚ K = ordinary p := by
  cases p with
  | none => simp [lift,ordinary]
  | some x => rfl

lemma choose_field (i : System d D) (hd : 2 ≤ d) (S T : Finset i.Points)
    (hs : S ⊆ T) (hf : ∀ p ∈ S, i.f p ∈ T)
    (hB : 0 ≤ B) (heta : η ≤ 1)
    (it : ∀ p ∈ T, ∀ n : ℕ, i.g (i.f^[n] p) ≤ B * i.H + (d:ℝ)^n * d * η * i.H)
    :
    Nonempty (Descent S T i.f d D (10 * (D : ℝ)^5 * (B + d)) B i.H η) := by
  let z := coeffVector d i.best.a i.best.b
  have hsy : Sylvester (d-1) (pair d i.best.a i.best.b) := by
    rw [i.best.rep]
    exact i.best.M.sylvester i.F.sylvester
  have hz : z ≠ 0 := OneStep.coeff_ne (by omega : 1 ≤ d) hsy
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
  change z k ≠ 0 at hk
  let ratios := univ.image (fun j => z j / z k)
  let G := ratios ∪ T.image (fun p => (lift p).1)
  let X := (B + d) * i.H
  have hh : 1 ≤ i.H := i.best.one_le
  have hd' : 1 ≤ (d : ℝ) := by rw [← Nat.cast_one,Nat.cast_le]; omega
  have hX : i.H ≤ X := le_mul_of_one_le_left (zero_le_one.trans hh)
    (hd'.trans (le_add_of_nonneg_left hB))
  have hG (x : i.K) (hx : x ∈ G) : logHeight₁ x / Module.finrank ℚ i.K ≤ X := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (projection_bound i.best.a i.best.b j k).trans
        ((le_add_of_nonneg_left zero_le_one).trans hX)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      rw [coord_height]
      have h := it p hp 0
      rw [Function.iterate_zero_apply,pow_zero,one_mul] at h
      apply le_trans h
      unfold X
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Nat.cast_nonneg _) heta) (zero_le_one.trans hh))
  obtain ⟨E,nf,hem,hD,hram⟩ := MortDiscriminant.generated_field i.degree G (hh.trans hX) hG
  let _ := nf
  unfold X at hram
  rw [← mul_assoc] at hram
  have hv (p : i.Points) (hp : p ∈ T) : (lift p).1 ∈ E :=
    hem _ (mem_union_right _ (mem_image_of_mem _ hp))
  have hw (p : i.Points) : (lift p).2 ∈ E := by
    cases p with
    | none => exact E.zero_mem
    | some _ => exact E.one_mem
  let Y : i.Points → E × E := fun p =>
    if h : p ∈ T then (⟨_,hv p h⟩,⟨_,hw p⟩) else (0,0)
  have hY (p) (hp : p ∈ T) : up i.K (Y p) = lift p := by
    rw [show Y p = (⟨_,hv p hp⟩,⟨_,hw p⟩) by simp [Y,hp]]
    rfl
  let ratio (j : CoeffIndex d) : E :=
    ⟨z j / z k, hem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))⟩
  let w (b : Bool) (n : ℕ) : E := if hn : n < d+1 then ratio (b,⟨n,hn⟩) else 0
  apply descend i S T hs hf E hD hram it Y hY (inv_ne_zero hk) (w false) (w true)
  rintro ⟨b,n⟩
  have he : coeffVector d (w false) (w true) (b,n) = ratio (b,n) := by
    cases b <;> simp [coeffVector,w] <;> intro h <;> omega
  rw [he]
  change z (b,n) / z k = (z k)⁻¹ * z (b,n)
  rw [div_eq_mul_inv,mul_comm]

open OAI.NumberTheory.Vojta.Unbounded

/-- End of the deduction from the precise higher abc statement. -/
theorem of_sharp_higher_abc (abc : SharpHigherAbc) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ProjectiveLine d D := by
  let B := (↑(2*d) : ℝ)^2
  let A := 10 * (D : ℝ)^5 * (B + d)
  apply projective_line abc hd hD A B (logNat (2*d+1).factorial) le_rfl
  intro i t η ht _ he S hit
  obtain ⟨G⟩ := choose_field i hd S (S ∪ S.image i.f) subset_union_left
    (fun p hp => mem_union_right _ (mem_image_of_mem _ hp)) (sq_nonneg _) he hit
  exact G.frame hd ht (good_reduction hd le_rfl)

end
end Morton

import MS.Projective
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# From rational functions to projective dynamics

For a homogeneous pair with no common geometric zero, the Sylvester
condition descends from the algebraic closure. Nonconstancy follows by
evaluating a putative linear relation on a grid over the base field.
Coprime univariate polynomials give this data by homogenization.
-/

namespace Morton
open MortBasis Interpolation Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {d : ℕ}

namespace Morphism

/-- The usual nonvanishing condition on a degree-d homogeneous pair.
Coefficients are listed in increasing powers of the first variable. -/
def NoCommonZero (d : ℕ) (a b : ℕ → K) : Prop :=
  let φ := algebraMap K (AlgebraicClosure K)
  ∀ P : AlgebraicClosure K × AlgebraicClosure K, P ≠ (0,0) →
    pair d (φ ∘ a) (φ ∘ b) P ≠ (0,0)

lemma affine_grid (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Distinct (range n) (fun i => ((i : K),1)) := by
  constructor
  · intro i _ h
    exact one_ne_zero (α := K) (congrArg Prod.snd h)
  intro i _ j _ hij
  simp only [wedge,mul_one,one_mul]
  exact sub_ne_zero.mpr (Nat.cast_injective (R := K) |>.ne hij)

omit [CharZero K] in
lemma affine_polynomial {f : K × K → K} (hf : Form d f) :
    ∃ p : Polynomial K, ∀ x, Polynomial.eval x p = f (x,1) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨c,hc⟩ := hf
    exact ⟨Polynomial.C c, by simp [hc]⟩
  | succ n ih =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    obtain ⟨p,hp⟩ := ih hg
    obtain ⟨q,hq⟩ := ih hh
    refine ⟨Polynomial.X * p + q, fun x => ?_⟩
    simp [hp,hq,he]

/-- A positive-degree binary form over an algebraically closed field has
a projective zero. A constant dehomogenization forces a zero at infinity. -/
theorem projective_root [IsAlgClosed K] {f : K × K → K} (hf : Form (d+1) f) :
    ∃ P, P ≠ (0,0) ∧ f P = 0 := by
  obtain ⟨p,hp⟩ := affine_polynomial hf
  by_cases h : p.degree = 0
  · let c := p.coeff 0
    have hc : ∀ x, f (x,1) = c := by
      intro x
      rw [← hp, Polynomial.eq_C_of_degree_le_zero h.le, Polynomial.eval_C]
    have hz := hf.sub ((mono_form (K := K) (Nat.zero_le (d+1))).scale c)
    have he := roots (affine_grid K (d+2)) hz (by rw [card_range]; omega) (by
      intro i _
      simp [mono,hc]) (1,0)
    exact ⟨(1,0),by simp,by simpa [mono] using he⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p h
  exact ⟨(x,1),by simp,(hp x).symm.trans hx⟩

theorem split_form [IsAlgClosed K] {f : K × K → K} (hf : Form (d+1) f) :
    Splits (d+1) f :=
  splits_of_roots (fun _ _ _ h => projective_root h) hf

variable {a b : ℕ → K}

/-- Descend the Sylvester spanning property from the algebraic closure. -/
theorem sylvester (hd : 1 ≤ d) (h : NoCommonZero d a b) :
    Sylvester (d-1) (pair d a b) := by
  cases d with
  | zero => omega
  | succ n =>
    let φ := algebraMap K (AlgebraicClosure K)
    exact sylvester_coefficients φ φ.injective a b
      (split_form (comb_form _ _)) (split_form (comb_form _ _)) h
      (affine_grid K (2*(n+1))) (by rw [card_range]; omega)

/-- If all rational values lay on the line w, the corresponding wedge
would vanish on the entire algebraic closure. A root of one component
would then give a common projective root. -/
theorem nonconstant (hd : 1 ≤ d) (h : NoCommonZero d a b)
    (w : K × K) (hw : w ≠ (0,0)) : ∃ v, wedge w (pair d a b v) ≠ 0 := by
  by_contra hno
  have hall (v : K × K) : wedge w (pair d a b v) = 0 :=
    Classical.byContradiction fun hn => hno ⟨v,hn⟩
  let φ := algebraMap K (AlgebraicClosure K)
  let f := comb d (fun i => φ (a i))
  let g := comb d (fun i => φ (b i))
  have hf : Form d f := comb_form _ _
  have hg : Form d g := comb_form _ _
  have hrel : ∀ P, φ w.1 * g P - φ w.2 * f P = 0 := by
    apply roots (MortBasis.lift_distinct φ φ.injective (affine_grid K (d+1)))
      ((hg.scale (φ w.1)).sub (hf.scale (φ w.2))) (by rw [card_range]; omega)
    intro i _
    have hz := congrArg φ (hall (i,1))
    simpa only [f,g,wedge,pair,lift_comb,map_sub,map_mul,map_zero] using hz
  have root (u : AlgebraicClosure K × AlgebraicClosure K → AlgebraicClosure K)
      (hu : Form d u) : ∃ P, P ≠ (0,0) ∧ u P = 0 := by
    apply projective_root (d := d-1)
    rwa [Nat.sub_add_cancel hd]
  by_cases h1 : w.1 = 0
  · have h2 : φ w.2 ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr
      (fun h2 => hw (Prod.ext h1 h2))
    obtain ⟨P,hP,hg0⟩ := root g hg
    have hr := sub_eq_zero.mp (hrel P)
    rw [hg0,mul_zero] at hr
    exact h P hP (Prod.ext ((mul_eq_zero.mp hr.symm).resolve_left h2) hg0)
  have hw1 := (map_ne_zero_iff φ φ.injective).mpr h1
  obtain ⟨P,hP,hf0⟩ := root f hf
  have hr := sub_eq_zero.mp (hrel P)
  rw [hf0,mul_zero] at hr
  exact h P hP (Prod.ext hf0 ((mul_eq_zero.mp hr).resolve_left hw1))

end Morphism

/-- A homogeneous pair without a common projective zero supplies every
field-level property required by the arithmetic-dynamics presentation. -/
def Presentation.ofCoefficients (hd : 1 ≤ d) (a b : ℕ → K)
    (h : Morphism.NoCommonZero d a b) : Presentation K d where
  F := pair d a b
  fst := comb_form _ _
  snd := comb_form _ _
  sylvester := Morphism.sylvester hd h
  nonconstant := Morphism.nonconstant hd h

@[simp] theorem Presentation.ofCoefficients_F (hd : 1 ≤ d) (a b : ℕ → K)
    (h : Morphism.NoCommonZero d a b) :
    (Presentation.ofCoefficients hd a b h).F = pair d a b := rfl

namespace Morphism

omit [CharZero K] in
lemma affine_value (p : Polynomial K) (hp : p.natDegree ≤ d) (x : K) :
    comb d p.coeff (x,1) = p.eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp [comb,mono]

omit [CharZero K] in
lemma infinity_value (a : ℕ → K) : comb d a (1,0) = a d := by
  unfold comb
  rw [sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self d))]
  · simp [mono]
  intro i hi hne
  have := mem_range.mp hi
  simp [mono,zero_pow (show d-i ≠ 0 by omega)]

omit [CharZero K] in
/-- Homogenizing a coprime numerator and denominator to the larger degree
gives a pair with no common projective zero. Bézout handles the finite
chart, and at infinity one of the two leading coefficients is nonzero. -/
theorem of_coprime (hd : 1 ≤ d) (p q : Polynomial K)
    (hdeg : max p.natDegree q.natDegree = d) (hcop : IsCoprime p q) :
    NoCommonZero d p.coeff q.coeff := by
  let φ := algebraMap K (AlgebraicClosure K)
  intro P hP hz
  have hf : comb d (φ ∘ p.coeff) P = 0 := congrArg Prod.fst hz
  have hg : comb d (φ ∘ q.coeff) P = 0 := congrArg Prod.snd hz
  by_cases h : P.2 = 0
  · have h₁ : P.1 ≠ 0 := fun h' => hP (Prod.ext h' h)
    have hn (r : Polynomial K) (hr : d = r.natDegree) :
        comb d (φ ∘ r.coeff) P ≠ 0 := by
      have hr₀ : r ≠ 0 := by
        rintro rfl
        simp only [Polynomial.natDegree_zero] at hr
        omega
      rw [form_homogeneous (comb_form _ _) P.1 P (1,0) (by simp) (by simp [h]),
        infinity_value,Function.comp_apply,hr,Polynomial.coeff_natDegree]
      exact mul_ne_zero (pow_ne_zero _ h₁)
        ((map_ne_zero_iff φ φ.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hr₀))
    rcases max_choice p.natDegree q.natDegree with hp | hq
    · exact hn p (hdeg.symm.trans hp) hf
    · exact hn q (hdeg.symm.trans hq) hg
  let x := P.1 / P.2
  have hv (r : Polynomial K) (hr : r.natDegree ≤ d)
      (hr₀ : comb d (φ ∘ r.coeff) P = 0) : Polynomial.eval₂RingHom φ x r = 0 := by
    rw [form_homogeneous (comb_form _ _) P.2 P (x,1)
      (mul_div_cancel₀ _ h).symm (by simp)] at hr₀
    have ht := (mul_eq_zero.mp hr₀).resolve_left (pow_ne_zero _ h)
    change r.eval₂ φ x = 0
    rw [← Polynomial.eval_map,
      ← affine_value (r.map φ) (Polynomial.natDegree_map_le.trans hr)]
    simpa only [comb,Function.comp_apply,Polynomial.coeff_map] using ht
  obtain ⟨hp,hq⟩ := max_le_iff.mp hdeg.le
  exact (hcop.map (Polynomial.eval₂RingHom φ x)).ne_zero_or_ne_zero.elim
    (fun h' => h' (hv p hp hf)) (fun h' => h' (hv q hq hg))

end Morphism

/-- The ordinary degree-d rational function p/q as a projective map. -/
def Presentation.ofCoprime (hd : 1 ≤ d) (p q : Polynomial K)
    (hdeg : max p.natDegree q.natDegree = d) (hcop : IsCoprime p q) : Presentation K d :=
  Presentation.ofCoefficients hd p.coeff q.coeff (Morphism.of_coprime hd p q hdeg hcop)

namespace Presentation

variable (hd : 1 ≤ d) (p q : Polynomial K)
    (hdeg : max p.natDegree q.natDegree = d) (hcop : IsCoprime p q)

@[simp] theorem ofCoprime_F :
    (ofCoprime hd p q hdeg hcop).F = pair d p.coeff q.coeff := rfl

@[simp] theorem ofCoprime_action_some (x : K) :
    (ofCoprime hd p q hdeg hcop).action (some x) = project (p.eval x,q.eval x) := by
  obtain ⟨hp,hq⟩ := max_le_iff.mp hdeg.le
  simp only [action,ofCoprime_F,lift,pair,Morphism.affine_value p hp,Morphism.affine_value q hq]

@[simp] theorem ofCoprime_action_none :
    (ofCoprime hd p q hdeg hcop).action none = project (p.coeff d,q.coeff d) := by
  simp only [action,ofCoprime_F,lift,pair,Morphism.infinity_value]

end Presentation
end
end Morton

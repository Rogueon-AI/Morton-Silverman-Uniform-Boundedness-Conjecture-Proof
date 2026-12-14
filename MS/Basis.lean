import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The digit basis and interpolation on the projective line

We use forms as functions on pairs, with an explicit homogeneous polynomial
representation. The Sylvester map in degree 2D−1 replaces function-field
arguments. The parameter d below is D−1, so D is always positive.
-/
namespace MortBasis
open Finset
variable {K : Type*} [Field K]

/-- Homogeneous binary polynomial functions, with the given degree. -/
def Form : ℕ → (K × K → K) → Prop
  | 0, f => ∃ c, ∀ P, f P = c
  | n+1, f => ∃ g h, Form n g ∧ Form n h ∧ ∀ P, f P = P.1 * g P + P.2 * h P

variable {n m d : ℕ} {f g : K × K → K}

lemma Form.zero (n : ℕ) : Form n (fun _ : K × K => (0 : K)) := by
  induction n with
  | zero => exact ⟨0, fun _ => rfl⟩
  | succ n ih => exact ⟨_, _, ih, ih, fun P => by simp⟩

lemma Form.add (hf : Form n f) (hg : Form n g) :
    Form n (fun P => f P + g P) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a+b,fun P => by simp only [ha, hb]⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,he⟩ := hf
    obtain ⟨c,e,hc,hd,he'⟩ := hg
    refine ⟨_, _, ih ha hc, ih hb hd, fun P => ?_⟩
    simp only [he, he']
    ring

lemma Form.scale (hf : Form n f) (a : K) : Form n (fun P => a * f P) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨b,hb⟩ := hf
    exact ⟨a*b,fun P => by simp only [hb]⟩
  | succ n ih =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    refine ⟨_, _, ih hg, ih hh, fun P => ?_⟩
    simp only [he]
    ring

lemma Form.mul (hf : Form n f) (hg : Form m g) :
    Form (n + m) (fun P => f P * g P) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨b,hb⟩ := hf
    rw [Nat.zero_add, show f = fun _ => b from funext hb]
    exact hg.scale b
  | succ n ih =>
    obtain ⟨a,b,ha,hb,he⟩ := hf
    rw [Nat.succ_add]
    refine ⟨_, _, ih ha, ih hb, fun P => ?_⟩
    simp only [he]
    ring

lemma Form.sub (hf : Form n f) (hg : Form n g) :
    Form n (fun P => f P - g P) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Form.linear (a b : K) : Form 1 (fun P : K × K => a * P.1 + b * P.2) :=
  ⟨fun _ => a, fun _ => b, ⟨a, fun _ => rfl⟩, ⟨b, fun _ => rfl⟩, fun _ => by ring⟩

def wedge (P Q : K × K) := P.1 * Q.2 - P.2 * Q.1

lemma wedge_form (Q : K × K) : Form 1 (fun P => wedge P Q) := by
  simpa only [wedge, neg_mul, mul_neg, sub_eq_add_neg, mul_comm] using Form.linear Q.2 (-Q.1)

@[simp] lemma wedge_self (P : K × K) : wedge P P = 0 := by
  unfold wedge
  ring

lemma dual (A : K × K) (ha : A ≠ (0, 0)) : ∃ u v : K, u * A.1 + v * A.2 = 1 := by
  by_cases h : A.1 = 0
  · have h' : A.2 ≠ 0 := fun e => ha (Prod.ext h e)
    exact ⟨0, A.2⁻¹, by simp [h']⟩
  · exact ⟨A.1⁻¹, 0, by simp [h]⟩

/-- Factor a linear form at a projective root, including the point at infinity. -/
lemma factor (hf : Form (n+1) f) (A : K × K) (ha : A ≠ (0, 0)) (hz : f A = 0) :
    ∃ q, Form n q ∧ ∀ P, f P = wedge P A * q P := by
  obtain ⟨u,v,hdual⟩ := dual A ha
  induction n generalizing f with
  | zero =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    obtain ⟨a,hg'⟩ := hg
    obtain ⟨b,hh'⟩ := hh
    rw [he,hg',hh'] at hz
    refine ⟨fun _ => v*a-u*b, ⟨_, fun _ => rfl⟩, fun P => ?_⟩
    rw [he, hg', hh']
    unfold wedge
    calc
      _ = (u*A.1+v*A.2)*(P.1*a+P.2*b)-(u*P.1+v*P.2)*(A.1*a+A.2*b) := by
        rw [hdual,hz]; ring
      _ = _ := by ring
  | succ n ih =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    have hr := (hg.scale A.1).add (hh.scale A.2)
    obtain ⟨q,hq,hqe⟩ := ih hr ((he A).symm.trans hz)
    have hlin := (Form.linear u v).mul hq
    rw [Nat.one_add] at hlin
    refine ⟨_, hlin.add ((hg.scale v).sub (hh.scale u)), fun P => ?_⟩
    calc
      _ = (u*A.1+v*A.2)*f P := by rw [hdual, one_mul]
      _ = (u*P.1+v*P.2)*(A.1*g P+A.2*h P) + wedge P A*(v*g P-u*h P) := by
        rw [he]; unfold wedge; ring
      _ = _ := by rw [hqe P]; ring

variable {ι : Type*} {S : Finset ι} {X : ι → K × K}

def Distinct (S : Finset ι) (X : ι → K × K) : Prop :=
  (∀ i ∈ S, X i ≠ (0, 0)) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → wedge (X i) (X j) ≠ 0

lemma Distinct.mono {T : Finset ι} (h : Distinct S X) (ht : T ⊆ S) : Distinct T X :=
  ⟨fun i hi => h.1 i (ht hi), fun i hi j hj => h.2 i (ht hi) j (ht hj)⟩

lemma roots (hd : Distinct S X) (hf : Form n f) (hn : n < S.card)
    (hz : ∀ i ∈ S, f (X i) = 0) : ∀ P, f P = 0 := by
  classical
  induction n generalizing S f with
  | zero =>
    obtain ⟨a,ha⟩ := card_pos.mp hn
    obtain ⟨c,hc⟩ := hf
    intro P
    rw [hc, ← hc (X a), hz a ha]
  | succ n ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨q,hq,he⟩ := factor hf _ (hd.1 a ha) (hz a ha)
    have hqz : ∀ i ∈ S.erase a, q (X i) = 0 := by
      intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      have h := (he (X i)).symm.trans (hz i hmem)
      exact (mul_eq_zero.mp h).resolve_left (hd.2 i hmem a ha hne)
    have h := ih (hd.mono (erase_subset _ _)) hq (by rw [card_erase_of_mem ha]; omega) hqz
    intro P
    rw [he, h, mul_zero]

lemma separators (T : Finset ι) (X : ι → K × K) :
    Form T.card (fun P => ∏ j ∈ T, wedge P (X j)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [card_empty, prod_empty]; exact ⟨1, fun _ => rfl⟩
  | @insert i T hi ih =>
    simp only [card_insert_of_notMem hi, prod_insert hi]
    rw [Nat.add_comm]
    exact (wedge_form (X i)).mul ih

/-- Surjectivity of the binary Sylvester map in degree 2D−1.
A solution of the formal coefficient system gives this identity after evaluation. -/
def Sylvester (d : ℕ) (F : K × K → K × K) : Prop :=
  ∀ f, Form (d+1+d) f → ∃ g h, Form d g ∧ Form d h ∧
    ∀ P, f P = (F P).1 * g P + (F P).2 * h P

variable {F V : K × K → K × K}

lemma Form.pow (hf : Form 1 f) (m : ℕ) : Form m (fun P => (f P)^m) := by
  induction m with
  | zero => exact ⟨1, fun P => pow_zero _⟩
  | succ m ih => simpa only [pow_succ] using ih.mul hf

lemma Sylvester.nonzero (hs : Sylvester d F) {P : K × K} (hp : P ≠ (0,0)) :
    F P ≠ (0,0) := by
  obtain ⟨u,v,hu⟩ := dual _ hp
  obtain ⟨_,_,_,_,he⟩ := hs _ ((Form.linear u v).pow _)
  intro e
  have hh := he P
  simp [e,hu] at hh

lemma proportional {A B : K × K} (ha : A ≠ (0,0)) (hw : wedge B A = 0) :
    ∃ c : K, B.1 = c*A.1 ∧ B.2 = c*A.2 := by
  obtain ⟨u,v,hu⟩ := dual _ ha
  refine ⟨u*B.1+v*B.2, ?_, ?_⟩
  · calc
      _ = (u*A.1+v*A.2)*B.1-v*wedge B A := by rw [hu, hw]; ring
      _ = _ := by unfold wedge; ring
  · calc
      _ = (u*A.1+v*A.2)*B.2+u*wedge B A := by rw [hu, hw]; ring
      _ = _ := by unfold wedge; ring

/-- A multiplier taking all forms of degree n to forms of degree n on a
projective sample of size n+2 must be constant there. -/
lemma constant_multiplier (hd : Distinct S X) (hcard : S.card = n + 2)
    (c : ι → K)
    (hc : ∀ f, Form n f → ∃ g, Form n g ∧ ∀ i ∈ S, g (X i) = c i * f (X i)) :
    ∃ a, ∀ i ∈ S, c i = a := by
  classical
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < S.card)
  refine ⟨c j, fun i hi => ?_⟩
  by_cases hij : i = j
  · rw [hij]
  let T := (S.erase i).erase j
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hT : T.card = n := by
    unfold T
    rw [card_erase_of_mem hj', card_erase_of_mem hi, hcard]
    omega
  let f := fun P => ∏ k ∈ T, wedge P (X k)
  have hf : Form n f := hT ▸ separators T X
  obtain ⟨g,hg,he⟩ := hc f hf
  have hz : ∀ k ∈ S.erase i, g (X k) - c j * f (X k) = 0 := by
    intro k hk
    rw [he k (mem_of_mem_erase hk)]
    by_cases hkj : k = j
    · rw [hkj, sub_self]
    have hzero : f (X k) = 0 := prod_eq_zero (mem_erase.mpr ⟨hkj,hk⟩) (wedge_self _)
    rw [hzero, mul_zero, mul_zero, sub_self]
  have hm : n < (S.erase i).card := by rw [card_erase_of_mem hi]; omega
  have h := roots (hd.mono (erase_subset i S)) (hg.sub (hf.scale (c j))) hm hz (X i)
  have hne : f (X i) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k hk
    obtain ⟨hk',hk''⟩ := mem_erase.mp (mem_of_mem_erase hk)
    exact hd.2 i hi k hk'' (Ne.symm hk')
  apply mul_right_cancel₀ hne
  rw [← he i hi]
  exact sub_eq_zero.mp h

/-- The interpolation kernel is the scalar line through F. Inputs may
include infinity, outputs may coincide, and the zero multiple is allowed. -/
theorem interpolation (hs : Sylvester d F)
    (hf₀ : Form (d+1) (fun P => (F P).1)) (hf₁ : Form (d+1) (fun P => (F P).2))
    (hv₀ : Form (d+1) (fun P => (V P).1)) (hv₁ : Form (d+1) (fun P => (V P).2))
    (hd : Distinct S X) (hcard : S.card = 2 * (d+1) + 1)
    (hw : ∀ i ∈ S, wedge (V (X i)) (F (X i)) = 0) :
    ∃ a : K, ∀ P, (V P).1 = a*(F P).1 ∧ (V P).2 = a*(F P).2 := by
  classical
  have hmul (i : ι) : ∃ c : K, i ∈ S →
      (V (X i)).1 = c*(F (X i)).1 ∧ (V (X i)).2 = c*(F (X i)).2 := by
    by_cases hi : i ∈ S
    · obtain ⟨c,hc⟩ := proportional (hs.nonzero (hd.1 i hi)) (hw i hi)
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  let c := fun i => Classical.choose (hmul i)
  have he (i : ι) (hi : i ∈ S) :
      (V (X i)).1 = c i*(F (X i)).1 ∧ (V (X i)).2 = c i*(F (X i)).2 :=
    Classical.choose_spec (hmul i) hi
  have hc : ∀ f, Form (d+1+d) f → ∃ g, Form (d+1+d) g ∧
      ∀ i ∈ S, g (X i) = c i * f (X i) := by
    intro f hf
    obtain ⟨u,v,hu,hv,h⟩ := hs _ hf
    refine ⟨_, (hv₀.mul hu).add (hv₁.mul hv), fun i hi => ?_⟩
    rw [h, (he i hi).1, (he i hi).2]
    ring
  obtain ⟨a,ha⟩ := constant_multiplier hd (by omega) c hc
  have eq₀ := roots hd (hv₀.sub (hf₀.scale a)) (by omega) (fun i hi =>
    sub_eq_zero.mpr (by rw [← ha i hi]; exact (he i hi).1))
  have eq₁ := roots hd (hv₁.sub (hf₁.scale a)) (by omega) (fun i hi =>
    sub_eq_zero.mpr (by rw [← ha i hi]; exact (he i hi).2))
  exact ⟨a,fun P => ⟨sub_eq_zero.mp (eq₀ P), sub_eq_zero.mp (eq₁ P)⟩⟩

/-- The Sylvester decomposition persists in every higher degree. -/
lemma Sylvester.higher (hs : Sylvester d F) (m : ℕ)
    (hf : Form (d+1+d+m) f) :
    ∃ g h, Form (d+m) g ∧ Form (d+m) h ∧
      ∀ P, f P = (F P).1*g P + (F P).2*h P := by
  induction m generalizing f with
  | zero => exact hs _ hf
  | succ m ih =>
    obtain ⟨a,b,ha,hb,he⟩ := hf
    obtain ⟨u,v,hu,hv,ha'⟩ := ih ha
    obtain ⟨r,s,hr,hs',hb'⟩ := ih hb
    refine ⟨fun P => P.1*u P + P.2*r P, fun P => P.1*v P + P.2*s P,
      ⟨_,_,hu,hr,fun _ => rfl⟩, ⟨_,_,hv,hs',fun _ => rfl⟩, fun P => ?_⟩
    rw [he,ha',hb']
    ring

def mono (n i : ℕ) (P : K × K) := P.1^i * P.2^(n-i)

lemma Form.horner (hf : Form (n+1) f) :
    ∃ c : K, ∃ g, Form n g ∧ ∀ P, f P = P.1*g P + c * P.2^(n+1) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    obtain ⟨b,hb⟩ := hh
    refine ⟨b,g,hg,fun P => ?_⟩
    rw [he,hb]
    ring
  | succ n ih =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    obtain ⟨c,q,hq,hq'⟩ := ih hh
    have hy : Form (n+1) (fun P => P.2*q P) := by
      refine ⟨_,_,Form.zero n,hq,fun P => ?_⟩
      simp
    refine ⟨c,_,hg.add hy,fun P => ?_⟩
    rw [he,hq',pow_succ _ (n+1)]
    ring

lemma mono_span (hf : Form n f) :
    ∃ a : ℕ → K, ∀ P, f P = ∑ i ∈ range (n+1), mono n i P * a i := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c,hc⟩ := hf
    exact ⟨fun _ => c, fun P => by simp [mono,hc]⟩
  | succ n ih =>
    obtain ⟨c,g,hg,he⟩ := hf.horner
    obtain ⟨b,hb⟩ := ih hg
    let a : ℕ → K := fun i => match i with
      | 0 => c
      | k+1 => b k
    refine ⟨a,fun P => ?_⟩
    rw [he,hb, sum_range_succ' _ (n+1), mul_sum]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      simp only [a,mono,Nat.succ_sub_succ_eq_sub,pow_succ]
      ring
    · simp [mono,a,mul_comm]

/-- One digit of the decomposition: the remaining coefficients are
degree-m forms evaluated at F. -/
lemma Sylvester.peel (hs : Sylvester d F) (m : ℕ)
    (hf : Form (d+(d+1)*m) f) :
    ∃ a : ℕ → K × K → K, (∀ i, Form m (a i)) ∧
      ∀ P, f P = ∑ i ∈ range (d+1), mono d i P * a i (F P) := by
  induction m generalizing f with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero] at hf
    obtain ⟨a,ha⟩ := mono_span hf
    exact ⟨fun i _ => a i, fun i => ⟨a i,fun _ => rfl⟩, ha⟩
  | succ m ih =>
    rw [Nat.mul_succ, show d + ((d+1)*m+(d+1)) = d+1+d+(d+1)*m by omega] at hf
    obtain ⟨g,h,hg,hh,he⟩ := hs.higher ((d+1)*m) hf
    obtain ⟨a,ha,ha'⟩ := ih hg
    obtain ⟨b,hb,hb'⟩ := ih hh
    refine ⟨fun i P => P.1*a i P + P.2*b i P,
      fun i => ⟨_,_,ha i,hb i,fun _ => rfl⟩,fun P => ?_⟩
    rw [he,ha',hb',mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring

private def prepend : ℕ × List ℕ ↪ List ℕ :=
  ⟨fun p => p.1 :: p.2, by
    intro p q hp
    obtain ⟨h,k⟩ := List.cons.inj hp
    exact Prod.ext h k⟩

/-- Words of t digits in base D = d+1. -/
def words (d : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | t+1 => ((range (d+1)) ×ˢ words d t).map prepend

@[simp] theorem card_words (d t : ℕ) : (words d t).card = (d+1)^t := by
  induction t with
  | zero => simp [words]
  | succ t ih => rw [words, card_map, card_product, card_range, ih, pow_succ']

/-- Recursion over the digits successively evaluates the form at P, F P, ... -/
def Q (d : ℕ) (F : K × K → K × K) : List ℕ → K × K → K
  | [], _ => 1
  | i::w, P => mono d i P * Q d F w (F P)

lemma digit_degree (d t : ℕ) : (d+1)^(t+1)-1 = d+(d+1)*((d+1)^t-1) := by
  have hp : 0 < (d+1)^t := Nat.pow_pos (Nat.succ_pos _)
  have h := congrArg ((d+1) * ·) (Nat.sub_add_cancel hp)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [pow_succ',← h,← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_comm]

/-- Spanning in degree D^t−1, with no restriction on characteristic. -/
theorem digit_span (hs : Sylvester d F) (t : ℕ) (hf : Form ((d+1)^t - 1) f) :
    ∃ a : List ℕ → K, ∀ P, f P = ∑ w ∈ words d t, Q d F w P * a w := by
  induction t generalizing f with
  | zero =>
    simp only [pow_zero,Nat.sub_self] at hf
    obtain ⟨b,hb⟩ := hf
    exact ⟨fun _ => b,fun P => by simp [words,Q,hb]⟩
  | succ t ih =>
    rw [digit_degree] at hf
    obtain ⟨b,hb,he⟩ := hs.peel _ hf
    let a := fun i => Classical.choose (ih (hb i))
    have ha (i : ℕ) (P : K × K) :
        b i P = ∑ w ∈ words d t, Q d F w P * a i w :=
      Classical.choose_spec (ih (hb i)) P
    let c : List ℕ → K := fun w => match w with
      | [] => 0
      | i::ws => a i ws
    refine ⟨c,fun P => ?_⟩
    rw [he, words, sum_map, sum_product]
    apply sum_congr rfl
    intro i _
    rw [ha,mul_sum]
    apply sum_congr rfl
    intro w _
    change _ = Q d F (i::w) P * a i w
    rw [Q,mul_assoc]

lemma Form.comp (hf : Form n f)
    (hf₀ : Form m (fun P => (F P).1)) (hf₁ : Form m (fun P => (F P).2)) :
    Form (m*n) (fun P => f (F P)) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c,hc⟩ := hf
    rw [Nat.mul_zero]
    exact ⟨c,fun P => hc (F P)⟩
  | succ n ih =>
    obtain ⟨g,h,hg,hh,he⟩ := hf
    rw [Nat.mul_succ, Nat.add_comm, show (fun P => f (F P)) =
        (fun P => (F P).1*g (F P)+(F P).2*h (F P)) from funext (fun P => he (F P))]
    exact (hf₀.mul (ih hg)).add (hf₁.mul (ih hh))

lemma mono_form {i : ℕ} (hi : i ≤ d) : Form d (mono d i : K × K → K) := by
  have hx : Form 1 (fun P : K × K => P.1) := by simpa using Form.linear (1:K) 0
  have hy : Form 1 (fun P : K × K => P.2) := by simpa using Form.linear (0:K) 1
  have h := (hx.pow i).mul (hy.pow (d-i))
  rw [Nat.add_sub_of_le hi] at h
  exact h

theorem digit_form (hf₀ : Form (d+1) (fun P => (F P).1))
    (hf₁ : Form (d+1) (fun P => (F P).2)) (t : ℕ)
    {w : List ℕ} (hw : w ∈ words d t) : Form ((d+1)^t-1) (Q d F w) := by
  induction t generalizing w with
  | zero =>
    simp only [words,mem_singleton] at hw
    subst w
    rw [pow_zero,Nat.sub_self]
    exact ⟨1,fun P => rfl⟩
  | succ t ih =>
    rw [words] at hw
    obtain ⟨⟨i,w⟩,hw',rfl⟩ := mem_map.mp hw
    obtain ⟨hi,hw⟩ := mem_product.mp hw'
    rw [digit_degree]
    exact (mono_form (Nat.le_of_lt_succ (mem_range.mp hi))).mul ((ih hw).comp hf₀ hf₁)

/-- Product of the linear factors away from a fixed input, rescaled to
interpolate its indicator. -/
lemma indicator_form (hd : Distinct S X) (i : ι) (hi : i ∈ S) :
    ∃ f, Form (S.card-1) f ∧ f (X i) = 1 ∧ ∀ j ∈ S, j ≠ i → f (X j) = 0 := by
  classical
  let p := fun P => ∏ k ∈ S.erase i, wedge P (X k)
  have hp : Form (S.card-1) p := by
    rw [← card_erase_of_mem hi]
    exact separators _ X
  have hn : p (X i) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k hk
    obtain ⟨hki, hmem⟩ := mem_erase.mp hk
    exact hd.2 i hi k hmem (Ne.symm hki)
  refine ⟨_,hp.scale (p (X i))⁻¹, inv_mul_cancel₀ hn,fun j hj hji => ?_⟩
  have hz : p (X j) = 0 := prod_eq_zero (mem_erase.mpr ⟨hji,hj⟩) (wedge_self _)
  simp only [hz,mul_zero]

/-- A right inverse of the square digit evaluation matrix on a projective sample. -/
theorem evaluation_inverse (hs : Sylvester d F) (t : ℕ)
    (hd : Distinct S X) (hc : S.card = (d+1)^t) (i : ι) (hi : i ∈ S) :
    ∃ a : List ℕ → K, (∑ w ∈ words d t, Q d F w (X i) * a w) = 1 ∧
      ∀ j ∈ S, j ≠ i → (∑ w ∈ words d t, Q d F w (X j) * a w) = 0 := by
  obtain ⟨f,hf,hfi,hfj⟩ := indicator_form hd i hi
  rw [hc] at hf
  obtain ⟨a,ha⟩ := digit_span hs t hf
  exact ⟨a, (ha (X i)).symm.trans hfi, fun j hj hji => (ha (X j)).symm.trans (hfj j hj hji)⟩

/-- The digit evaluation matrix has trivial left kernel. -/
theorem row_independent (hs : Sylvester d F) (t : ℕ)
    (hd : Distinct S X) (hc : S.card = (d+1)^t)
    (c : ι → K) (hz : ∀ w ∈ words d t, (∑ j ∈ S, c j * Q d F w (X j)) = 0) :
    ∀ i ∈ S, c i = 0 := by
  intro i hi
  obtain ⟨a,ha,hb⟩ := evaluation_inverse hs t hd hc i hi
  calc
    c i = c i * ∑ w ∈ words d t, Q d F w (X i) * a w := by rw [ha,mul_one]
    _ = ∑ j ∈ S, c j * ∑ w ∈ words d t, Q d F w (X j) * a w := by
      symm
      apply sum_eq_single_of_mem i hi
      intro j hj hji
      rw [hb j hj hji,mul_zero]
    _ = ∑ w ∈ words d t, (∑ j ∈ S, c j * Q d F w (X j)) * a w := by
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ = 0 := sum_eq_zero (fun w hw => by rw [hz w hw,zero_mul])

section Elimination
variable {κ : Type*} {T : Finset κ} {A : ι → κ → K}

/-- Elementary finite-dimensional elimination. -/
def RowsIndependent (S : Finset ι) (T : Finset κ) (A : ι → κ → K) : Prop :=
  ∀ c : ι → K, (∀ j ∈ T, ∑ i ∈ S, c i * A i j = 0) → ∀ i ∈ S, c i = 0

/-- In a square matrix, independence of the rows implies they span. -/
lemma RowsIndependent.span (h : RowsIndependent S T A) (hc : S.card = T.card)
    (x : κ → K) : ∃ c : ι → K, ∀ j ∈ T, ∑ i ∈ S, c i * A i j = x j := by
  classical
  induction S using Finset.induction_on generalizing T A x with
  | empty =>
    have he : T = ∅ := card_eq_zero.mp hc.symm
    exact ⟨fun _ => 0,by simp [he]⟩
  | @insert a S ha ih =>
    have hp : ∃ b ∈ T, A a b ≠ 0 := by
      by_contra hz
      have hz' (j) (hj : j ∈ T) : A a j = 0 :=
        Classical.byContradiction (fun e => hz ⟨j,hj,e⟩)
      let u := fun i => if i = a then (1:K) else 0
      have hu (j) (hj : j ∈ T) : ∑ i ∈ insert a S, u i * A i j = 0 := by
        apply sum_eq_zero
        intro i _
        by_cases he : i = a
        · rw [he,hz' j hj,mul_zero]
        · simp [u,he]
      have e := h u hu a (mem_insert_self _ _)
      simp [u] at e
    obtain ⟨b,hb,hab⟩ := hp
    let p := fun i => A i b / A a b
    let B := fun i j => A i j - p i * A a j
    let extend := fun (c : ι → K) (q : K) i =>
      if i = a then q - ∑ k ∈ S, c k * p k else c i
    have pivot (i : ι) : B i b = 0 := by simp [B,p,div_mul_cancel₀ _ hab]
    have adjust (c : ι → K) (q : K) (j : κ) :
        ∑ i ∈ insert a S, extend c q i * A i j =
          q * A a j + ∑ i ∈ S, c i * B i j := by
      rw [sum_insert ha]
      have he : ∑ i ∈ S, extend c q i * A i j = ∑ i ∈ S, c i * A i j := by
        apply sum_congr rfl
        intro i hi
        simp [extend,show i ≠ a from fun e => ha (e ▸ hi)]
      rw [he]
      simp only [extend,ite_true,B,mul_sub,sum_sub_distrib,sub_mul,sum_mul,mul_assoc]
      ring
    have hB : RowsIndependent S (T.erase b) B := by
      intro c hz i hi
      have he (j : κ) (hj : j ∈ T) : ∑ k ∈ insert a S, extend c 0 k * A k j = 0 := by
        rw [adjust,zero_mul,zero_add]
        by_cases e : j = b
        · simp [e,pivot]
        · exact hz j (mem_erase.mpr ⟨e,hj⟩)
      have e := h _ he i (mem_insert_of_mem hi)
      simpa only [extend, ite_eq_right (show i ≠ a from fun e => ha (e ▸ hi))] using e
    have hcard : S.card = (T.erase b).card := by
      rw [card_insert_of_notMem ha] at hc
      rw [card_erase_of_mem hb]
      omega
    let q := x b / A a b
    obtain ⟨c,hc'⟩ := ih hB hcard (fun j => x j - q * A a j)
    refine ⟨extend c q, fun j hj => ?_⟩
    rw [adjust]
    by_cases e : j = b
    · simp [e,pivot,q,div_mul_cancel₀ _ hab]
    · rw [hc' j (mem_erase.mpr ⟨e,hj⟩)]
      ring

lemma RowsIndependent.transpose (h : RowsIndependent S T A) (hc : S.card = T.card) :
    RowsIndependent T S (fun j i => A i j) := by
  classical
  intro c hz j hj
  obtain ⟨b,hb⟩ := h.span hc (fun k => if k = j then 1 else 0)
  calc
    c j = ∑ k ∈ T, c k * ∑ i ∈ S, b i * A i k := by
      rw [sum_eq_single_of_mem j hj]
      · simp [hb j hj]
      · intro k hk hkj
        simp [hb k hk,hkj]
    _ = ∑ i ∈ S, b i * ∑ k ∈ T, c k * A i k := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      ring
    _ = 0 := sum_eq_zero (fun i hi => by rw [hz i hi,mul_zero])
end Elimination

/-- Trivial right kernel, hence independence of the digit forms themselves
whenever a projective sample of size D^t is available. -/
theorem column_independent (hs : Sylvester d F) (t : ℕ)
    (hd : Distinct S X) (hc : S.card = (d+1)^t)
    (c : List ℕ → K) (hz : ∀ j ∈ S, (∑ w ∈ words d t, c w * Q d F w (X j)) = 0) :
    ∀ w ∈ words d t, c w = 0 := by
  have hr : RowsIndependent S (words d t) (fun j w => Q d F w (X j)) :=
    row_independent hs t hd hc
  exact hr.transpose (by rw [card_words,hc]) c hz

/-- Coefficient vectors are indexed from the constant term in the affine chart. -/
def comb (d : ℕ) (c : ℕ → K) (P : K × K) :=
  ∑ i ∈ range (d+1), c i * mono d i P

lemma comb_form (d : ℕ) (c : ℕ → K) : Form d (comb d c) := by
  suffices h : ∀ T ⊆ range (d+1), Form d (fun P => ∑ i ∈ T, c i * mono d i P) from
    h _ (fun _ he => he)
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp only [sum_empty]; exact Form.zero _
  | @insert i T hi ih =>
    intro ht
    simp only [sum_insert hi]
    have hi' : i ≤ d := Nat.le_of_lt_succ (mem_range.mp (ht (mem_insert_self i _)))
    exact ((mono_form hi').scale (c i)).add (ih (fun _ he => ht (mem_insert_of_mem he)))

lemma comb_unique (hd : Distinct S X) (hc : d+1 ≤ S.card) (c : ℕ → K)
    (hz : ∀ P, comb d c P = 0) : ∀ i ∈ range (d+1), c i = 0 := by
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq hc
  have hr : RowsIndependent T (range (d+1)) (fun i k => mono d k (X i)) := by
    intro b hb i hi
    obtain ⟨f,hf,hfi,hfj⟩ := indicator_form (hd.mono ht) i hi
    rw [htc,Nat.add_sub_cancel] at hf
    obtain ⟨a,ha⟩ := mono_span hf
    calc
      b i = ∑ j ∈ T, b j * f (X j) := by
        rw [sum_eq_single_of_mem i hi]
        · rw [hfi,mul_one]
        · intro j hj hji
          rw [hfj j hj hji,mul_zero]
      _ = ∑ k ∈ range (d+1), (∑ j ∈ T, b j * mono d k (X j)) * a k := by
        simp only [ha,mul_sum,sum_mul,mul_assoc]
        rw [sum_comm]
      _ = 0 := sum_eq_zero (fun k hk => by rw [hb k hk,zero_mul])
  exact hr.transpose (by rw [card_range,htc]) c (fun i _ => hz (X i))

/-- Interpolation kernel expressed in the actual monomial coefficients. -/
theorem interpolation_coefficients (a b u v : ℕ → K)
    (hs : Sylvester d (fun P => (comb (d+1) a P, comb (d+1) b P)))
    (hd : Distinct S X) (hc : S.card = 2 * (d+1) + 1)
    (hw : ∀ i ∈ S, wedge (comb (d+1) u (X i), comb (d+1) v (X i))
      (comb (d+1) a (X i), comb (d+1) b (X i)) = 0) :
    ∃ k : K, ∀ i ∈ range (d+2), u i = k*a i ∧ v i = k*b i := by
  obtain ⟨k,hk⟩ := interpolation (V := fun P => (comb (d+1) u P, comb (d+1) v P))
    hs (comb_form _ a) (comb_form _ b) (comb_form _ u) (comb_form _ v) hd hc hw
  have eq (x y : ℕ → K) (he : ∀ P, comb (d+1) x P = k*comb (d+1) y P) :
      ∀ i ∈ range (d+2), x i = k*y i := by
    have hz (P) : comb (d+1) (fun i => x i - k*y i) P = 0 := by
      have h := sub_eq_zero.mpr (he P)
      simpa only [comb,sub_mul,sum_sub_distrib,mul_sum,mul_assoc] using h
    intro i hi
    exact sub_eq_zero.mp (comb_unique hd (by omega) _ hz i hi)
  exact ⟨k,fun i hi => ⟨eq u a (fun P => (hk P).1) i hi,
    eq v b (fun P => (hk P).2) i hi⟩⟩

/-- Matrix for the Sylvester map followed by evaluation on 2D points. -/
def sylRow (d : ℕ) (F : K × K → K × K) (i : ℕ) (P : K × K) :=
  if i < d+1 then mono d i P * (F P).1 else mono d (i-(d+1)) P * (F P).2

lemma sylRow_sum (d : ℕ) (c : ℕ → K) (F : K × K → K × K) (P : K × K) :
    (∑ i ∈ range ((d+1)+(d+1)), c i * sylRow d F i P) =
    (F P).1 * comb d c P + (F P).2 * comb d (fun i => c (d+1+i)) P := by
  rw [sum_range_add,comb,comb,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    simp only [sylRow,mem_range.mp hi,ite_true]
    ring
  · apply sum_congr rfl
    intro i _
    simp only [sylRow,ite_eq_right (show ¬d+1+i < d+1 by omega),Nat.add_sub_cancel_left]
    ring

/-- The usual coprimality test, in the form of absence of a relation of
degree D−1. We derive surjectivity by eliminating the evaluated matrix. -/
theorem sylvester_of_no_relation
    (hf₀ : Form (d+1) (fun P => (F P).1)) (hf₁ : Form (d+1) (fun P => (F P).2))
    (hd : Distinct S X) (hc : 2 * (d+1) ≤ S.card)
    (hrel : ∀ g h, Form d g → Form d h →
      (∀ P, (F P).1*g P + (F P).2*h P = 0) → ∀ P, g P = 0 ∧ h P = 0) :
    Sylvester d F := by
  obtain ⟨T,ht,hcard⟩ := exists_subset_card_eq hc
  have ht' := hd.mono ht
  have hr : RowsIndependent (range ((d+1)+(d+1))) T (fun i j => sylRow d F i (X j)) := by
    intro c hz
    let b := fun i => c (d+1+i)
    have h := (hf₀.mul (comb_form d c)).add (hf₁.mul (comb_form d b))
    have he := roots ht' h (by omega) (fun j hj => (sylRow_sum d c F (X j)).symm.trans (hz j hj))
    have hh := hrel _ _ (comb_form d c) (comb_form d b) he
    intro i hi
    by_cases e : i < d+1
    · exact comb_unique (d := d) hd (by omega) c (fun P => (hh P).1) i (mem_range.mpr e)
    · have h' := mem_range.mp hi
      have h'' := comb_unique (d := d) hd (by omega) b (fun P => (hh P).2)
        (i-(d+1)) (mem_range.mpr (by omega))
      simpa only [b,Nat.add_sub_of_le (Nat.le_of_not_lt e)] using h''
  intro f hf
  obtain ⟨c,hc'⟩ := hr.span (by rw [card_range]; omega) (fun j => f (X j))
  let b := fun i => c (d+1+i)
  have h := (hf₀.mul (comb_form d c)).add (hf₁.mul (comb_form d b))
  refine ⟨_,_,comb_form d c,comb_form d b,fun P => sub_eq_zero.mp ?_⟩
  exact roots ht' (hf.sub h) (by omega)
    (fun j hj => sub_eq_zero.mpr ((hc' j hj).symm.trans (sylRow_sum d c F (X j)))) P

/-- Remove at most one sample point to avoid a prescribed projective point. -/
lemma avoid_point (hd : Distinct S X) (A : K × K) (ha : A ≠ (0,0)) :
    ∃ T ⊆ S, S.card ≤ T.card+1 ∧ ∀ i ∈ T, wedge (X i) A ≠ 0 := by
  classical
  by_cases hit : ∃ j ∈ S, wedge (X j) A = 0
  · obtain ⟨j,hj,hja⟩ := hit
    obtain ⟨c,hc,hc'⟩ := proportional ha hja
    refine ⟨S.erase j,erase_subset _ _,by rw [card_erase_of_mem hj]; omega,?_⟩
    intro i hi hi'
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    apply hd.2 i hm j hj hne
    calc
      _ = c * wedge (X i) A := by unfold wedge; rw [hc,hc']; ring
      _ = 0 := by rw [hi',mul_zero]
  · exact ⟨S,fun _ hi => hi,by omega,fun i hi h => hit ⟨i,hi,h⟩⟩

/-- Splitting into projective linear factors. Repetitions are allowed. -/
def Splits : ℕ → (K × K → K) → Prop
  | 0, _ => True
  | n+1, f => ∃ A q, A ≠ (0,0) ∧ Form n q ∧ Splits n q ∧
      ∀ P, f P = wedge P A * q P

/-- An algebraically closed field supplies the root condition. -/
lemma splits_of_roots
    (hr : ∀ m ≤ n, ∀ p : K × K → K, Form (m+1) p → ∃ A, A ≠ (0,0) ∧ p A = 0)
    (hf : Form (n+1) f) : Splits (n+1) f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨A,ha,hz⟩ := hr 0 (by omega) f hf
    obtain ⟨q,hq,he⟩ := factor hf A ha hz
    exact ⟨A,q,ha,hq,True.intro,he⟩
  | succ n ih =>
    obtain ⟨A,ha,hz⟩ := hr (n+1) (by omega) f hf
    obtain ⟨q,hq,he⟩ := factor hf A ha hz
    exact ⟨A,q,ha,hq,ih (fun m hm => hr m (by omega)) hq,he⟩

/-- In a relation a*g+b*h = 0, each linear factor of a divides h.
Cancel one at a time, including multiplicities, until h is constant. -/
lemma short_relation {a b h : K × K → K}
    (hd : Distinct S X) (hc : 2 * (d+1) ≤ S.card)
    (hb : Form (d+1) b) (hg : Form d g) (hm : m ≤ d)
    (hs : Splits (m+1) a) (hh : Form m h)
    (hnb : ∀ P, P ≠ (0,0) → a P = 0 → b P ≠ 0)
    (he : ∀ P, a P*g P + b P*h P = 0) : ∀ P, h P = 0 := by
  induction m generalizing a h with
  | zero =>
    obtain ⟨A,q,ha,_,_,hqa⟩ := hs
    have hz : a A = 0 := by rw [hqa,wedge_self,zero_mul]
    have hu := he A
    rw [hz,zero_mul,zero_add] at hu
    have hzero := (mul_eq_zero.mp hu).resolve_left (hnb A ha hz)
    obtain ⟨c,hc'⟩ := hh
    intro P
    rw [hc',← hc' A,hzero]
  | succ m ih =>
    obtain ⟨A,q,ha,hq,hsq,hqa⟩ := hs
    have hz : a A = 0 := by rw [hqa,wedge_self,zero_mul]
    have hu := he A
    rw [hz,zero_mul,zero_add] at hu
    obtain ⟨r,hr,her⟩ := factor hh A ha ((mul_eq_zero.mp hu).resolve_left (hnb A ha hz))
    obtain ⟨T,ht,hsize,ht'⟩ := avoid_point hd A ha
    have hdeg : d+1+m = m+1+d := by omega
    have hbr := hb.mul hr
    rw [hdeg] at hbr
    have hsmall : ∀ P, q P*g P + b P*r P = 0 := by
      apply roots (hd.mono ht) ((hq.mul hg).add hbr) (by omega)
      intro i hi
      apply (mul_eq_zero.mp (show wedge (X i) A * (q (X i)*g (X i)+b (X i)*r (X i)) = 0 from
        by rw [← he (X i),hqa,her]; ring)).resolve_left (ht' i hi)
    have hn : ∀ P, P ≠ (0,0) → q P = 0 → b P ≠ 0 := by
      intro P hp h0
      apply hnb P hp
      rw [hqa,h0,mul_zero]
    have hzr := ih (by omega) hsq hr hn hsmall
    intro P
    rw [her,hzr,mul_zero]

/-- For split binary forms with no common projective zero, the Sylvester
hypothesis follows from the degree and a sample of 2D distinct points.
This includes the inseparable case, with repeated factors in either form. -/
theorem sylvester_of_split
    (hf₀ : Form (d+1) (fun P => (F P).1)) (hf₁ : Form (d+1) (fun P => (F P).2))
    (hs₀ : Splits (d+1) (fun P => (F P).1)) (hs₁ : Splits (d+1) (fun P => (F P).2))
    (hn : ∀ P, P ≠ (0,0) → F P ≠ (0,0))
    (hd : Distinct S X) (hc : 2 * (d+1) ≤ S.card) : Sylvester d F := by
  apply sylvester_of_no_relation hf₀ hf₁ hd hc
  intro g h hg hh he P
  constructor
  · exact short_relation hd hc hf₀ hh (Nat.le_refl d) hs₁ hg
      (fun Q hq h₁ h₀ => hn Q hq (Prod.ext h₀ h₁)) (fun Q => (add_comm _ _).trans (he Q)) P
  · exact short_relation hd hc hf₁ hg (Nat.le_refl d) hs₀ hh
      (fun Q hq h₀ h₁ => hn Q hq (Prod.ext h₀ h₁)) he P

section BaseChange
variable {L : Type*} [Field L] (φ : K →+* L)

def liftPoint (P : K × K) := (φ P.1,φ P.2)

lemma Form.lift (hf : Form n f) :
    ∃ g : L × L → L, Form n g ∧ ∀ P, g (liftPoint φ P) = φ (f P) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,ha⟩ := hf
    exact ⟨fun _ => φ a, ⟨_,fun _ => rfl⟩,fun P => by simp [ha]⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,he⟩ := hf
    obtain ⟨u',hu',heu⟩ := ih hu
    obtain ⟨v',hv',hev⟩ := ih hv
    refine ⟨fun Q => Q.1*u' Q + Q.2*v' Q, ⟨_,_,hu',hv',fun _ => rfl⟩,fun P => ?_⟩
    simp only [he,heu,hev,map_add,map_mul]
    rfl

lemma lift_distinct (hinj : Function.Injective φ) (hd : Distinct S X) :
    Distinct S (fun i => liftPoint φ (X i)) := by
  constructor
  · intro i hi he
    apply hd.1 i hi
    exact Prod.ext (hinj ((congrArg Prod.fst he).trans (map_zero φ).symm))
      (hinj ((congrArg Prod.snd he).trans (map_zero φ).symm))
  · intro i hi j hj hne
    have h := (map_ne_zero_iff φ hinj).mpr (hd.2 i hi j hj hne)
    simpa only [wedge,liftPoint,map_mul,map_sub] using h

/-- Descent to the coefficient field. It suffices that the two components
split and have no common projective zero after extending scalars. -/
theorem sylvester_of_split_extension (hinj : Function.Injective φ)
    {G : L × L → L × L} (hmap : ∀ P, G (liftPoint φ P) = liftPoint φ (F P))
    (hf₀ : Form (d+1) (fun P => (F P).1)) (hf₁ : Form (d+1) (fun P => (F P).2))
    (hg₀ : Form (d+1) (fun P => (G P).1)) (hg₁ : Form (d+1) (fun P => (G P).2))
    (hs₀ : Splits (d+1) (fun P => (G P).1)) (hs₁ : Splits (d+1) (fun P => (G P).2))
    (hn : ∀ P, P ≠ (0,0) → G P ≠ (0,0))
    (hd : Distinct S X) (hc : 2 * (d+1) ≤ S.card) : Sylvester d F := by
  apply sylvester_of_no_relation hf₀ hf₁ hd hc
  intro u v hu hv he P
  obtain ⟨u',hu',heu⟩ := Form.lift φ hu
  obtain ⟨v',hv',hev⟩ := Form.lift φ hv
  have hd' := lift_distinct φ hinj hd
  have he' : ∀ Q, (G Q).1*u' Q + (G Q).2*v' Q = 0 := by
    apply roots hd' ((hg₀.mul hu').add (hg₁.mul hv')) (by omega)
    intro i _
    simp only [hmap,heu,hev]
    have hz := congrArg φ (he (X i))
    simpa only [liftPoint,map_add,map_mul,map_zero] using hz
  have h₀ := short_relation hd' hc hg₀ hv' (Nat.le_refl d) hs₁ hu'
    (fun Q hq h₁ h₀ => hn Q hq (Prod.ext h₀ h₁)) (fun Q => (add_comm _ _).trans (he' Q))
  have h₁ := short_relation hd' hc hg₁ hu' (Nat.le_refl d) hs₀ hv'
    (fun Q hq h₀ h₁ => hn Q hq (Prod.ext h₀ h₁)) he'
  exact ⟨hinj (by rw [← heu,h₀,map_zero]), hinj (by rw [← hev,h₁,map_zero])⟩

/-- Evaluation commutes with coefficient extension for monomial expansions. -/
lemma lift_comb (n : ℕ) (a : ℕ → K) (P : K × K) :
    comb n (fun i => φ (a i)) (liftPoint φ P) = φ (comb n a P) := by
  simp only [comb,mono,liftPoint,map_sum,map_mul,map_pow]

/-- Concrete coefficient version of the splitting-field criterion. -/
theorem sylvester_coefficients (hinj : Function.Injective φ) (a b : ℕ → K)
    (hs₀ : Splits (d+1) (comb (d+1) (fun i => φ (a i))))
    (hs₁ : Splits (d+1) (comb (d+1) (fun i => φ (b i))))
    (hn : ∀ P : L × L, P ≠ (0,0) →
      (comb (d+1) (fun i => φ (a i)) P, comb (d+1) (fun i => φ (b i)) P) ≠ (0,0))
    (hd : Distinct S X) (hc : 2 * (d+1) ≤ S.card) :
    Sylvester d (fun P => (comb (d+1) a P,comb (d+1) b P)) := by
  apply sylvester_of_split_extension φ hinj
    (G := fun P => (comb (d+1) (fun i => φ (a i)) P,comb (d+1) (fun i => φ (b i)) P))
    _ (comb_form _ a) (comb_form _ b) (comb_form _ _) (comb_form _ _) hs₀ hs₁ hn hd hc
  intro P
  exact Prod.ext (lift_comb φ _ _ _) (lift_comb φ _ _ _)
end BaseChange

/-- Each input supplies one linear equation on the two coefficient blocks. -/
def interpolationRow (d : ℕ) (a b : ℕ → K) (P : K × K) (j : Bool × ℕ) :=
  mono (d+1) j.2 P * (if j.1 then -comb (d+1) a P else comb (d+1) b P)

def columns (d : ℕ) := ({false,true} : Finset Bool) ×ˢ range (d+2)

lemma interpolationRow_sum (d : ℕ) (a b : ℕ → K) (P : K × K) (c : Bool × ℕ → K) :
    (∑ j ∈ columns d, c j * interpolationRow d a b P j) =
      wedge (comb (d+1) (fun i => c (false,i)) P,comb (d+1) (fun i => c (true,i)) P)
        (comb (d+1) a P,comb (d+1) b P) := by
  rw [columns,sum_product,sum_insert (by simp),sum_singleton]
  simp only [interpolationRow,wedge,comb,Bool.false_eq_true,ite_false,ite_true,
    mul_neg,sum_neg_distrib,sub_eq_add_neg,sum_mul,mul_assoc]

/-- Deleting any column with nonzero coefficient in the defining pair
leaves a square submatrix with independent rows. -/
theorem interpolation_rank (a b : ℕ → K)
    (hs : Sylvester d (fun P => (comb (d+1) a P, comb (d+1) b P)))
    (hd : Distinct S X) (hc : S.card = 2 * (d+1) + 1)
    (j : Bool × ℕ) (hj : j ∈ columns d)
    (hn : (if j.1 then b j.2 else a j.2) ≠ 0) :
    RowsIndependent S ((columns d).erase j) (fun i => interpolationRow d a b (X i)) := by
  have hcard : ((columns d).erase j).card = S.card := by
    rw [card_erase_of_mem hj,columns,card_product,card_range]
    have h : ({false,true} : Finset Bool).card = 2 := by simp
    rw [h]
    omega
  have hr : RowsIndependent ((columns d).erase j) S
      (fun k i => interpolationRow d a b (X i) k) := by
    intro c hz
    let e := fun k => if k = j then 0 else c k
    have hw (i) (hi : i ∈ S) :
        (∑ k ∈ columns d, e k * interpolationRow d a b (X i) k) = 0 := by
      rw [← sum_erase_add _ _ hj]
      have hh : ∑ k ∈ (columns d).erase j, e k * interpolationRow d a b (X i) k =
          ∑ k ∈ (columns d).erase j, c k * interpolationRow d a b (X i) k := by
        apply sum_congr rfl
        intro k hk
        simp [e,(mem_erase.mp hk).1]
      rw [hh,hz i hi]
      simp [e]
    obtain ⟨r,hr⟩ := interpolation_coefficients a b (fun i => e (false,i))
      (fun i => e (true,i)) hs hd hc
      (fun i hi => (interpolationRow_sum d a b (X i) e).symm.trans (hw i hi))
    have hall (k) (hk : k ∈ columns d) : e k = r * (if k.1 then b k.2 else a k.2) := by
      obtain ⟨u,i⟩ := k
      have h := hr i (mem_product.mp hk).2
      cases u
      · exact h.1
      · exact h.2
    have he : e j = 0 := by simp [e]
    have hzero := (mul_eq_zero.mp ((hall j hj).symm.trans he)).resolve_right hn
    intro k hk
    obtain ⟨hne,hm⟩ := mem_erase.mp hk
    simpa [e,hne,hzero] using hall k hm
  exact hr.transpose hcard

/-- The interpolation matrix has full row rank without a choice of pivot. -/
theorem interpolation_full_row_rank (a b : ℕ → K)
    (hs : Sylvester d (fun P => (comb (d+1) a P, comb (d+1) b P)))
    (hd : Distinct S X) (hc : S.card = 2 * (d+1) + 1) :
    RowsIndependent S (columns d) (fun i => interpolationRow d a b (X i)) := by
  have hp : ∃ j ∈ columns d, (if j.1 then b j.2 else a j.2) ≠ 0 := by
    by_contra h
    have he (j : Bool × ℕ) (hj : j ∈ columns d) :
        (if j.1 then b j.2 else a j.2) = 0 :=
      Classical.byContradiction (fun ne => h ⟨j,hj,ne⟩)
    apply hs.nonzero (P := (1,0)) (by simp)
    apply Prod.ext
    · simp only [comb]
      apply sum_eq_zero
      intro i hi
      have ha : a i = 0 := he (false,i) (mem_product.mpr ⟨by simp,hi⟩)
      rw [ha,zero_mul]
    · simp only [comb]
      apply sum_eq_zero
      intro i hi
      have hb : b i = 0 := he (true,i) (mem_product.mpr ⟨by simp,hi⟩)
      rw [hb,zero_mul]
  obtain ⟨j,hj,hn⟩ := hp
  intro c hz
  exact interpolation_rank a b hs hd hc j hj hn c (fun k hk => hz k (mem_of_mem_erase hk))

/-- Both kernels of the digit evaluation matrix vanish over the coefficient
field. The geometric hypotheses may be checked in a splitting field. -/
theorem digit_basis {L : Type*} [Field L] (φ : K →+* L) (hinj : Function.Injective φ)
    (a b : ℕ → K) (t : ℕ)
    (hs₀ : Splits (d+1) (comb (d+1) (fun i => φ (a i))))
    (hs₁ : Splits (d+1) (comb (d+1) (fun i => φ (b i))))
    (hn : ∀ P : L × L, P ≠ (0,0) →
      (comb (d+1) (fun i => φ (a i)) P, comb (d+1) (fun i => φ (b i)) P) ≠ (0,0))
    (hd : Distinct S X) (hc : S.card = (d+1)^t) (hsize : 2 * (d+1) ≤ S.card) :
    let G := fun P => (comb (d+1) a P, comb (d+1) b P)
    RowsIndependent S (words d t) (fun i w => Q d G w (X i)) ∧
      RowsIndependent (words d t) S (fun w i => Q d G w (X i)) := by
  have hs := sylvester_coefficients φ hinj a b hs₀ hs₁ hn hd hsize
  exact ⟨row_independent hs t hd hc, column_independent hs t hd hc⟩

end MortBasis

import MS.Target
import MS.Good
import MS.Vandermonde

/-! Reduction to a field of definition and finite-place good reduction.
All finite supports, weighted sums and local representatives are chosen here. -/

namespace Morton
open MortBasis MortAbsolute MortCross MortAnchors NumberField Finset Interpolation
open OAI.NumberTheory.Vojta.Unbounded
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {α : Type} [DecidableEq α]
  {d D t : ℕ} {A B H η : ℝ} {f : α → α} {S T : Finset α}

def pairH (Y : E × E) := Height.logHeight ![Y.1,Y.2] / (Module.finrank ℚ E : ℝ)

lemma pairH_project (Y : E × E) : pairH Y = ordinary (project Y) := by
  unfold pairH project
  rw [← Height.logHeight₁_div_eq_logHeight]
  split
  · next h => rw [h,div_zero,Height.logHeight₁_zero,zero_div]; rfl
  · rfl

/-- Everything here is independent of t and the length of the abc relation.
The hypothesis on iterates is only for points of the finite sample. -/
structure Descent (S T : Finset α) (f : α → α) (d D : ℕ) (A B H η : ℝ) where
  K : Type
  [fieldK : Field K]
  [nf : NumberField K]
  degree : Module.finrank ℚ K ≤ D
  ram : charge ℚ K ≤ A * H
  X : α → K × K
  distinct : Distinct T X
  F : Presentation K d
  agrees : ∀ p ∈ S, wedge (X (f p)) (F.F (X p)) = 0
  lower : ∀ (M : Change K) (a b : ℕ → K), pair d a b = M.conjugate F.F →
    H - 1 ≤ coefficientHeight d a b
  rep : ∃ a b, pair d a b = F.F ∧ coefficientHeight d a b = H - 1
  iter : ∀ p ∈ T, ∀ n : ℕ, pairH (F.F^[n] (X p)) ≤ B * H + (d : ℝ)^n * d * η * H

/-- The bad-prime budget, normalized action and digit determinant in a good
fiber. This condition contains no small-height points or abc input. -/
structure Fiber (V : Finset (FinitePlace E)) (F : Presentation E d)
    (t : ℕ) (B H : ℝ) where
  bad : FinitePlace E → Bool
  a : Place E → E
  ne : ∀ v ∈ (places V bad).V, a v ≠ 0
  bound : (places V bad).badCost ≤ B * H
  acts : ∀ v ∈ (places V bad).V, Local.good (places V bad) v → ∀ Y, Y ≠ (0,0) →
    logNorm v (F.F Y) + wlog v (a v) = d * logNorm v Y
  unit : ∀ v ∈ (places V bad).V, Local.good (places V bad) v →
    wlog v (Local.Vandermonde.scalar F t * Local.rowScale d t (a v)^(d^t)) = 0

def GoodReduction (d : ℕ) (B : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : Presentation K d) (a b : ℕ → K),
    pair d a b = F.F → ∀ t : ℕ, 1 ≤ t → ∀ W : Finset (FinitePlace K),
    ∃ V : Finset (FinitePlace K), W ⊆ V ∧
      Nonempty (Fiber V F t B (1 + coefficientHeight d a b))

omit [NumberField E] in
lemma iterate_ne (F : Presentation E d) {Y : E × E} (hy : Y ≠ (0,0)) (n : ℕ) :
    F.F^[n] Y ≠ (0,0) := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact F.sylvester.nonzero ih

theorem model_exists (X : α → E × E) (F : Presentation E d) (T : Finset α)
    (hd : 2 ≤ d) (ht : 1 ≤ t) (dis : Distinct T X)
    (lower : ∀ (M : Change E) (a b : ℕ → E), pair d a b = M.conjugate F.F →
      H - 1 ≤ coefficientHeight d a b)
    (rep : ∃ a b, pair d a b = F.F ∧ coefficientHeight d a b = H - 1)
    (it : ∀ p ∈ T, ∀ n : ℕ, pairH (F.F^[n] (X p)) ≤ B * H + (d : ℝ)^n * d * η * H)
    (good : GoodReduction d B) (W : Finset (FinitePlace E)) :
    ∃ V : Finset (FinitePlace E), W ⊆ V ∧
      Nonempty (Model E V T X F t B H η (logNat (2*d+1).factorial)) := by
  let c := Local.Vandermonde.scalar F t
  let Z := fun q : α × ℕ => F.F^[q.2] (X q.1)
  let R := (T ×ˢ T ×ˢ T ×ˢ T).image
    (fun u => ratio X u.1 u.2.1 u.2.2.1 u.2.2.2)
  let L := (T ×ˢ T).image (fun q => wedge (X q.1) (X q.2))
  let J := T ×ˢ range t
  let U := insert c (L ∪ R ∪ J.image (fun q => (Z q).1) ∪ J.image (fun q => (Z q).2))
  obtain ⟨V₀,h₀⟩ := exists_support (U.filter (· ≠ 0)).toList (fun _ h =>
    (mem_filter.mp (mem_toList.mp h)).2)
  obtain ⟨a,b,hf,hh⟩ := rep
  obtain ⟨V,hv,hg⟩ := good E F a b hf t ht (W ∪ V₀)
  rw [hh,show 1 + (H - 1) = H by ring] at hg
  obtain ⟨G⟩ := hg
  have hu (v : FinitePlace E) (h : v ∉ V) (x : E) (hx : x ∈ U) (hne : x ≠ 0) : v x = 1 :=
    h₀ v (fun he => h (hv (mem_union_right _ he))) x
      (mem_toList.mpr (mem_filter.mpr ⟨hx,hne⟩))
  have hc : ∑ v ∈ (places V G.bad).V, (places V G.bad).log v c = 0 :=
    balance V G.bad (Local.Vandermonde.scalar_ne F hd t) (fun v h =>
      hu v h c (mem_insert_self ..) (Local.Vandermonde.scalar_ne F hd t))
  have hw (p) (hp : p ∈ T) (q) (hq : q ∈ T) (hn : p ≠ q) :
      ∑ v ∈ (places V G.bad).V, (places V G.bad).log v (wedge (X p) (X q)) = 0 := by
    have hl : wedge (X p) (X q) ∈ L := mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩
    have hnz := dis.2 p hp q hq hn
    exact balance V G.bad hnz fun v h => hu v h _ (by simp [U,hl]) hnz

  have hi (p) (hp : p ∈ T) (n) (hn : n ∈ range t) :
      (∑ v ∈ (places V G.bad).V, (laws V G.bad).norm v (F.F^[n] (X p))) ≤
        B * H + (d : ℝ)^n * d * η * H := by
    apply le_trans _ (it p hp n)
    have hy := iterate_ne F (dis.1 p hp) n
    apply le_of_eq
    apply pair_height V G.bad hy
    intro v h
    have hj : (p,n) ∈ J := mem_product.mpr ⟨hp,hn⟩
    have h₁ := mem_image_of_mem (fun q => (Z q).1) hj
    have h₂ := mem_image_of_mem (fun q => (Z q).2) hj
    exact OneStep.max_unit v hy (hu v h (Z (p,n)).1 (by simp [U,h₁]))
      (hu v h (Z (p,n)).2 (by simp [U,h₂]))
  let I := Local.Input.ofDigits (F := F) (t := t) (B := B) (H := H) (η := η)
    (laws V G.bad) hd dis
    (fun v p q => order V G.bad v (X p) (X q)) G.a G.ne
    (fun v p => primitiveScalar v (X p))
    (fun v _ p hp => scalar_ne v (dis.1 p hp))
    (fun v _ _ p hp => primitive V G.bad v (dis.1 p hp))
    (fun v _ hg p hp q hq hn => valuation V G.bad v (dis.1 p hp) (dis.1 q hq)
      (dis.2 p hp q hq hn) hg) G.acts G.unit hc hw hi
  refine ⟨V,subset_union_left.trans hv,⟨G.bad,I,G.bound,rfl,?_⟩⟩
  refine I.interpolationData le_rfl (arch_out V G.bad) ?_
    (minimal_of_product (product_formula V G.bad)
      (minimum_height V G.bad (by omega : 1 ≤ d) F.sylvester lower))
  intro x y z hv' p hp v hvn
  cases v with
  | inl w => exact (hvn (by simp [places])).elim
  | inr w =>
    have h : w ∉ V := by simpa [places] using hvn
    have hm : ratio X x y z p ∈ R := mem_image.mpr
      ⟨(x,y,z,p),by simp [hv'.1,hv'.2.1,hv'.2.2.1,hp],rfl⟩
    by_cases hn : ratio X x y z p = 0
    · rw [hn,log_zero]
    have hf' := hu w h _ (by simp [U,hm] : ratio X x y z p ∈ U) hn
    exact ((finite_log_zero V G.bad w hn).mpr ((finite_abs_one w _).mp hf')).le

theorem Descent.frame (G : Descent S T f d D A B H η)
    (hd : 2 ≤ d) (ht : 1 ≤ t) (good : GoodReduction d B) :
    Nonempty (Frame S T f d D t A B H η (logNat (2*d+1).factorial)) := by
  let _ := G.fieldK
  let _ := G.nf
  exact ⟨G.K,G.degree,G.ram,G.X,G.F,G.agrees,
    model_exists G.X G.F T hd ht G.distinct G.lower G.rep G.iter good⟩

theorem good_reduction (hd : 2 ≤ d) (hB : (↑(2*d) : ℝ)^2 ≤ B) : GoodReduction d B := by
  intro K _ _ F a b hf t _ W
  obtain ⟨D,hD⟩ := Reduction.all_supports F (by omega : 1 ≤ d) hf hB
  obtain ⟨hne,hbound,ha,_⟩ := hD W
  exact ⟨W,subset_rfl,⟨Reduction.bad D,Reduction.normalizer d a b,hne,hbound,ha,
    Local.Good.number_unit W D hd F hf t⟩⟩

end
end Morton

import Mathlib.Topology.Maps.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Three parts of the proposed deduction, conditional on the stated data.
No scheme-theoretic or arithmetic geometry input is formalized here.
-/
namespace SingleAdjoint

section Transfer
variable {X Y L P : Type*} [TopologicalSpace L] [TopologicalSpace P]

/-- L is the graph closure, P its pullback by g. On geometric points we
use the Zariski topologies of these varieties themselves. The function
u is extended arbitrarily off its regular locus U. -/
structure GraphData (L P : Type*) [TopologicalSpace L] [TopologicalSpace P]
    (g : X → X) (f : Y → Y) (u : X → Y) (U : Set X) where
  base : L → X
  val : L → Y
  left : P → X
  right : P → L
  square : ∀ p, base (right p) = g (left p)
  lift : ∀ x z, base z = g x → ∃ p, left p = x ∧ right p = z
  /-- Finiteness and surjectivity over a normal variety give this. -/
  open_map : IsOpenMap right
  dense_graph : Dense {z | base z ∈ U}
  /-- Separatedness gives closedness of equality over the regular locus. -/
  open_bad : IsOpen {p | left p ∈ U ∧ val (right p) ≠ f (u (left p))}
  regular : ∀ z, base z ∈ U → val z = u (base z)
  /-- Proper birational graph projection and normality of X. -/
  singleton : ∀ x y, (∀ z, base z = x → val z = y) → x ∈ U ∧ u x = y
  commute : ∀ x, x ∈ U → g x ∈ U → u (g x) = f (u x)

variable {g : X → X} {f : Y → Y} {u : X → Y} {U : Set X}
variable (G : GraphData L P g f u U)

include G in
theorem forward {x : X} (hx : x ∈ U) : g x ∈ U ∧ u (g x) = f (u x) := by
  apply G.singleton
  intro z hz
  obtain ⟨p, hl, hr⟩ := G.lift x z hz
  by_contra bad
  have hne : (G.right '' {t | G.left t ∈ U ∧
      G.val (G.right t) ≠ f (u (G.left t))}).Nonempty :=
    ⟨z, p, ⟨hl.symm ▸ hx, by rw [hl, hr]; exact bad⟩, hr⟩
  obtain ⟨_, hreg, t, ⟨ht, hne'⟩, rfl⟩ :=
    G.dense_graph.exists_mem_open (G.open_map _ G.open_bad) hne
  change G.base (G.right t) ∈ U at hreg
  apply hne'
  rw [G.regular _ hreg, G.square]
  apply G.commute _ ht
  rwa [← G.square]

include G in
theorem all_iterates {x : X} (hx : x ∈ U) (n : ℕ) :
    g^[n] x ∈ U ∧ u (g^[n] x) = f^[n] (u x) := by
  induction n with
  | zero => exact ⟨hx, rfl⟩
  | succ n ih =>
    obtain ⟨hu, he⟩ := forward G ih.1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hu, he.trans (congrArg f ih.2)⟩

include G in
theorem transfer {x : X} (hx : x ∈ U) {a b : ℕ} (hab : a < b)
    (repeat_eq : g^[a] x = g^[b] x) :
    ∃ i j : ℕ, i < j ∧ f^[i] (u x) = f^[j] (u x) := by
  refine ⟨a, b, hab, ?_⟩
  rw [← (all_iterates G hx a).2, ← (all_iterates G hx b).2, repeat_eq]

end Transfer

/-- For arbitrary real local log norms, independent binary choices attain
exactly the sum of the local maxima. -/
theorem local_max {I : Type*} (s : Finset I) (a : I → Bool → ℝ) :
    IsGreatest (Set.range (fun c : I → Bool => ∑ i ∈ s, a i (c i)))
      (∑ i ∈ s, max (a i false) (a i true)) := by
  classical
  constructor
  · refine ⟨fun i => if a i false ≤ a i true then true else false, ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    dsimp
    split
    · next h => exact (max_eq_right h).symm
    · next h => exact (max_eq_left (le_of_not_ge h)).symm
  · rintro _ ⟨c, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    cases c i
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- The final contradiction after division by the number of blocks. Even
the coefficient of epsilon may depend on the block count. The additive
error is arbitrary for fixed parameters, and H is arbitrarily large. -/
theorem contradiction_from_height_bounds (A B e : ℝ) (he : 1 < e)
    (C : ℕ → ℝ) (pos : ∀ h : ℕ, 0 < h → 0 < C h)
    (bounds : ∀ h m : ℕ, 0 < h → 0 < m → ∀ ε : ℚ, 0 < ε →
      ∃ D : ℝ, ∀ L : ℝ, ∃ H : ℝ, L < H ∧
        H ≤ (A / h + B / e^m + (ε : ℝ) * C h) * H + D) : False := by
  obtain ⟨h, hh⟩ := exists_nat_gt (max 0 (4*A))
  have hp : (0 : ℝ) < h := lt_of_le_of_lt (le_max_left _ _) hh
  have hpos : 0 < h := by exact_mod_cast hp
  have ha : A / h < (1:ℝ)/4 := by
    apply (div_lt_iff₀ hp).mpr
    linarith [lt_of_le_of_lt (le_max_right _ _) hh]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 1 (4*B)) he
  have hm1 : 1 < e^m := lt_of_le_of_lt (le_max_left _ _) hm
  have mpos : 0 < m := by
    cases m with
    | zero => simp at hm1
    | succ n => exact Nat.succ_pos n
  have hpow : 0 < e^m := by linarith
  have hb : B / e^m < (1:ℝ)/4 := by
    apply (div_lt_iff₀ hpow).mpr
    linarith [lt_of_le_of_lt (le_max_right _ _) hm]
  have hc := pos h hpos
  obtain ⟨ε,hε,hε'⟩ := exists_rat_btwn (div_pos (by norm_num : (0:ℝ) < 1/4) hc)
  have eps : (0:ℚ) < ε := by exact_mod_cast hε
  have hsmall := (lt_div_iff₀ hc).mp hε'
  obtain ⟨D, hd⟩ := bounds h m hpos mpos ε eps
  obtain ⟨H,hH,hineq⟩ := hd (max 0 (4*D))
  have hpH : 0 < H := lt_of_le_of_lt (le_max_left _ _) hH
  have herr : 4*D < H := lt_of_le_of_lt (le_max_right _ _) hH
  have hsum : A / h + B / e^m + (ε:ℝ)*C h < (3:ℝ)/4 := by linarith
  linarith [mul_lt_mul_of_pos_right hsum hpH]

end SingleAdjoint

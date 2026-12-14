import MSPN.Comparison
import MSPN.Avoidance
import MSPN.Target
import MSPN.UniformCount

/-!
# Conditional reduction in arbitrary dimension

Construction of the family and extension of sections are hypotheses.
Here the position-wise open conditions become one finite comparison.
-/
namespace MSPN
open Filter Module
open scoped Classical
noncomputable section

variable {N d D : ℕ} {seq : ∀ i, Large N d D i}

/-- A model over a subsequence of the original fields. No product topology
is imposed on spaces of configurations. -/
structure Model (seq : ∀ i, Large N d D i) where
  sub : ℕ → ℕ
  increasing : StrictMono sub
  p : Rates
  H : ℕ → ℝ
  X : ℕ → Type
  [top : ∀ n, TopologicalSpace (X n)]
  [irr : ∀ n, IrreducibleSpace (X n)]
  marks : ∀ n, Set (X n)
  dense : ∀ n, Dense (marks n)
  val : ∀ n, X n → ∀ i, Fin n → Fin p.J → Fin 2 → (seq (sub i)).K

attribute [instance] Model.top Model.irr

def Generically {X : Type} [TopologicalSpace X] (T : Set X) (P : X → Prop) : Prop :=
  ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ T, x ∈ U → P x

theorem generic_together {X I : Type} [TopologicalSpace X] [IrreducibleSpace X]
    [Finite I] {T : Set X} (hT : Dense T) {P : I → X → Prop}
    (h : ∀ i, Generically T (P i)) : ∃ x ∈ T, ∀ i, P i x := by
  unfold Generically at h
  choose U ho hn hh using h
  obtain ⟨x, hx, hu⟩ := simultaneous_avoidance (Y := fun _ : I => X)
    hT (fun _ => id) (fun _ => continuous_id) (fun _ => denseRange_id) U ho hn
  exact ⟨x,hx,fun i => hh i x hx (hu i)⟩

namespace Model
variable (M : Model seq)

def Row (n : ℕ) (x : M.X n) : Prop :=
  ∀ᶠ E : ℝ in atTop, ∀ᶠ i : ℕ in atTop,
    (∀ b j, M.val n x i b j ≠ 0) ∧
    (∀ b, Lower M.p (M.H i) E (M.val n x i b))

def Col (n m : ℕ) (ε : ℚ) (j : Fin M.p.J) (x : M.X n) : Prop :=
  ∀ᶠ E : ℝ in atTop, ∀ᶠ i : ℕ in atTop,
    Upper M.p m ε (M.H i) E (fun b => M.val n x i b j)

def Reconstructs : Prop :=
  ∀ n : ℕ, 0 < n → Generically (M.marks n) (M.Row n)

def Extends : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ ε : ℚ, 0 < ε → ∀ j : Fin M.p.J,
    Generically (M.marks n) (M.Col n m ε j)

theorem simultaneous (lo : M.Reconstructs) (up : M.Extends)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (ε : ℚ) (hε : 0 < ε) :
    ∃ x ∈ M.marks n, M.Row n x ∧ ∀ j, M.Col n m ε j x := by
  let P : Option (Fin M.p.J) → M.X n → Prop := fun j =>
    match j with
    | none => M.Row n
    | some t => M.Col n m ε t
  have h : ∀ j, Generically (M.marks n) (P j) := by
    rintro (_|j)
    · exact lo n hn
    · exact up n m hn hm ε hε j
  obtain ⟨x,hx,hh⟩ := generic_together (M.dense n) h
  exact ⟨x,hx,hh none,fun j => hh (some j)⟩

theorem incompatible (big : Tendsto M.H atTop atTop)
    (lo : M.Reconstructs) (up : M.Extends) : False := by
  apply no_configurations D M.p
  intro n m hn hm ε hε
  obtain ⟨x,_,hr,hc⟩ := M.simultaneous lo up n m hn hm ε hε
  unfold Row at hr
  unfold Col at hc
  obtain ⟨E,hE,hlo,hup⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and (hr.and (eventually_all.mpr hc))).exists
  refine ⟨E,hE,fun U => ?_⟩
  obtain ⟨i, hi, hi', ⟨hnz, hl⟩, hu⟩ :=
    ((big.eventually (eventually_gt_atTop U)).and
     ((big.eventually (eventually_ge_atTop 1)).and (hlo.and (eventually_all.mpr hup)))).exists
  exact ⟨M.H i,hi,hi',(seq (M.sub i)).K, inferInstance, inferInstance,
    (seq (M.sub i)).degree,M.val n x i,hnz,hl,hu⟩
end Model
end
end MSPN

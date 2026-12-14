import MS.Arithmetic
import MS.Projective
import MS.HeightChange
import MS.Estimate

/-! Uniform bounds on the projective line. Here the index type ranges over
all presentations over fields of degree at most D. -/
namespace Morton
open MortOrbit Filter Finset
noncomputable section
open scoped Classical Topology

lemma complete_real : HasInfima ℝ := by
  intro u h
  have hb : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n,rfl⟩; exact h n⟩
  exact ⟨sInf (Set.range u), fun n => csInf_le hb (Set.mem_range_self n),
    fun y hy => le_csInf (Set.range_nonempty u) (by rintro _ ⟨n,rfl⟩; exact hy n)⟩

lemma roots_real (x : ℝ) (hx : 0 ≤ x) : ∃ s : ℝ, 0 ≤ s ∧ s^2 = x :=
  ⟨Real.sqrt x, Real.sqrt_nonneg x, Real.sq_sqrt hx⟩

lemma arch_real (x : ℝ) : ∃ n : ℕ, x ≤ (n : ℝ) := exists_nat_ge x

variable {d D : ℕ}

/-- The limit formula follows from the two uniform comparison bounds. -/
theorem Canonical.limit {α : Type*} {f : α → α} {g h : α → ℝ} {E : ℝ}
    (can : Canonical f g h d E) (hd : 2 ≤ d) (p : α) :
    Tendsto (fun n : ℕ => g (f^[n] p) / (d : ℝ)^n) atTop (𝓝 (h p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (E / ε)
  refine ⟨max 5 N, ?_⟩
  intro n hn
  have hn5 : 5 ≤ n := by omega
  have hn2 : n ≤ n^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hdn : (N : ℝ) ≤ (d : ℝ)^n := by
    rw [← Nat.cast_pow,Nat.cast_le]
    exact le_trans (by omega : N ≤ n^2+1) (MortParameters.quadratic_le_pow hd hn5)
  have hlt := (div_lt_iff₀ hε).mp (hN.trans_le hdn)
  have hpos : 0 < (d : ℝ)^n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  obtain ⟨h₁,h₂⟩ := can.compare p n
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith

/-- All rational maps in the homogeneous presentation, over varying fields.
There is no chosen frame or height in the index. -/
structure System (d D : ℕ) where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  degree : Module.finrank ℚ K ≤ D
  F : Presentation K d

attribute [instance] System.field System.nf

namespace System
variable (i : System d D)

def best : Minimizer i.F := Classical.choice (minimizer i.F)
def H : ℝ := i.best.height
abbrev Points := Option i.K
def original : i.Points → i.Points := i.F.action
def change : i.Points ≃ i.Points := coordinate i.best.M
def f (x : i.Points) : i.Points := i.change (i.original (i.change.symm x))
def g (x : i.Points) : ℝ := ordinary x

theorem action (p : i.Points) :
    i.f p = project (i.best.M.conjugate i.F.F (lift p)) := by
  unfold f original change
  rw [conjugation]
  change project (i.best.M.conjugate i.F.F (lift (i.change (i.change.symm p)))) = _
  rw [Equiv.apply_symm_apply]

theorem iterate (p : i.Points) (n : ℕ) :
    i.f^[n] (i.change p) = i.change (i.original^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,f,Equiv.symm_apply_apply]

theorem preperiodic (p : i.Points) :
    Preperiodic i.f (i.change p) ↔ Preperiodic i.original p := by
  simp only [Preperiodic,iterate,Equiv.apply_eq_iff_eq]

end System

/-- Both cardinalities count points over the original field. The limit is
taken in the original coordinates. The orbit in the statement is the original
orbit, including any initial tail. -/
def ProjectiveLine (d D : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ L : ℕ, ∀ i : System d D, ∃ h : i.Points → ℝ,
    (∀ p, Tendsto (fun n : ℕ => ordinary (i.original^[n] p) / (d : ℝ)^n)
      atTop (𝓝 (h p))) ∧
    (∀ p, 0 ≤ h p ∧ h (i.original p) = d * h p) ∧
    (∃ S : Finset i.Points, S.card ≤ L ∧ ∀ p, p ∈ S ↔ h p ≤ η * i.H) ∧
    (∀ p, Preperiodic i.original p ↔ h p = 0) ∧
    (∃ S : Finset i.Points, S.card ≤ L ∧ ∀ p, p ∈ S ↔ Preperiodic i.original p) ∧
    (∀ p, ¬Preperiodic i.original p → (η / (d : ℝ)^L) * i.H < h p)

def MortonSilvermanP1 (d D : ℕ) : Prop :=
  ∃ L : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
    ∀ F : Presentation K d, ∃ S : Finset (Option K),
      S.card ≤ L ∧ ∀ p, p ∈ S ↔ Preperiodic F.action p

theorem ProjectiveLine.uniformity (h : ProjectiveLine d D) : MortonSilvermanP1 d D := by
  obtain ⟨_,_,L,hL⟩ := h
  refine ⟨L,?_⟩
  intro K _ _ hk F
  let i : System d D := ⟨K,hk,F⟩
  obtain ⟨_,_,_,_,_,hs,_⟩ := hL i
  exact hs

open OAI.NumberTheory.Vojta.Unbounded

theorem projective_line (abc : SharpHigherAbc) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (A B J : ℝ) (hB : (↑(2*d) : ℝ)^2 ≤ B)
    (frames : Frames (I := System d D) System.f System.g System.H d D A B J) :
    ProjectiveLine d D := by
  have step (i : System d D) : Estimate i.f i.g d (B * i.H) :=
    OneStep.minimizing_estimate i.best hd hB i.f i.action
  choose h hc using fun i => (step i).construct hd complete_real
  have hb := bounded_part System.f System.g h System.H d B ((sq_nonneg _).trans hB) hc (by
    intro X
    obtain ⟨N,hn⟩ := uniform_northcott D X
    exact ⟨N,fun i => hn i.K i.degree⟩)
  have hH (i : System d D) : 1 ≤ i.H := i.best.one_le
  have ha := realize abc System.f System.g h System.H hd hD hH hc frames
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by rw [← Nat.cast_one,Nat.cast_le]; omega
  obtain ⟨η,he,_,L,hsmall,hres⟩ := uniform System.f h System.H d hd arch_real roots_real hH
    (fun i => (hc i).nn) (fun i => (hc i).scale) A B J _ (Real.log_nonneg hd') hb ha
  refine ⟨η,he,L,?_⟩
  intro i
  obtain ⟨hz,⟨T,ht,ht'⟩,hw⟩ := hres i
  obtain ⟨S,hs,hs'⟩ := MortOrbit.enumerate (fun p => h i p ≤ η * i.H) L (hsmall i)
  refine ⟨fun p => h i (i.change p), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    apply tendsto_of_coordinate i.best.M (fun n => i.original^[n] p) hd
    have hlim := (hc i).limit hd (i.change p)
    simp only [System.iterate] at hlim
    exact hlim
  · intro p
    refine ⟨(hc i).nn _, ?_⟩
    simpa only [System.f, Equiv.symm_apply_apply] using (hc i).scale (i.change p)
  · refine ⟨S.map i.change.symm.toEmbedding, by simpa using hs, ?_⟩
    intro p
    simp [hs']
  · intro p
    exact (i.preperiodic p).symm.trans (hz _)
  · refine ⟨T.map i.change.symm.toEmbedding, by simpa using ht, ?_⟩
    intro p
    simp [ht',System.preperiodic]
  · intro p hp
    exact hw _ (fun hh => hp ((i.preperiodic p).mp hh))

end
end Morton

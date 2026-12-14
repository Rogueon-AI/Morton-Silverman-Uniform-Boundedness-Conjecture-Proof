import MS.Local
import MS.Higher
import MS.Absolute
import MS.Canonical
import MS.Northcott

/-! The remaining local and field-of-definition obligations. No exceptional
polynomial or length of the signed relation occurs in this interface. -/
namespace Morton
open Finset NumberField MortAnchors MortCross MortBasis MortAbsolute
open OAI.NumberTheory.Vojta.Unbounded
noncomputable section
variable {α : Type} [DecidableEq α] {E : Type} [Field E] [NumberField E]
variable {d D t : ℕ} {A B J H η : ℝ} {S T : Finset α} {f : α → α}

structure Model (E : Type) [Field E] [NumberField E] (V : Finset (FinitePlace E))
    (T : Finset α) (X : α → E × E) (F : Presentation E d)
    (t : ℕ) (B H η J : ℝ) where
  bad : FinitePlace E → Bool
  L : Local.Input (places V bad) T X F t B H η
  bad_bound : (places V bad).badCost ≤ B * H
  degreeLog : L.logNat d = Real.log d
  interpolation : Interpolation.Data (places V bad) T X F.F d H J

/-- The same field and frame must work after any needed finite enlargement
of support. In particular they may depend on the sample. -/
structure Frame (S T : Finset α) (f : α → α) (d D t : ℕ) (A B H η J : ℝ) where
  K : Type
  [fieldK : Field K]
  [nf : NumberField K]
  degree : Module.finrank ℚ K ≤ D
  ram : charge ℚ K ≤ A * H
  X : α → K × K
  F : Presentation K d
  agrees : ∀ p ∈ S, wedge (X (f p)) (F.F (X p)) = 0
  localData : ∀ W : Finset (FinitePlace K), ∃ V : Finset (FinitePlace K),
    W ⊆ V ∧ Nonempty (Model K V T X F t B H η J)

omit [DecidableEq α] [NumberField E] in
private theorem all_ratios (T : Finset α) (X : α → E × E) :
    ∃ U : Finset E, (∀ u ∈ U, Morton.regular u) ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ p ∈ T,
        Morton.regular (ratio X x y z p) → ratio X x y z p ∈ U := by
  classical
  let R := (T ×ˢ T ×ˢ T ×ˢ T).image
    (fun u => ratio X u.1 u.2.1 u.2.2.1 u.2.2.2)
  refine ⟨R.filter Morton.regular, fun _ hu => (mem_filter.mp hu).2, ?_⟩
  intro x hx y hy z hz p hp hr
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y,z,p),by simp [hx,hy,hz,hp],rfl⟩,hr⟩

variable {I : Type*} {P : I → Type} [∀ i, DecidableEq (P i)]

def Frames (f : (i : I) → P i → P i) (g : (i : I) → P i → ℝ)
    (H : I → ℝ) (d D : ℕ) (A B J : ℝ) : Prop :=
  ∀ (i : I) (t : ℕ) (η : ℝ), 1 ≤ t → 0 < η → η ≤ 1 → ∀ S : Finset (P i),
    (∀ p ∈ S ∪ S.image (f i), ∀ n : ℕ,
      g i ((f i)^[n] p) ≤ B * H i + (d : ℝ)^n * d * η * H i) →
    Nonempty (Frame S (S ∪ S.image (f i)) (f i) d D t A B (H i) η J)

theorem realize (abc : SharpHigherAbc) (f : (i : I) → P i → P i)
    (g h : (i : I) → P i → ℝ) (H : I → ℝ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hH : ∀ i, 1 ≤ H i)
    (can : ∀ i, Canonical (f i) (g i) (h i) d (B * H i))
    (frames : Frames f g H d D A B J) : Realizable f h H d A B J (Real.log d) := by
  intro m hm
  obtain ⟨e,C,habc⟩ := specialize abc hD hm
  refine ⟨e,C,?_⟩
  intro i t η ht he he1 S hs
  let T := S ∪ S.image (f i)
  obtain ⟨W⟩ := frames i t η ht he he1 S
    ((can i).iterate_le hd he.le (zero_le_one.trans (hH i)) S hs)
  let _ := W.fieldK
  let _ := W.nf
  obtain ⟨Q,hQ⟩ := habc W.K W.degree
  obtain ⟨U,hr,hu⟩ := all_ratios T W.X
  obtain ⟨V₀,_,_,hc⟩ := cover_relations ∅ U hr
  obtain ⟨V,hv,⟨Z⟩⟩ := W.localData V₀
  have hp := hQ (places V Z.bad) (Chart V) (comparisons V Z.bad)
  have sup : ∀ x y z, Valid T x y z → ∀ zs : List W.K, zs.length = m →
      (∀ u ∈ zs, ∃ p ∈ T, Off x y z p ∧ ratio W.X x y z p = u) →
      ∀ b : List Bool, b.length = m → Chart V (relation (oriented b zs)) := by
    intro x y z hv' zs _ hz b _
    have hmz : ∀ u ∈ zs, u ∈ U := by
      intro u h
      obtain ⟨p,hp',ho,rfl⟩ := hz u h
      exact hu x hv'.1 y hv'.2.1 z hv'.2.2.1 p hp'
        (MortCross.regular Z.L.distinct hv' hp' ho)
    obtain ⟨ha,hb⟩ := hc zs hmz b
    exact ⟨ha,fun v h => hb v (fun h' => h (hv h'))⟩
  refine ⟨W.K,Place W.K,W.fieldK,T,?_⟩
  rw [← Z.degreeLog]
  exact ⟨Sample.ofLocal Z.L Z.bad_bound rfl W.agrees (log_zero V Z.bad)
    Z.interpolation _ W.ram Q _ sup hp⟩

end
end Morton

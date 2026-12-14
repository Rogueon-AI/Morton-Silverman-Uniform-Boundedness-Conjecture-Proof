import MSPN.Extract
import MSPN.UltraPolarized

/-!
# Specializing the point sets and graph of a finite map

A closed set has a finite homogeneous presentation. A graph on a closed
set is given by homogeneous equations in the Segre coordinates. All
choices below are over the original fields.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type} {F : I → Type} [∀ i, Field (F i)] {u : Ultrafilter I}
  {q N : ℕ}

theorem eventually_forall_family {A : I → Type} [∀ i, Nonempty (A i)]
    {P : ∀ i, A i → Prop} (h : ∀ a : ∀ i, A i, ∀ᶠ i in u, P i (a i)) :
    ∀ᶠ i in u, ∀ a, P i a := by
  by_contra bad
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  let a := fun i => if e : ∃ a, ¬ P i a then e.choose else Classical.arbitrary (A i)
  obtain ⟨i,hi,hh⟩ := (bad.and (h a)).exists
  simp only [a,dite_eq_left hi] at hh
  exact hi.choose_spec hh

theorem ultra_imp {P Q : I → Prop}
    (h : (∀ᶠ i in u, P i) → ∀ᶠ i in u, Q i) :
    ∀ᶠ i in u, P i → Q i := by
  by_cases hp : ∀ᶠ i in u, P i
  · exact (h hp).mono fun _ hq _ => hq
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hp
  exact hp.mono fun _ hn h' => (hn h').elim

def RepresentsSet (u : Ultrafilter I) (Y : ∀ i, Set (Pt (F i) q))
    (X : Set (Pt (Ultrafield u F) q)) : Prop :=
  ∀ a : ∀ i, Pt (F i) q, upoint u a ∈ X ↔ ∀ᶠ i in u, a i ∈ Y i

theorem exists_set_specialization {X : Set (Pt (Ultrafield u F) q)}
    (hc : @IsClosed _ (projectiveZariski (Ultrafield u F) q) X) :
    ∃ Y : ∀ i, Set (Pt (F i) q), RepresentsSet u Y X := by
  obtain ⟨k,d,P,_,hp,he⟩ := projective_closed_iff.mp hc
  choose p hh h using fun j => ultraForm_surjective (P j) (hp j)
  refine ⟨fun i => {x | ∀ j, eval x.rep (p j i) = 0}, ?_⟩
  intro a
  unfold upoint
  rw [he]
  simp only [Set.mem_ofPred, eventually_all]
  apply forall_congr'
  intro j
  rw [← h j]
  exact Iff.trans (Iff.of_eq (congrArg (· = 0)
    (eval_ultraForm_id u (p j) (hh j) (fun i => (a i).rep)))) Ultrafield.mk_eq_zero

/-- An internal graph on X. Its equations may use the entire ambient field,
even when the dynamics descends to the small parameter field. -/
def SegreGraph {K : Type} [Field K] (X : Set (Pt K q)) (ν : Pt K q → Pt K N) : Prop :=
  ∃ (t r : ℕ) (P : Fin t → MvPolynomial (Fin (q+1) × Fin (N+1)) K),
    (∀ j, (P j).IsHomogeneous r) ∧
    ∀ x (hx : x ≠ 0) y (hy : y ≠ 0), Projectivization.mk K x hx ∈ X →
      (ν (Projectivization.mk K x hx) = Projectivization.mk K y hy ↔
        ∀ j, eval (fun k => x k.1 * y k.2) (P j) = 0)

variable {Y : ∀ i, Set (Pt (F i) q)} {X : Set (Pt (Ultrafield u F) q)}
  {ν : Pt (Ultrafield u F) q → Pt (Ultrafield u F) N}

def RepresentsMap (u : Ultrafilter I) (X : Set (Pt (Ultrafield u F) q))
    (ν : Pt (Ultrafield u F) q → Pt (Ultrafield u F) N)
    (v : ∀ i, Pt (F i) q → Pt (F i) N) : Prop :=
  ∀ a : ∀ i, Pt (F i) q, upoint u a ∈ X →
    ν (upoint u a) = upoint u (fun i => v i (a i))

theorem SegreGraph.specialize (h : SegreGraph X ν) :
    ∃ v : ∀ i, Pt (F i) q → Pt (F i) N, RepresentsMap u X ν v := by
  obtain ⟨t,r,P,hp,he⟩ := h
  choose p hh h using fun j => ultraForm_surjective (P j) (hp j)
  let R (i : I) (x : Pt (F i) q) (y : Pt (F i) N) :=
    ∀ j, eval (fun k => x.rep k.1 * y.rep k.2) (p j i) = 0
  have eq (a : ∀ i, Pt (F i) q) (b : ∀ i, Pt (F i) N) (ha : upoint u a ∈ X) :
      ν (upoint u a) = upoint u b ↔ ∀ᶠ i in u, R i (a i) (b i) := by
    unfold upoint
    rw [he _ _ _ _ ha]
    unfold R
    rw [eventually_all]
    apply forall_congr'
    intro j
    let w : ∀ i, Fin (q+1) × Fin (N+1) → F i :=
      fun i k => (a i).rep k.1 * (b i).rep k.2
    have hw : (fun k : Fin (q+1) × Fin (N+1) =>
        uvec u (fun i => (a i).rep) k.1 * uvec u (fun i => (b i).rep) k.2) =
        uvec u w := by
      funext k
      exact (map_mul (Ultrafield.mk (u := u)) (fun i => (a i).rep k.1)
        (fun i => (b i).rep k.2)).symm
    rw [hw,← h j]
    exact Iff.trans (Iff.of_eq (congrArg (· = 0)
      (eval_ultraForm_id u (p j) (hh j) w))) Ultrafield.mk_eq_zero
  let v := fun i x => if h : ∃ y, R i x y then h.choose else
    Projectivization.mk (F i) (fun _ : Fin (N+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)
  refine ⟨v,?_⟩
  intro a ha
  obtain ⟨b,hb⟩ := upoint_surjective u (ν (upoint u a))
  apply (eq a _ ha).mpr
  filter_upwards [(eq a b ha).mp hb.symm] with i hi
  have hi' : ∃ y, R i (a i) y := ⟨_,hi⟩
  simp only [v,dite_eq_left hi']
  exact hi'.choose_spec

/-- Infinitely many members in bad fibers would give one infinite fiber
in the ultraproduct. No a priori uniform fiber bound is used. -/
theorem transfer_finiteness {v : ∀ i, Pt (F i) q → Pt (F i) N}
    (hY : RepresentsSet u Y X) (hv : RepresentsMap u X ν v)
    (hf : ∀ y, {x ∈ X | ν x = y}.Finite) :
    ∀ᶠ i in u, ∀ y, {x ∈ Y i | v i x = y}.Finite := by
  by_contra bad
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  let B (i : I) := ∃ y, {x ∈ Y i | v i x = y}.Infinite
  have hb : ∀ᶠ i in u, B i := bad
  let y := fun i => if h : B i then h.choose else
    Projectivization.mk (F i) (fun _ : Fin (N+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)
  let e (i : I) (h : B i) := Set.Infinite.natEmbedding _ h.choose_spec
  let a := fun n i => if h : B i then (e i h n).val else
    Projectivization.mk (F i) (fun _ : Fin (q+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)
  have hi : Function.Injective (fun n => upoint u (a n)) := by
    intro n m h
    obtain ⟨i,he,hb'⟩ := (((upoint_eq u _ _).mp h).and hb).exists
    simp only [a,dite_eq_left hb'] at he
    exact (e i hb').injective (Subtype.ext he)
  apply (Set.infinite_range_of_injective hi).not_finite
  apply (hf (upoint u y)).subset
  rintro _ ⟨n,rfl⟩
  have h : ∀ᶠ i in u, a n i ∈ Y i ∧ v i (a n i) = y i := by
    filter_upwards [hb] with i h
    simp only [a,y,dite_eq_left h]
    exact (e i h n).property
  have ha := (hY _).mpr (h.mono fun _ hi => hi.1)
  exact ⟨ha,(hv _ ha).trans ((upoint_eq u _ _).mpr (h.mono fun _ hi => hi.2))⟩

end
end MSPN

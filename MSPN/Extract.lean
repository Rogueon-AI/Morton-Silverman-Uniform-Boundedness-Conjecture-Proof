import MSPN.UltraProjective
import MSPN.FiniteProjective
import MSPN.ProjectiveClosed

/-!
# Extraction from a failure of uniformity

Here the fields, morphism, marked points and component arise from the actual
witnesses to failure. The choice of a nonprincipal ultrafilter is fixed. No
bound on the periods or tails of the marked points is used.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry Projectivization
open scoped Classical
noncomputable section
variable {N d D : ℕ}

def limitFilter := Ultrafilter.of (atTop : Filter ℕ)
theorem limitFilter_le : (limitFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

variable (s : ∀ i, Large N d D i)

abbrev LimitField := Ultrafield limitFilter (fun i => (s i).K)

/-- Every representative family of a mark is preperiodic almost everywhere.
The repetition times can depend on i. -/
def marksOf : Set (Pt (LimitField s) N) :=
  {x | ∃ a : ∀ i, Pt (s i).K N, upoint limitFilter a = x ∧
    ∀ᶠ i in limitFilter, MortOrbit.Preperiodic (s i).f (a i)}

theorem marksOf_iff (a : ∀ i, Pt (s i).K N) :
    upoint limitFilter a ∈ marksOf s ↔ ∀ᶠ i in limitFilter, MortOrbit.Preperiodic (s i).f (a i) := by
  constructor
  · rintro ⟨b,hb,h⟩
    filter_upwards [h,(upoint_eq _ _ _).mp hb] with i hi e
    rwa [← e]
  · exact fun h => ⟨a,rfl,h⟩

theorem marksOf_infinite : (marksOf s).Infinite := by
  have embeds (i : ℕ) : Nonempty (Fin (i+1) ↪ (s i).S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (show i + 1 ≤ (s i).S.card from (s i).card))
  let e := fun i => (embeds i).some
  let a := fun (j i : ℕ) => (e i (if h : j ≤ i then ⟨j,by omega⟩ else 0)).val
  have mem (j : ℕ) : upoint limitFilter (a j) ∈ marksOf s := by
    apply (marksOf_iff s _).mpr
    exact .of_forall fun i => (s i).marked _ (Subtype.property _)
  have hi : Function.Injective (fun j => upoint limitFilter (a j)) := by
    intro j k eq
    have hh := (upoint_eq limitFilter (a j) (a k)).mp eq
    obtain ⟨i,he,hj,hk⟩ :=
      (hh.and ((eventually_ge_atTop j).and (eventually_ge_atTop k) |>.filter_mono
        limitFilter_le)).exists
    simp only [a, dite_eq_left hj, dite_eq_left hk] at he
    exact congrArg Fin.val ((e i).injective (Subtype.ext he))
  exact (Set.infinite_range_of_injective hi).mono (Set.range_subset_iff.mpr mem)

theorem marksOf_stable {g : Pt (LimitField s) N → Pt (LimitField s) N}
    (hg : ∀ a : ∀ i, Pt (s i).K N,
      g (upoint limitFilter a) = upoint limitFilter (fun i => (s i).f (a i))) :
    Set.MapsTo g (marksOf s) (marksOf s) := by
  rintro _ ⟨a,rfl,h⟩
  rw [hg,marksOf_iff]
  filter_upwards [h] with i hi
  obtain ⟨m,n,hmn,eq⟩ := hi
  refine ⟨m,n,hmn,?_⟩
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply', eq]

/-- A periodic closed irreducible support in projective space over the
original ultraproduct, together with a finite homogeneous presentation. -/
structure Core where
  g : Pt (LimitField s) N → Pt (LimitField s) N
  presented : Presented d g
  action : ∀ a : ∀ i, Pt (s i).K N,
    g (upoint limitFilter a) = upoint limitFilter (fun i => (s i).f (a i))
  W : Set (Pt (LimitField s) N)
  period : ℕ
  positive : 0 < period
  closed : @IsClosed _ (projectiveZariski (LimitField s) N) W
  irreducible : @IsIrreducible _ (projectiveZariski (LimitField s) N) W
  infinite : (marksOf s ∩ W).Infinite
  dense : @closure _ (projectiveZariski (LimitField s) N) (marksOf s ∩ W) = W
  periodic : @closure _ (projectiveZariski (LimitField s) N) (g^[period] '' W) = W
  num : ℕ
  deg : ℕ
  pos : 0 < deg
  eqs : Fin num → MvPolynomial (Fin (N+1)) (LimitField s)
  homogeneous : ∀ j, (eqs j).IsHomogeneous deg
  equations : ∀ x (hx : x ≠ 0), Projectivization.mk _ x hx ∈ W ↔ ∀ j, MvPolynomial.eval x (eqs j) = 0

theorem extract_core (hd : 0 < d) : Nonempty (Core s) := by
  obtain ⟨g,hg,h⟩ := exists_ultra_dynamics limitFilter (fun i => (s i).f)
    (fun i => (s i).forms)
  let _ := projectiveZariski (LimitField s) N
  obtain ⟨W,p,hp,hc,hi,hinf,hden,heq⟩ :=
    hg.periodic_component hd (marksOf_infinite s) (marksOf_stable s h)
  obtain ⟨k,b,P,hb,hP,eq⟩ := projective_closed_iff.mp hc
  exact ⟨⟨g,hg,h,W,p,hp,hc,hi,hinf,hden,heq,k,b,hb,P,hP,eq⟩⟩

variable {s}
theorem Core.forward (C : Core s) :
    Set.MapsTo C.g^[C.period] (marksOf s ∩ C.W) (marksOf s ∩ C.W) := by
  let _ := projectiveZariski (LimitField s) N
  intro x hx
  refine ⟨(marksOf_stable s C.action).iterate C.period hx.1,?_⟩
  have := subset_closure (s := C.g^[C.period] '' C.W) (Set.mem_image_of_mem _ hx.2)
  rwa [C.periodic] at this

theorem Core.iterate (C : Core s) (a : ∀ i, Pt (s i).K N) (n : ℕ) :
    C.g^[n] (upoint limitFilter a) =
      upoint limitFilter (fun i => (s i).f^[n] (a i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, C.action]
    simp only [Function.iterate_succ_apply']

end
end MSPN

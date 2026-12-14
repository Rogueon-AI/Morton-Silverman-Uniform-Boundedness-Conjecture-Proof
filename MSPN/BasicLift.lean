import MSPN.Normalized

/-!
# An actual coefficient presentation on each extracted support

Use the identity lift of the periodic component. The finite code contains
the coefficient lists of the equations and of a homogeneous presentation
of the iterate, together with a unit coordinate. This suffices for the
height-growth and specialization steps. There is no claim that this
coefficient code has minimal height or can be recovered from the graph.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry MvPolynomial Projectivization
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {N d D k : ℕ}

/-- Homogeneous substitution multiplies degrees and preserves the condition
of having empty projective base locus over every extension field. -/
theorem Presented.iterate {f : Pt K N → Pt K N} (hf : Presented d f) (n : ℕ) :
    Presented (d^n) f^[n] := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨X, isHomogeneous_X K, ?_, ?_⟩
    · intro L _ _ x hx
      simpa only [eval₂_X] using hx
    · intro x hx
      rw [show (fun i => eval x (X i)) = x from funext fun _ => eval_X _]
      exact ⟨hx,rfl⟩
  | succ n ih =>
    obtain ⟨P,hP,hn,he⟩ := hf
    obtain ⟨Q,hQ,hm,ha⟩ := ih
    rw [pow_succ]
    refine ⟨fun i => bind₁ Q (P i), fun i => (hP i).aeval Q hQ, ?_, ?_⟩
    · intro L _ _ x hx
      have h : (fun i => eval₂ (algebraMap K L) x (bind₁ Q (P i))) =
          fun i => eval₂ (algebraMap K L) (fun j => eval₂ (algebraMap K L) x (Q j)) (P i) :=
        funext fun i => eval₂Hom_bind₁ (algebraMap K L) x Q (P i)
      rw [h]
      exact hn L _ (hm L x hx)
    · intro x hx
      obtain ⟨hv,ha'⟩ := ha x hx
      have h : (fun i => eval x (bind₁ Q (P i))) =
          fun i => eval (fun j => eval x (Q j)) (P i) :=
        funext fun i => eval₂Hom_bind₁ (RingHom.id K) x Q (P i)
      rw [h,Function.iterate_succ_apply',ha']
      exact he _ hv

/-- The identity graph is the zero set of linear equations on the Segre
coordinates. Restriction to any subset requires no extra graph equations. -/
theorem segreGraph_id (W : Set (Pt K N)) : SegreGraph W id := by
  let I := Fin (N+1) × Fin (N+1)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨_,1,fun i => X (e i) - X ((e i).2, (e i).1),
    fun i => (isHomogeneous_X K _).sub (isHomogeneous_X K _), ?_⟩
  intro x hx y hy _
  rw [id_eq,mk_eq_mk_iff']
  simp only [map_sub,eval_X,sub_eq_zero]
  constructor
  · rintro ⟨c,rfl⟩ j
    simp only [Pi.smul_apply,smul_eq_mul]
    ac_rfl
  · intro h
    obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
    refine ⟨x j / y j, ?_⟩
    funext i
    have hw := h (e.symm (j,i))
    simp only [e.apply_symm_apply] at hw
    change x j / y j * y i = x i
    rw [div_mul_eq_mul_div, hw,mul_div_cancel_right₀ _ hj]

variable {s : ∀ i, Large N d D i}

/-- A finite list containing one recovers all its entries from its ratios.
The chosen representative of one need not be literally constant. -/
theorem code_mem_ratios {c : Fin k → LimitField s} (h1 : 1 ∈ Set.range c)
    (j : Fin k) : c j ∈ codeRatios limitFilter (codeAt c) := by
  obtain ⟨t,ht⟩ := h1
  refine ⟨(j,t), ?_⟩
  change Ultrafield.mk (u := limitFilter)
    (Ultrafield.rep (c j) / Ultrafield.rep (c t)) = _
  rw [Ultrafield.mk_div, Ultrafield.mk_rep,Ultrafield.mk_rep,ht,div_one]

/-- Include every nonzero coefficient from two finite lists of forms. -/
theorem exists_coefficient_code {σ τ ι : Type} [Fintype τ] [Fintype ι]
    (G : τ → MvPolynomial σ K) (P : ι → MvPolynomial σ K) :
    ∃ (k : ℕ) (c : Fin k → K), 1 ∈ Set.range c ∧
      (∀ j, ((G j).coeffs : Set K) ⊆ Set.range c) ∧
      (∀ j, ((P j).coeffs : Set K) ⊆ Set.range c) := by
  let A := insert 1 ((Finset.univ.biUnion fun j => (G j).coeffs) ∪
    (Finset.univ.biUnion fun j => (P j).coeffs))
  let e := (Fintype.equivFin A).symm
  let c := fun i => (e i).val
  have sub : (↑A : Set K) ⊆ Set.range c := by
    intro x hx
    exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  exact ⟨_,c,sub (Finset.mem_insert_self _ _),
    fun j _ h => sub (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩))),
    fun j _ h => sub (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩)))⟩

/-- Recover homogeneous forms over any subfield containing the coefficients. -/
theorem homogeneous_descent {σ : Type} (E : Subfield K) (p : MvPolynomial σ K)
    (hp : p.IsHomogeneous d) (hs : (p.coeffs : Set K) ⊆ E) :
    ∃ q : MvPolynomial σ E, q.IsHomogeneous d ∧ MvPolynomial.map E.subtype q = p := by
  have him : (p.coeffs : Set K) ⊆ Set.range E.subtype :=
    fun x hx => ⟨⟨x,hs hx⟩,rfl⟩
  obtain ⟨q,hq⟩ := mem_range_map_iff_coeffs_subset.mpr him
  exact ⟨q, IsHomogeneous.of_map E.subtype.injective (hq.symm ▸ hp), hq⟩

/-- Geometric base-freeness along a closed set descends through a subfield.
Here no condition is imposed on points outside the closed set. -/
theorem descended_base_free {σ τ : Type} (E : Subfield K)
    (P : σ → MvPolynomial σ K) (Q : σ → MvPolynomial σ E)
    (he : ∀ i, MvPolynomial.map E.subtype (Q i) = P i)
    (R : τ → MvPolynomial σ K) (J : τ → MvPolynomial σ E)
    (hj : ∀ i, MvPolynomial.map E.subtype (J i) = R i)
    (hn : ∀ x : σ → AlgebraicClosure K, x ≠ 0 →
      (∀ i, aeval x (R i) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (x : σ → AlgebraicClosure E) (hx : x ≠ 0) (hJ : ∀ i, aeval x (J i) = 0) :
    (fun i => aeval x (Q i)) ≠ 0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  let _ : Algebra E (AlgebraicClosure K) := (φ.comp E.subtype).toAlgebra
  have hlift (A B : Type) [Field A] [Field B] [Algebra A B] [IsAlgClosed B] :
      Nonempty (AlgebraicClosure A →ₐ[A] B) := ⟨IsAlgClosed.lift⟩
  let f : AlgebraicClosure E →ₐ[E] AlgebraicClosure K := (hlift E (AlgebraicClosure K)).some
  let y := fun i => f (x i)
  have hy : y ≠ 0 := by
    intro hz
    apply hx
    funext i
    apply f.injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun hz i
  have h (p : MvPolynomial σ E) :
      aeval y (MvPolynomial.map E.subtype p) = f (aeval x p) := by
    rw [comp_aeval_apply]
    change eval₂ φ y (MvPolynomial.map E.subtype p) = _
    rw [eval₂_map]
    rfl
  intro hz
  apply hn y hy
  · intro i
    rw [← hj,h,hJ,map_zero]
  · funext i
    rw [← he,h,show aeval x (Q i) = 0 from congrFun hz i,map_zero,Pi.zero_apply]

/-- An arbitrary embedded polarized map descends once its defining forms
and equations have coefficients in the field of ratios. The equations
may have different degrees and base points off the variety are allowed. -/
theorem Polarization.of_coefficients {I : Type} {u : Ultrafilter I}
    {F : I → Type} [∀ i, Field (F i)] {q t : ℕ}
    {W : Set (Pt (Ultrafield u F) q)}
    {g : Pt (Ultrafield u F) q → Pt (Ultrafield u F) q}
    {S : Set (Ultrafield u F)} {b : Fin t → ℕ}
    (P : Fin (q+1) → MvPolynomial (Fin (q+1)) (Ultrafield u F))
    (J : Fin t → MvPolynomial (Fin (q+1)) (Ultrafield u F))
    (hP : ∀ i, (P i).IsHomogeneous d) (hJ : ∀ j, (J j).IsHomogeneous (b j))
    (hp : ∀ i, ((P i).coeffs : Set (Ultrafield u F)) ⊆ Subfield.closure S)
    (hj : ∀ j, ((J j).coeffs : Set (Ultrafield u F)) ⊆ Subfield.closure S)
    (hn : ∀ x : Fin (q+1) → AlgebraicClosure (Ultrafield u F), x ≠ 0 →
      (∀ j, aeval x (J j) = 0) → (fun i => aeval x (P i)) ≠ 0)
    (he : ∀ x (hx : x ≠ 0), Projectivization.mk _ x hx ∈ W ↔ ∀ j, eval x (J j) = 0)
    (ha : ∀ x (hx : x ≠ 0), Projectivization.mk _ x hx ∈ W →
      ∃ h : (fun j => eval x (P j)) ≠ 0,
        g (Projectivization.mk _ x hx) = Projectivization.mk _ _ h)
    (hm : Set.MapsTo g W W) :
    Nonempty (Polarization W g S d) := by
  let E := Subfield.closure S
  choose G hG eG using fun j => homogeneous_descent E (P j) (hP j) (hp j)
  choose R hR eR using fun j => homogeneous_descent E (J j) (hJ j) (hj j)
  refine ⟨⟨t,b,G,R,hG,hR,descended_base_free E P G eG J R eR hn,?_,?_,hm⟩⟩
  · intro x hx
    rw [he]
    apply forall_congr'
    intro j
    rw [← eR,eval_map]
  · intro x hx hw
    have eq : (fun j => eval₂ E.subtype x (G j)) = (fun j => eval x (P j)) := by
      funext j
      rw [← eG,eval_map]
    rw [eq]
    exact ha x hx hw

namespace Core

variable (C : Core s) (c : Fin k → LimitField s)

/-- This property records that c contains all nonzero entries of the two
coefficient arrays. There is no minimality requirement. -/
def CoefficientCode : Prop :=
  1 ∈ Set.range c ∧ (∀ j, ((C.eqs j).coeffs : Set (LimitField s)) ⊆ Set.range c) ∧
  ∃ P : Fin (N+1) → MvPolynomial (Fin (N+1)) (LimitField s),
    (∀ j, ((P j).coeffs : Set (LimitField s)) ⊆ Set.range c) ∧
    (∀ j, (P j).IsHomogeneous (d^C.period)) ∧
    (∀ (L : Type) [Field L] [Algebra (LimitField s) L] (x : Fin (N+1) → L),
      x ≠ 0 → (fun i => eval₂ (algebraMap (LimitField s) L) x (P i)) ≠ 0) ∧
    ∀ x (hx : x ≠ 0),
      ∃ h : (fun j => eval x (P j)) ≠ 0,
        C.g^[C.period] (Projectivization.mk _ x hx) = Projectivization.mk _ _ h

theorem exists_coefficientCode :
    ∃ (k : ℕ) (c : Fin k → LimitField s), C.CoefficientCode c := by
  obtain ⟨P,hP,hn,he⟩ := C.presented.iterate C.period
  obtain ⟨k,c,h1,hg,hj⟩ := exists_coefficient_code P C.eqs
  exact ⟨k,c,h1,hj,P,hg,hP,hn,he⟩

theorem mapsTo_component : Set.MapsTo C.g^[C.period] C.W C.W := by
  let _ := projectiveZariski (LimitField s) N
  exact Set.mapsTo_iff_image_subset.mpr (subset_closure.trans C.periodic.le)

/-- The coefficients of the embedded map and equations may be recovered
over the ratio field. In particular its geometric base locus is empty. -/
theorem coefficient_polarization (hc : C.CoefficientCode c) :
    Nonempty (Polarization C.W C.g^[C.period]
      (codeRatios limitFilter (codeAt c)) (d^C.period)) := by
  obtain ⟨h1,hj,P,hg,hP,hn,he⟩ := hc
  let E := Subfield.closure (codeRatios limitFilter (codeAt c))
  have sub : Set.range c ⊆ (E : Set (LimitField s)) := by
    rintro _ ⟨j,rfl⟩
    exact Subfield.subset_closure (code_mem_ratios h1 j)
  exact Polarization.of_coefficients (b := fun _ => C.deg) P C.eqs hP C.homogeneous
    (fun j => (hg j).trans sub) (fun j => (hj j).trans sub)
    (fun x hx _ => hn _ x hx) C.equations (fun x hx _ => he x hx) C.mapsTo_component

/-- Use the identity on the extracted support. This instantiates the
formal structure Normalized and does not assert scheme normality. -/
def identityLift
    (P : Polarization C.W C.g^[C.period] (codeRatios limitFilter (codeAt c)) (d^C.period)) :
    Normalized C c where
  q := N
  X := C.W
  g := C.g^[C.period]
  ν := id
  closed := C.closed
  irreducible := C.irreducible
  lift := by
    let _ := projectiveZariski (LimitField s) N
    exact openLift_of_homeomorph C.closed C.irreducible isOpen_univ isOpen_univ
      (by simpa using C.irreducible.nonempty) (Homeomorph.refl _) (fun _ => rfl)
  graph := segreGraph_id C.W
  finite y := (Set.finite_singleton y).subset (fun x h => h.2)
  comm _ _ := rfl
  presentation := P

theorem basic_lift :
    ∃ (k : ℕ) (c : Fin k → LimitField s), C.CoefficientCode c ∧ Nonempty (Normalized C c) := by
  obtain ⟨k,c,hc⟩ := C.exists_coefficientCode
  exact ⟨k,c,hc,⟨C.identityLift c (C.coefficient_polarization c hc).some⟩⟩

/-- A divergent height scale and a uniform bound for all marks,
using only the actual extracted system and a finite coefficient code.
The height comparison is needed only on the chosen ultrafilter. -/
theorem basic_scale (hd : 2 ≤ d) :
    ∃ (k : ℕ) (c : Fin k → LimitField s), C.CoefficientCode c ∧
      Tendsto (scaleOf c) limitFilter atTop ∧ ∃ R : ℝ, 1 ≤ R ∧
      ∀ a : ∀ i, Pt (s i).K N, upoint limitFilter a ∈ C.W ∩ marksOf s →
        ∀ᶠ i in limitFilter, normalizedProjectiveHeight (a i) ≤ R * scaleOf c i := by
  obtain ⟨k,c,hc⟩ := C.exists_coefficientCode
  obtain ⟨P⟩ := C.coefficient_polarization c hc
  exact ⟨k,c,hc,(C.identityLift c P).specialize hd⟩

/-- On any specialization of the periodic component, the bound holds
simultaneously for all preperiodic points and all forward times under
the return map. These times may grow with the specialization index. -/
theorem basic_orbit_scale (hd : 2 ≤ d) :
    ∃ (k : ℕ) (c : Fin k → LimitField s), C.CoefficientCode c ∧
      Tendsto (scaleOf c) limitFilter atTop ∧ ∃ R : ℝ, 1 ≤ R ∧
      ∀ Y : ∀ i, Set (Pt (s i).K N), RepresentsSet limitFilter Y C.W →
        ∀ᶠ i in limitFilter, ∀ x ∈ Y i, MortOrbit.Preperiodic (s i).f x →
          ∀ n : ℕ, (s i).f^[C.period * n] x ∈ Y i ∧
            normalizedProjectiveHeight ((s i).f^[C.period * n] x) ≤ R * scaleOf c i := by
  obtain ⟨k,c,hc,ht,R,hR,hb⟩ := C.basic_scale hd
  refine ⟨k,c,hc,ht,R,hR,?_⟩
  intro Y hY
  let Z := fun i => {x ∈ Y i | MortOrbit.Preperiodic (s i).f x}
  have hZ : RepresentsSet limitFilter Z (marksOf s ∩ C.W) := by
    intro a
    rw [Set.mem_inter_iff,marksOf_iff,hY a,and_comm,← eventually_and]
    rfl
  let _ : ∀ i, Nonempty (Pt (s i).K N) := fun i =>
    ⟨Projectivization.mk _ (fun _ : Fin (N+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)⟩
  have ha : ∀ᶠ i in limitFilter, ∀ x ∈ Z i, (s i).f^[C.period] x ∈ Z i ∧
      normalizedProjectiveHeight x ≤ R * scaleOf c i := by
    apply eventually_forall_family
    intro a
    apply ultra_imp
    intro ha
    have hm := (hZ a).mpr ha
    have h := C.forward hm
    rw [C.iterate] at h
    exact ((hZ _).mp h).and (hb a ⟨hm.2,hm.1⟩)
  filter_upwards [ha] with i hi
  intro x hx hp n
  have hs : Set.MapsTo (s i).f^[C.period] (Z i) (Z i) := fun y hy => (hi y hy).1
  rw [Function.iterate_mul]
  have hz := hs.iterate n (show x ∈ Z i from ⟨hx,hp⟩)
  exact ⟨hz.1,(hi _ hz).2⟩

end Core

end
end MSPN

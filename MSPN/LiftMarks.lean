import MSPN.Extract
import MSPN.MarkedProducts
import MSPN.GeometricEquations

/-!
# Passing marks through a birational presentation

Only a continuous inverse branch with dense image over a nonempty open
is needed. No assertion is required about its values on the exceptional
locus, and no condition is imposed on later iterates of its points.
-/
namespace MSPN
open Set Projectivization MvPolynomial
noncomputable section

theorem projective_t1 (K : Type) [Field K] (N : ℕ) :
    @T1Space (Pt K N) (projectiveZariski K N) := by
  let _ := projectiveZariski K N
  refine ⟨?_⟩
  intro y
  obtain ⟨j,hj⟩ : ∃ j, y.rep j ≠ 0 := Function.ne_iff.mp y.rep_nonzero
  apply projective_closed_iff.mpr
  refine ⟨N+1,1,fun i => C (y.rep j) * X i - C (y.rep i) * X j, zero_lt_one,
    fun i => ((isHomogeneous_X K i).C_mul _).sub ((isHomogeneous_X K j).C_mul _), ?_⟩
  intro x hx
  rw [mem_singleton_iff]
  have he : mk K x hx = y ↔ ∃ a : K, a • y.rep = x :=
    (show mk K x hx = y ↔ mk K x hx = mk K y.rep y.rep_nonzero by rw [mk_rep]).trans
      (mk_eq_mk_iff' K _ _ _ _)
  rw [he]
  simp only [map_sub,map_mul,eval_C,eval_X,sub_eq_zero]
  constructor
  · rintro ⟨a,rfl⟩ i
    simp only [Pi.smul_apply,smul_eq_mul]
    ac_rfl
  · intro h
    refine ⟨x j / y.rep j, ?_⟩
    funext i
    change x j / y.rep j * y.rep i = x i
    rw [div_mul_eq_mul_div, mul_comm (x j), ← h, mul_div_cancel_left₀ _ hj]

section Abstract
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  {X : Set A} {W S : Set B} {ν : A → B}

/-- A section over a relative open with dense image in the desired support. -/
def OpenLift (X : Set A) (W : Set B) (ν : A → B) : Prop :=
  ∃ V : Set B, IsOpen V ∧ (W ∩ V).Nonempty ∧ ∃ b : (W ∩ V : Set B) → A,
    Continuous b ∧ closure (range b) = X ∧ ∀ y, ν (b y) = y.val

/-- A homeomorphism of relative opens gives the required inverse branch.
One nonemptiness condition suffices. -/
theorem openLift_of_homeomorph (hc : IsClosed X) (hx : IsIrreducible X)
    {U : Set A} {V : Set B} (hu : IsOpen U) (hv : IsOpen V) (hne : (X ∩ U).Nonempty)
    (e : (X ∩ U : Set A) ≃ₜ (W ∩ V : Set B))
    (he : ∀ x, (e x).val = ν x.val) : OpenLift X W ν := by
  obtain ⟨x,hxU⟩ := hne
  refine ⟨V,hv,⟨_,(e ⟨x,hxU⟩).property⟩,Subtype.val ∘ e.symm,
    continuous_subtype_val.comp e.symm.continuous, ?_, ?_⟩
  · rw [range_comp, e.symm.surjective.range_eq,image_univ,Subtype.range_val]
    exact Subset.antisymm (closure_minimal inter_subset_left hc)
      (subset_closure_inter_of_isPreirreducible_of_isOpen hx.2 hu ⟨x,hxU⟩)
  · intro y
    rw [Function.comp_apply, ← he,e.apply_symm_apply]

/-- The inverse branch alone already produces a dense lift of the marks.
Infinitude upstairs follows from the density of its projection downstairs. -/
theorem OpenLift.marks [T1Space B] (hν : OpenLift X W ν)
    (hw : IsIrreducible W) (hi : (S ∩ W).Infinite) (hd : closure (S ∩ W) = W) :
    closure (X ∩ ν ⁻¹' S) = X ∧ (X ∩ ν ⁻¹' S).Infinite := by
  obtain ⟨V,hv,hne,b,hb,hx,he⟩ := hν
  let M := {y : (W ∩ V : Set B) | y.val ∈ S}
  have hM : Dense M := by
    intro y
    rw [closure_subtype]
    apply mem_closure_iff.mpr
    intro O ho hyo
    have hmem : y.val ∈ closure (S ∩ W) := hd.symm ▸ y.property.1
    obtain ⟨z,⟨hzO,hzV⟩,hzS,hzW⟩ :=
      mem_closure_iff.mp hmem (O ∩ V) (ho.inter hv) ⟨hyo,y.property.2⟩
    exact ⟨z,hzO,⟨⟨z,hzW,hzV⟩,hzS,rfl⟩⟩
  have sub : b '' M ⊆ X ∩ ν ⁻¹' S := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨hx ▸ subset_closure (mem_range_self y),?_⟩
    rw [mem_preimage,he]
    exact hy
  constructor
  · have hclosed : IsClosed X := hx ▸ isClosed_closure
    refine Subset.antisymm (closure_minimal inter_subset_left hclosed) ?_
    have hxx : X = closure (b '' M) := by
      rw [← closure_image_closure hb, hM.closure_eq,image_univ,hx]
    exact hxx.le.trans (closure_mono sub)
  · intro hfinite
    have pr := (hfinite.subset sub).image ν
    have eq : ν '' (b '' M) = Subtype.val '' M := by
      rw [← image_comp, show ν ∘ b = Subtype.val from funext he]
    rw [eq] at pr
    have hs : W ∩ V ⊆ Subtype.val '' M := by
      rintro y hy
      exact pr.isClosed.closure_subset_iff.mpr Subset.rfl
        (closure_subtype.mp (hM ⟨y,hy⟩))
    have sw := subset_closure_inter_of_isPreirreducible_of_isOpen hw.2 hv hne
    exact hi (pr.subset (inter_subset_right.trans
      (sw.trans (closure_minimal hs pr.isClosed))))

/-- If the entire fiber over a second dense open is unique, dominance
of the iterate downstairs forces dominance of the lifted map upstairs. -/
theorem OpenLift.dominant [T1Space B] {f : B → B} {g : A → A}
    (hν : OpenLift X W ν) (hw : IsIrreducible W) (hi : W.Infinite)
    (hf : Continuous f) (hd : closure (f '' W) = W) (hg : MapsTo g X X)
    (he : ∀ x ∈ X, ν (g x) = f (ν x)) (hnw : MapsTo ν X W)
    {R : Set B} (ho : IsOpen R) (hne : (W ∩ R).Nonempty)
    (hu : InjOn ν (X ∩ ν ⁻¹' R)) :
    closure (g '' X) = X := by
  obtain ⟨V,hv,hn,b,_,hx,hb⟩ := id hν
  have hsub : W ∩ V ⊆ ν '' X := by
    intro y hy
    exact ⟨b ⟨y,hy⟩, hx ▸ subset_closure (mem_range_self _),hb _⟩
  have hpr : W ⊆ closure (ν '' X) :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen hw.2 hv hn).trans (closure_mono hsub)
  have him : W ⊆ closure (ν '' (g '' X)) := by
    have h : f '' W ⊆ closure (ν '' (g '' X)) := by
      refine (image_mono (f := f) hpr).trans ((image_closure_subset_closure_image hf).trans
        (closure_mono ?_))
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,he x hx⟩
    exact hd.ge.trans (closure_minimal h isClosed_closure)
  have himage : ν '' (g '' X) ⊆ W := (image_mono hg.image_subset).trans hnw.image_subset
  let S := (ν '' (g '' X)) ∩ R
  have hcl : closure (S ∩ W) = W := by
    refine Subset.antisymm (closure_minimal inter_subset_right (hd ▸ isClosed_closure))
      ((subset_closure_inter_of_isPreirreducible_of_isOpen hw.2 ho hne).trans
        (closure_minimal ?_ isClosed_closure))
    rintro y ⟨hy,hyR⟩
    apply mem_closure_iff.mpr
    intro O hO hyO
    obtain ⟨z',⟨hz'O,hz'R⟩,hz'⟩ := mem_closure_iff.mp (him hy)
      (O ∩ R) (hO.inter ho) ⟨hyO,hyR⟩
    exact ⟨z',hz'O,⟨hz',hz'R⟩,himage hz'⟩
  have hinf : (S ∩ W).Infinite := by
    intro h
    exact hi ((h.isClosed.closure_eq.symm.trans hcl) ▸ h)
  have lift := (hν.marks hw hinf hcl).1
  refine Subset.antisymm (closure_minimal hg.image_subset (hx ▸ isClosed_closure))
    (lift.ge.trans (closure_mono ?_))
  rintro x ⟨hx,⟨z,hz,hzx⟩,hr⟩
  have e : z = x := hu ⟨hg.image_subset hz,show ν z ∈ R by rw [hzx]; exact hr⟩ ⟨hx,hr⟩ hzx
  exact e ▸ hz

end Abstract

variable {K : Type} [Field K] {q N d D : ℕ} {X : Set (Pt K q)} {W S : Set (Pt K N)}
  {ν : Pt K q → Pt K N}

def ProjectiveOpenLift (X : Set (Pt K q)) (W : Set (Pt K N)) (ν : Pt K q → Pt K N) : Prop :=
  @OpenLift _ _ (projectiveZariski K q) (projectiveZariski K N) X W ν

theorem projective_lift_marks (hν : ProjectiveOpenLift X W ν)
    (hw : @IsIrreducible _ (projectiveZariski K N) W)
    (hi : (S ∩ W).Infinite) (hd : @closure _ (projectiveZariski K N) (S ∩ W) = W) :
    @closure _ (projectiveZariski K q) (X ∩ ν ⁻¹' S) = X ∧ (X ∩ ν ⁻¹' S).Infinite := by
  let _ := projectiveZariski K q
  let _ := projectiveZariski K N
  let _ := projective_t1 K N
  exact OpenLift.marks hν hw hi hd

theorem projective_lift_products (I : Type) [Finite I]
    (hν : ProjectiveOpenLift X W ν) (hx : @IsIrreducible _ (projectiveZariski K q) X)
    (hw : @IsIrreducible _ (projectiveZariski K N) W)
    (hi : (S ∩ W).Infinite) (hd : @closure _ (projectiveZariski K N) (S ∩ W) = W) :
    let _ := supportZariski X I
    IrreducibleSpace (I → X) ∧ Dense {x : I → X | ∀ i, ν (x i).val ∈ S} := by
  have h := (projective_lift_marks hν hw hi hd).1
  rw [inter_comm] at h
  exact support_product I hx h

theorem lift_marks_forward {f : Pt K N → Pt K N} {g : Pt K q → Pt K q} {p : ℕ}
    (hs : MapsTo f S S) (hg : MapsTo g X X)
    (he : ∀ x ∈ X, ν (g x) = f^[p] (ν x)) :
    MapsTo g (X ∩ ν ⁻¹' S) (X ∩ ν ⁻¹' S) := by
  rintro x ⟨hx,hm⟩
  exact ⟨hg hx,show ν (g x) ∈ S from (he x hx).symm ▸ hs.iterate p hm⟩

/-- Applied directly to the support supplied by extract_core. -/
theorem Core.lift_marks {s : ∀ i, Large N d D i} (C : Core s)
    {Y : Set (Pt (LimitField s) q)} {π : Pt (LimitField s) q → Pt (LimitField s) N}
    {g : Pt (LimitField s) q → Pt (LimitField s) q}
    (hπ : ProjectiveOpenLift Y C.W π)
    (hg : MapsTo g Y Y) (he : ∀ x ∈ Y, π (g x) = C.g^[C.period] (π x)) :
    let T := Y ∩ π ⁻¹' marksOf s
    @closure _ (projectiveZariski (LimitField s) q) T = Y ∧ T.Infinite ∧ MapsTo g T T := by
  obtain ⟨h₁,h₂⟩ := projective_lift_marks hπ C.irreducible C.infinite C.dense
  exact ⟨h₁,h₂,lift_marks_forward (marksOf_stable s C.action) hg he⟩

theorem Core.lift_dominant {s : ∀ i, Large N d D i} (C : Core s)
    {Y : Set (Pt (LimitField s) q)} {π : Pt (LimitField s) q → Pt (LimitField s) N}
    {g : Pt (LimitField s) q → Pt (LimitField s) q}
    (hπ : ProjectiveOpenLift Y C.W π) (hm : MapsTo π Y C.W)
    (hg : MapsTo g Y Y) (he : ∀ x ∈ Y, π (g x) = C.g^[C.period] (π x))
    {R : Set (Pt (LimitField s) N)} (ho : @IsOpen _ (projectiveZariski (LimitField s) N) R)
    (hne : (C.W ∩ R).Nonempty) (hu : InjOn π (Y ∩ π ⁻¹' R)) :
    @closure _ (projectiveZariski (LimitField s) q) (g '' Y) = Y := by
  let _ := projectiveZariski (LimitField s) q
  let _ := projectiveZariski (LimitField s) N
  let _ := projective_t1 (LimitField s) N
  exact OpenLift.dominant hπ C.irreducible (C.infinite.mono inter_subset_right)
    (C.presented.continuous_zariski.iterate C.period) C.periodic hg he hm ho hne hu

end
end MSPN

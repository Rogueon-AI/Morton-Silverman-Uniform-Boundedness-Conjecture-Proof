import MSPN.ConjugateForms

/-! # Linear projective embeddings of marked supports -/
namespace MSPN
open MvPolynomial Set Projectivization
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski

variable {K : Type} [Field K] {q N d : ℕ}

structure SpanMap (K : Type) [Field K] (q N : ℕ) where
  A : (Fin (q+1) → K) →ₗ[K] (Fin (N+1) → K)
  B : (Fin (N+1) → K) →ₗ[K] (Fin (q+1) → K)
  left : Function.LeftInverse B A

namespace SpanMap
variable (T : SpanMap K q N)

theorem inj : Function.Injective T.A := T.left.injective

def emb : Pt K q → Pt K N := Projectivization.map T.A T.inj

theorem nz {x} (hx : x ≠ 0) : T.A x ≠ 0 := (map_ne_zero_iff _ T.inj).mpr hx

theorem emb_mk (x) (hx : x ≠ 0) :
    T.emb (Projectivization.mk K x hx) = Projectivization.mk K (T.A x) (T.nz hx) := rfl

theorem emb_inj : Function.Injective T.emb := by
  intro a b
  induction a using Projectivization.ind with | h x hx =>
  induction b using Projectivization.ind with | h y hy =>
  rw [T.emb_mk,T.emb_mk,mk_eq_mk_iff',mk_eq_mk_iff']
  rintro ⟨c,h⟩
  exact ⟨c,T.inj ((map_smul _ _ _).trans h)⟩

def inv : Pt K N → Pt K q := Function.invFun T.emb

theorem inverse : Function.LeftInverse T.inv T.emb := Function.leftInverse_invFun T.emb_inj

def Covers (W : Set (Pt K N)) : Prop := ∀ x ∈ W, T.A (T.B x.rep) = x.rep

theorem covers_vector {W : Set (Pt K N)} (hc : T.Covers W) {x} {hx : x ≠ 0}
    (h : Projectivization.mk K x hx ∈ W) : T.A (T.B x) = x := by
  obtain ⟨c,hc'⟩ := (mk_eq_mk_iff' _ _ _ hx (Projectivization.mk K x hx).rep_nonzero).mp (mk_rep _).symm
  conv_lhs => rw [← hc',map_smul,map_smul,hc _ h]
  exact hc'

theorem inv_spec {W : Set (Pt K N)} (hc : T.Covers W) {x} (h : x ∈ W) :
    ∃ hn : T.B x.rep ≠ 0, T.inv x = Projectivization.mk K _ hn ∧ T.emb (T.inv x) = x := by
  have hn : T.B x.rep ≠ 0 := by
    intro hz
    have he := hc _ h
    rw [hz,map_zero] at he
    exact x.rep_nonzero he.symm
  have he : T.emb (Projectivization.mk K _ hn) = x := by
    rw [T.emb_mk]
    refine Eq.trans ?_ x.mk_rep
    exact (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,(one_smul _ _).trans (hc _ h).symm⟩
  exact ⟨hn,congrArg T.inv he.symm |>.trans (T.inverse _),
    (congrArg T.emb ((congrArg T.inv he.symm).trans (T.inverse _))).trans he⟩

theorem inverse_on {W : Set (Pt K N)} (hc : T.Covers W) {x} (h : x ∈ W) :
    T.emb (T.inv x) = x := (T.inv_spec hc h).choose_spec.2

theorem continuous_linear {Z : Type} [TopologicalSpace Z] (p : Z → Pt K q)
    (hp : Continuous p) (f : Z → Pt K N)
    (A : (Fin (q+1) → K) →ₗ[K] (Fin (N+1) → K))
    (he : ∀ z, ∃ hn : A (p z).rep ≠ 0, f z = Projectivization.mk K _ hn) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro S hs
  obtain ⟨m,n,P,hn,hP,hS⟩ := projective_closed_iff.mp hs
  let Q := fun j => bind₁ (linearForms A) (P j)
  have hQ (j) : (Q j).IsHomogeneous n := by
    have h := (hP j).aeval _ (linearForms_homogeneous A)
    rw [one_mul] at h
    exact h
  have h : f ⁻¹' S = ⋂ j, p ⁻¹' {x : Pt K q | eval x.rep (Q j) = 0} := by
    ext z
    obtain ⟨hz,eq⟩ := he z
    rw [mem_preimage,eq,hS,mem_iInter]
    apply forall_congr'
    intro j
    have hh : eval (p z).rep (Q j) =
        eval (fun k => eval (p z).rep (linearForms A k)) (P j) :=
      eval₂Hom_bind₁ (RingHom.id K) _ _ _
    simp only [mem_preimage,mem_setOf_eq,hh,eval_linearForms]
  rw [h]
  exact isClosed_iInter fun j => (homogeneous_zero_closed hn (hQ j)).preimage hp

theorem continuous : Continuous T.emb := by
  apply continuous_linear id continuous_id _ T.A
  intro x
  exact ⟨T.nz x.rep_nonzero,(congrArg T.emb x.mk_rep.symm).trans (T.emb_mk _ _)⟩

theorem continuous_inv {W : Set (Pt K N)} (hc : T.Covers W) : ContinuousOn T.inv W := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_linear (Subtype.val : W → _) continuous_subtype_val _ T.B
  intro x
  obtain ⟨h,he,_⟩ := T.inv_spec hc x.property
  exact ⟨h,he⟩

theorem inv_image {W : Set (Pt K N)} (hc : T.Covers W) :
    T.inv '' W = T.emb ⁻¹' W := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [mem_preimage,T.inverse_on hc hy]
  · exact fun h => ⟨_,h,T.inverse z⟩

theorem lift {W : Set (Pt K N)} (hc : T.Covers W) (hw : IsClosed W) (hi : IsIrreducible W) :
    ProjectiveOpenLift (T.emb ⁻¹' W) W T.emb := by
  refine ⟨univ,isOpen_univ,by simpa using hi.nonempty,
    fun y => T.inv y.val,?_,?_,fun y => T.inverse_on hc y.property.1⟩
  · exact continuousOn_iff_continuous_domRestrict.mp ((T.continuous_inv hc).mono inter_subset_left)
  · rw [← image_eq_range,inter_univ,T.inv_image hc,(hw.preimage T.continuous).closure_eq]

theorem exists_spanMap {Z : Type} [Nonempty Z] (v : Z → Fin (N+1) → K) (hv : ∀ z, v z ≠ 0) :
    ∃ (q : ℕ) (T : SpanMap K q N), (∀ z, T.A (T.B (v z)) = v z) ∧
      Submodule.span K (range (T.B ∘ v)) = ⊤ := by
  let S := Submodule.span K (range v)
  have pos : 0 < Module.finrank K S := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    let x : S := ⟨v z,Submodule.subset_span ⟨z,rfl⟩⟩
    let _ : Nontrivial S := ⟨x,0,fun h => hv z (congrArg Subtype.val h)⟩
    exact Module.finrank_pos
  let q := Module.finrank K S - 1
  let e := (Module.finBasisOfFinrankEq K S (show Module.finrank K S = q+1 from
    (Nat.sub_add_cancel pos).symm)).equivFun.symm
  let A := S.subtype.comp e.toLinearMap
  have hi : Function.Injective A := Subtype.val_injective.comp e.injective
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he : Function.LeftInverse B A := fun x => DFunLike.congr_fun hB x
  refine ⟨q,⟨A,B,he⟩,?_,?_⟩
  · intro z
    let x := e.symm ⟨v z,Submodule.subset_span ⟨z,rfl⟩⟩
    have eq : A x = v z := congrArg Subtype.val (e.apply_symm_apply _)
    change A (B (v z)) = v z
    rw [← eq,he _]
  · change Submodule.span K (range (B ∘ v)) = ⊤
    rw [range_comp,← Submodule.map_span]
    apply top_unique
    intro x _
    exact ⟨A x,(e x).property,he x⟩

theorem covers_of_dense {Z : Type} (p : Z → Pt K N) (v : Z → Fin (N+1) → K)
    (hv : ∀ z, v z ≠ 0) (hp : ∀ z, p z = Projectivization.mk K _ (hv z))
    (h : ∀ z, T.A (T.B (v z)) = v z) :
    T.Covers (closure (range p)) := by
  let F := T.A.comp T.B - LinearMap.id
  intro x hx
  suffices F x.rep = 0 by exact sub_eq_zero.mp this
  funext j
  have hz := homogeneous_zero_closed zero_lt_one (linearForms_homogeneous F j)
  have hs : range p ⊆ {x : Pt K N | eval x.rep (linearForms F j) = 0} := by
    rintro _ ⟨z,rfl⟩
    rw [hp,mem_setOf_eq,homogeneous_zero_mk (linearForms_homogeneous F j),eval_linearForms]
    exact congrFun (show F (v z) = 0 from sub_eq_zero.mpr (h z)) j
  have he := closure_minimal hs hz hx
  rwa [mem_setOf_eq,eval_linearForms] at he

theorem segre (W : Set (Pt K q)) : SegreGraph W T.emb := by
  obtain ⟨m,r,P,hP,h⟩ := segreGraph_id (univ : Set (Pt K N))
  let S : (Fin (q+1) × Fin (N+1) → K) →ₗ[K] (Fin (N+1) × Fin (N+1) → K) :=
    { toFun := fun z k => T.A (fun i => z (i,k.2)) k.1
      map_add' := by
        intro x y
        funext k
        exact congrFun (map_add T.A (fun i => x (i,k.2)) (fun i => y (i,k.2))) k.1
      map_smul' := by
        intro c x
        funext k
        exact congrFun (map_smul T.A c (fun i => x (i,k.2))) k.1 }
  refine ⟨m,r,fun i => bind₁ (linearForms S) (P i),?_,?_⟩
  · intro i
    have he := (hP i).aeval _ (linearForms_homogeneous S)
    rw [one_mul] at he
    exact he
  intro x hx y hy _
  rw [T.emb_mk]
  refine (h _ (T.nz hx) _ hy (mem_univ _)).trans ?_
  apply forall_congr'
  intro i
  let z : Fin (q+1) × Fin (N+1) → K := fun k => x k.1 * y k.2
  have he : eval z (bind₁ (linearForms S) (P i)) =
      eval (fun j => eval z (linearForms S j)) (P i) :=
    eval₂Hom_bind₁ (RingHom.id K) _ _ _
  have hz : S z = fun k => T.A x k.1 * y k.2 := by
    funext k
    change T.A (fun j => x j * y k.2) k.1 = _
    have e : (fun j => x j * y k.2) = y k.2 • x := funext fun _ => mul_comm _ _
    rw [e,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  simp only [eval_linearForms,hz] at he
  rw [← he]

end SpanMap
end
end MSPN

import MSPN.MarkedLocus
import MSPN.SpanLift
import MSPN.DirectSample

/-! # Regular functions on rational marked charts and on the marked graph -/
namespace MSPN
open MvPolynomial Set Projectivization
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski

namespace MarkedLocus
variable {K Z Y : Type} [Field K] {N d q : ℕ}

def regular (p : Z → Pt K N) : Subalgebra K (Z → K) where
  carrier := {f | ∃ (n : ℕ) (a b : MvPolynomial (Fin (N+1)) K),
    a.IsHomogeneous n ∧ b.IsHomogeneous n ∧
    (∀ z, eval (p z).rep b ≠ 0) ∧ ∀ z, eval (p z).rep a = f z * eval (p z).rep b}
  mul_mem' := by
    rintro f g ⟨n,a,b,ha,hb,h,e⟩ ⟨m,c,u,hc,hu,k,r⟩
    refine ⟨n+m,a*c,b*u,ha.mul hc,hb.mul hu,?_,?_⟩
    · intro z
      rw [map_mul]
      exact mul_ne_zero (h z) (k z)
    · intro z
      rw [map_mul,map_mul,e,r,Pi.mul_apply]
      ac_rfl
  add_mem' := by
    rintro f g ⟨n,a,b,ha,hb,h,e⟩ ⟨m,c,u,hc,hu,k,r⟩
    refine ⟨n+m,a*u + b*c,b*u,(ha.mul hu).add (hb.mul hc),hb.mul hu,?_,?_⟩
    · intro z
      rw [map_mul]
      exact mul_ne_zero (h z) (k z)
    · intro z
      rw [map_add,map_mul,map_mul,map_mul,e,r,Pi.add_apply]
      ring
  algebraMap_mem' c :=
    ⟨0,C c,C 1,isHomogeneous_C _ _,isHomogeneous_C _ _,fun _ => by simp,
      fun z => by rw [eval_C,eval_C,mul_one];rfl⟩

variable {p : Z → Pt K N}

theorem regular_open [TopologicalSpace Z] (hp : Continuous p)
    (i : Fin (N+1)) (hi : ∀ z, (p z).rep i ≠ 0) :
    ∀ f ∈ regular p, IsOpen {z | f z ≠ 0} := by
  rintro f ⟨n,a,b,ha,hb,h,e⟩
  have hc := homogeneous_zero_closed (Nat.succ_pos n) (ha.mul (isHomogeneous_X K i))
  have he : {z | f z ≠ 0} = p ⁻¹' {x : Pt K N | eval x.rep (a * X i) = 0}ᶜ := by
    ext z
    simp [e,h z,hi z]
  rw [he]
  exact hc.isOpen_compl.preimage hp

theorem regular_pull {r : Y → Pt K N} {f : Pt K N → Pt K N} (hf : Presented d f)
    (g : Y → Z) (hg : ∀ y, p (g y) = f (r y))
    {u : Z → K} (hu : u ∈ regular p) : (u ∘ g) ∈ regular r := by
  obtain ⟨n,a,b,ha,hb,h,e⟩ := hu
  obtain ⟨P,hP,_,he⟩ := hf
  let v := fun y i => eval (r y).rep (P i)
  have ev (y) (Q : MvPolynomial (Fin (N+1)) K) :
      eval (r y).rep (bind₁ P Q) = eval (v y) Q :=
    eval₂Hom_bind₁ (RingHom.id K) _ _ _
  have hv (y) : ∃ k : K, k ≠ 0 ∧ k • (p (g y)).rep = v y := by
    obtain ⟨hz,hh⟩ := he (r y).rep (r y).rep_nonzero
    rw [mk_rep,← hg] at hh
    obtain ⟨k,hk⟩ := (mk_eq_mk_iff' _ _ _ hz (p (g y)).rep_nonzero).mp
      (hh.symm.trans (mk_rep _).symm)
    refine ⟨k,fun hn => hz ?_,hk⟩
    rwa [hn,zero_smul,eq_comm] at hk
  refine ⟨_,bind₁ P a,bind₁ P b,ha.aeval P hP,hb.aeval P hP,?_,?_⟩
  · intro y
    obtain ⟨k,hk,ek⟩ := hv y
    rw [ev,← ek,eval_homogeneous_smul hb]
    exact mul_ne_zero (pow_ne_zero _ hk) (h _)
  · intro y
    obtain ⟨k,hk,ek⟩ := hv y
    rw [ev,ev,← ek,eval_homogeneous_smul ha,eval_homogeneous_smul hb,e,Function.comp_apply]
    ac_rfl

theorem regular_comp (g : Y → Z) {u : Z → K} (hu : u ∈ regular p) :
    (u ∘ g) ∈ regular (p ∘ g) := by
  obtain ⟨n,a,b,ha,hb,h,e⟩ := hu
  exact ⟨n,a,b,ha,hb,fun y => h _,fun y => e _⟩

def affine (i : Fin (N+1)) (x : Pt K N) : Fin (N+1) → K :=
  (x.rep i)⁻¹ • x.rep

theorem affine_ne {x : Pt K N} {i : Fin (N+1)} (h : x.rep i ≠ 0) :
    affine i x ≠ 0 := smul_ne_zero (inv_ne_zero h) x.rep_nonzero

theorem affine_mk {x : Pt K N} {i : Fin (N+1)} (h : x.rep i ≠ 0) :
    x = Projectivization.mk K _ (affine_ne h) :=
  ((mk_eq_mk_iff' K _ _ (affine_ne h) x.rep_nonzero).mpr ⟨_,rfl⟩ |>.trans x.mk_rep).symm

theorem linear_regular (i : Fin (N+1)) (hi : ∀ z, (p z).rep i ≠ 0)
    (B : (Fin (N+1) → K) →ₗ[K] (Fin (q+1) → K)) (k : Fin (q+1)) :
    (fun z => B (affine i (p z)) k) ∈ regular p := by
  refine ⟨1,linearForms B k,X i,linearForms_homogeneous B k,isHomogeneous_X K i,?_,?_⟩
  · intro z
    rw [eval_X]
    exact hi z
  · intro z
    change eval (p z).rep (linearForms B k) = B (affine i (p z)) k * eval (p z).rep (X i)
    rw [eval_linearForms,eval_X,affine,map_smul,Pi.smul_apply,smul_eq_mul,
      mul_comm _ (B _ _),mul_assoc,inv_mul_cancel₀ (hi z),mul_one]

theorem basis_mem {a : ℕ} {U : Submodule K (Z → K)}
    (u : Module.Basis (Fin a) K U) (hu : ∀ i, (u i).val ∈ regular p) :
    ∀ f : U, f.val ∈ regular p := by
  intro f
  have he := u.sum_repr f
  have he' : f.val = ∑ i, (u.repr f i) • (u i).val := by
    have ee := congrArg U.subtype he.symm
    rw [map_sum] at ee
    exact ee
  rw [he']
  exact (regular p).sum_mem fun i _ => (regular p).toSubmodule.smul_mem _ (hu i)

end MarkedLocus
end
end MSPN

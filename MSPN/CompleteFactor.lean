import MSPN.LinePair
import MSPN.FactorProduct
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

namespace MSPN
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open SectionGluing
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y : Scheme.{0}} {f : Y ⟶ X}

namespace SectionGluing
variable (p : I → Y.pt K) (π : Y ⟶ Sp K)
    (over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id K)

theorem finite_restriction [CharZero K] [IsIntegral Y] [IsProper π] (A : Y.Line) :
    Module.Finite K (restriction p π over A) := by
  let := π.spFn.toAlgebra
  have := Volume.finite_sections π A
  let S := Volume.sections π A
  choose s hs he using fun v : S => (show ∃ s : Y.Raw, A.Reg s ∧ Y.atGen s = v.val from v.property)
  let F : S →ₗ[K] restriction p π over A := {
    toFun := fun v => ⟨restrict p (s v),s v,hs v,rfl⟩
    map_add' := by
      intro a b
      have e : s (a+b) = s a + s b := (hs _).eq_of_atGen_eq ((hs a).add (hs b))
        (by rw [map_add,he,he,he]; rfl)
      apply Subtype.ext
      change restrict p (s (a+b)) = restrict p (s a) + restrict p (s b)
      rw [e]
      exact funext fun _ => map_add _ _ _
    map_smul' := by
      intro r a
      have e : s (r • a) = π.spCoord r * s a :=
        (hs _).eq_of_atGen_eq ((hs a).left_mul' (π.regAt_spCoord r))
          (by rw [map_mul,he,he]; rfl)
      apply Subtype.ext
      change restrict p (s (r • a)) = r • restrict p (s a)
      rw [e]
      funext i
      simp only [restrict,map_mul,Scheme.Hom.eval_spCoord,over,RingHom.id_apply,
        Pi.smul_apply,smul_eq_mul] }
  apply Module.Finite.of_surjective F
  intro r
  obtain ⟨t,ht,et⟩ := r.property
  let v : S := ⟨Y.atGen t,t,ht,rfl⟩
  have e : s v = t := (hs v).eq_of_atGen_eq ht (he v)
  refine ⟨v,Subtype.ext ?_⟩
  change restrict p (s v) = r.val
  rwa [e]

variable {p π over} {A : Y.Line} {U : Submodule K (I → K)} {a : ℕ}

/-- The factor evaluates a basis of all sections in the chosen stalk frames. -/
def completeFactor (eq : U = restriction p π over A)
    (u : Basis (Fin a) K U) (i₀ : Fin a) : Factor (Frame.system u i₀) := by
  have h (j : Fin a) : ∃ t : Y.Raw, A.Reg t ∧ restrict p t = (u j).val :=
    (show (u j).val ∈ restriction p π over A by rw [← eq]; exact (u j).property)
  choose s hs he using h
  refine ⟨Y,A,p,fun _ => 1,fun _ => one_ne_zero,s,hs,?_,?_⟩
  · intro t j
    rw [one_mul]
    exact congrFun (he j) t
  intro v hv
  let w : U := ⟨restrict p v,by rw [eq]; exact ⟨v,hv,rfl⟩⟩
  refine ⟨fun j => u.repr w j,fun t => ?_⟩
  have h := congrArg (fun z : U => z.val t) (u.sum_repr w)
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at h
  rw [one_mul]
  exact h.symm

@[simp] theorem completeFactor_scheme (eq : U = restriction p π over A)
    (u : Basis (Fin a) K U) (i₀ : Fin a) : (completeFactor eq u i₀).X = Y := rfl

end SectionGluing
end
end MSPN

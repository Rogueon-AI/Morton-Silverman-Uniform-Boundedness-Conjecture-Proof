import MSPN.ChooseAfter
import MSPN.CodeRing
import MSPN.CompleteEmbedding
import MSPN.FieldDescent

/-! # From an embedded normal model to the height contradiction -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry BirationalSystems Filter
open scoped Classical
noncomputable section

variable {N d D k a : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)}
  {M : NormalModel C} {R : ResolutionChart M.π M.H}
  {A : PairLift.GeoMarks (M.lift R) L} {H : M.Coordinates R A}

attribute [local instance] projectiveZariski

theorem PairLift.marks_for_change (E : PairLift C) (T : CoordinateChange s E.q)
    (H : E.L.NewForms T) (A : Polarization (E.L.change T H).X (E.L.change T H).g
      (codeRatios limitFilter (codeAt c)) (d^C.period))
    (hm : ∀ x, E.L.ν (E.P.project x) ∈ marksOf s) :
    ∃ Z : E.GeoMarks ((E.L.change T H).withField c A), Z.F = projectivity T := by
  let F := projectivity T
  have ht (x : E.P.X) : F (E.P.project x) ∈ ((E.L.change T H).withField c A).T := by
    refine ⟨Set.mem_image_of_mem F (E.project_mem x),?_⟩
    change E.L.ν (F.symm (F _)) ∈ marksOf s
    rw [F.symm_apply_apply]
    exact hm x
  refine ⟨⟨rfl,T,F,fun _ => rfl,rfl,?_,?_,fun x => ⟨_,ht x⟩,fun _ => rfl⟩,rfl⟩
  · intro x
    change E.L.ν (F.symm (F x)) = _
    rw [F.symm_apply_apply]
  · intro x
    change F (E.L.g x) = F (E.L.g (F.symm (F x)))
    rw [F.symm_apply_apply]

namespace NormalModel

set_option maxHeartbeats 2200000 in
theorem flat_of_order (M : NormalModel C) (va : M.H.IsVeryAmple M.π)
    (base : M.V.g ≫ M.π = M.π) (hd : 2 ≤ d) (hc : c ≠ 0)
    (ho : (M.lift M.resolution).RecoveredOrder c L) :
    ∃ (R : ResolutionChart M.π M.H) (t : ℕ),
      ∀ m₀ : ℕ, ∃ m ≥ m₀, Nonempty (FlatFamily (M.lift R) L m t) := by
  obtain ⟨i,hci⟩ := Function.ne_iff.mp hc
  let e : Fin (k-1+1) ≃ Fin k := finCongr (by have := i.isLt; omega)
  have hce : c ∘ e ≠ 0 := by
    intro bad
    have := congrFun bad (e.symm i)
    simp only [Function.comp_apply,e.apply_symm_apply,Pi.zero_apply] at this
    exact hci this
  obtain ⟨B⟩ := CodeBase.exists_of_ne_zero _ hce
  obtain ⟨f,r,hj,hr⟩ := B.coeff_lift
  have : CharZero B.B.Fn := charZero_of_injective_ringHom B.G.b.spFn.injective
  change ∃ (T : CoordinateChange s M.q) (H : M.L.NewForms T)
    (A : Polarization (M.L.change T H).X (M.L.change T H).g
      (codeRatios limitFilter (codeAt c)) (d^C.period)),
    L = (M.L.change T H).withField c A ∧
      let K := Subfield.closure (codeRatios limitFilter (codeAt c))
      Ideal.map (MvPolynomial.map K.subtype)
        (Ideal.span ((MvPolynomial.map K.subtype) ⁻¹' equationsThrough L.X M.r)) =
          Ideal.span (supportEquations L.X) at ho
  obtain ⟨T,H,A,rfl,hi⟩ := ho
  obtain ⟨φ,hφ,he⟩ := M.V.transformed_basis M.v T
  have := M.complete_embedding T φ va he
  have := M.V.base
  let F := projectivity T
  let z := F ∘ M.V.imagePoint M.v
  have hz : closure (Set.range z) = (M.L.change T H).X := by
    rw [show Set.range z = F '' Set.range (M.V.imagePoint M.v) from Set.range_comp _ _,
      ← F.image_closure]
    exact congrArg (fun U => F '' U) M.dense
  have hdyn (t) : (M.L.change T H).g (z t) = z (M.V.step t) := by
    change F (M.L.g (F.symm (F _))) = F _
    rw [F.symm_apply_apply]
    exact congrArg F (M.graph t)
  obtain ⟨Y,b,h,g,u,hint,hproj,hmono,sq,dyn,polar,hh⟩ :=
    field_descent M.π φ M.V.p M.V.over M.V.dense z he hz A M.V.g base
      M.V.step M.V.eq hdyn f r hr (R := M.r) hi
  let L' := (M.L.change T H).withField c A
  have hm : Mono (prod.lift b (show Y ⟶ PSpace (Fin (L'.q+1)) from h)) := hmono
  refine M.flat_after_resolution (L := L') hd hce B (Sp.map f) hj b h g u sq dyn polar ?_
  intro R
  obtain ⟨Z,hZ⟩ := (M.lift R).marks_for_change (c := c) T H A (M.lift_marked R)
  have ev (t) : PSpace.Rep (φ.pt (M.V.p t)) (Z.F (M.V.imagePoint M.v t)).rep := by
    rw [hZ]
    exact he t
  exact ⟨Z,⟨φ,hφ,ev⟩,hh⟩

theorem contradiction_of_cutoff (M : NormalModel C) (va : M.H.IsVeryAmple M.π)
    (base : M.V.g ≫ M.π = M.π) (hd : 2 ≤ d) (hD : 1 ≤ D) (kv : KawamataViehweg)
    (hb : (M.lift M.resolution).Cutoff) : False := by
  obtain ⟨k,c,L,hc,ho,cheap⟩ := M.minimize_first hd hb
  obtain ⟨R,t,ht⟩ := M.flat_of_order va base hd hc ho
  exact (M.lift R).fixed_contradiction hd hD kv L (cheap R) ⟨t,ht⟩

theorem contradiction (M : NormalModel C) (va : M.H.IsVeryAmple M.π)
    (base : M.V.g ≫ M.π = M.π) (hd : 2 ≤ d) (hD : 1 ≤ D) (kv : KawamataViehweg) : False := by
  obtain ⟨r,hr,h⟩ := (M.lift M.resolution).exists_raise
  let E := (M.lift M.resolution).raise r hr
  let M' : NormalModel C := { M with r := r, L := E.L, degree := E.degree }
  exact M'.contradiction_of_cutoff va base hd hD kv h

end NormalModel
end
end MSPN

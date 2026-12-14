import MSPN.LiveMarks

/-! # Transport the complete projective basis through resolution and reframing -/
namespace MSPN.BirationalSystems
open AlgebraicGeometry CategoryTheory Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open MSPN.SectionGluing
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] {X Y Z : Scheme.{0}} {f : Y ⟶ X}
namespace Invariant
variable {π : X ⟶ Sp K} {H : X.Line} (V : Invariant π H) (R : ResolutionChart π H)

abbrev coordinates := restriction V.p π V.over H

theorem transfer :
    ∃ (e : V.coordinates ≃ₗ[K] (V.marks R).chart.V) (a : V.Idx R → K),
      (∀ i, a i ≠ 0) ∧ ∀ v i, (e v).val i = a i * v.val i.val := by
  have := V.base
  have := V.proper
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨u,hu⟩ := LineBundle.isomorphic_iff.mp R.eL
  let a (i : V.Idx R) := (V.p i.val).eval u.val
  have ha (i : V.Idx R) : a i ≠ 0 := (u.isUnit.map (V.p i.val).eval).ne_zero
  let B := (V.marks R).chart
  let w (v : V.coordinates) : V.Idx R → K := fun i => a i * v.val i.val
  have hm (v : V.coordinates) : w v ∈ B.V := by
    obtain ⟨s,hs,he⟩ := v.property
    have hl : R.L.Reg (u.val*s) := by rw [← hu]; exact LineBundle.reg_principalLine_mul.mpr hs
    refine ⟨_,hl.pull R.f,?_⟩
    funext i
    change (B.m i).eval (R.f.rawMap (u.val * s)) = a i * v.val i.val
    have hd : R.f.pt (B.m i) = V.p i.val := V.point_eq R i
    rw [← Scheme.pt.eval_pt,hd,map_mul]
    exact congrArg (a i * ·) (congrFun he i.val)
  let F : V.coordinates →ₗ[K] B.V := {
    toFun := fun v => ⟨w v,hm v⟩
    map_add' := fun _ _ => Subtype.ext (funext fun _ => mul_add _ _ _)
    map_smul' := fun _ _ => Subtype.ext (funext fun _ => mul_left_comm _ _ _) }
  have hi : Function.Injective F := by
    intro v b h
    obtain ⟨s,hs,he⟩ := v.property
    obtain ⟨t,ht,ht'⟩ := b.property
    have e : s = t := by
      apply SectionGluing.ext (fun i : V.Idx R => V.p i.val) (V.point_dense R) hs ht
      funext i
      change restrict V.p s i.val = restrict V.p t i.val
      rw [he,ht']
      exact mul_left_cancel₀ (ha i) (congrFun (congrArg Subtype.val h) i)
    exact Subtype.ext (he.symm.trans (e ▸ ht'))

  have hsur : Function.Surjective F := by
    intro v
    have hv := B.sub (R.f.lineMap R.L) v.property
    obtain ⟨t,ht,et⟩ := hv
    have hr : ((B.j ≫ R.f).lineMap R.L).Reg t := by rw [Scheme.Hom.comp_lineMap]; exact ht
    obtain ⟨s,hs,es⟩ := (show ∃ s : X.Raw, R.L.Reg s ∧ (B.j ≫ R.f).rawMap s = t from
      extends_of_dvr V.normal B.dvr hr)
    let r : X.Raw := (u⁻¹).val * s
    have hur : u.val * r = s := Units.mul_inv_cancel_left u s
    have hr' : H.Reg r := by
      apply (LineBundle.reg_principalLine_mul (u := u)).mp
      rwa [hu,hur]
    let b : V.coordinates := ⟨restrict V.p r,r,hr',rfl⟩
    refine ⟨b,Subtype.ext ?_⟩
    funext i
    change (V.p i.val).eval u.val * (V.p i.val).eval r = v.val i
    rw [← map_mul,hur,← et,← es]
    change (V.p i.val).eval s = (B.p i).eval ((B.j ≫ R.f).rawMap s)
    rw [← Scheme.pt.eval_pt,show (B.j ≫ R.f).pt (B.p i) = V.p i.val from V.point_eq R i]
  exact ⟨LinearEquiv.ofBijective F ⟨hi,hsur⟩,a,ha,fun _ _ => rfl⟩

end Invariant
end
end MSPN.BirationalSystems

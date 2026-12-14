import MSPN.RegularFiber
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-! # The linear system of all sections through a rational point -/
namespace MSPN.SheafCuts
open AlgebraicGeometry CategoryTheory IsLocalRing Module
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence
open scoped Classical
noncomputable section

variable {B : Scheme.{0}} (D : B.Line) (y : B)

abbrev κ := ResidueField (O y)

def pointValues : Set (O y) :=
  {r | r ∈ maximalIdeal (O y) ∧ ∃ s : B.Raw, D.Reg s ∧ s y = r}

def Separates : Prop :=
  ∀ z : B, z ≠ y → ∃ s : B.Raw, D.Reg s ∧ s y ∈ maximalIdeal (O y) ∧ IsUnit (s z)

/-- The coefficient field maps to global regular functions and its
residue at the chosen rational point is the identity. -/
structure Scalars where
  coeff : κ y →+* B.Raw
  regular : ∀ a, (1 : B.Line).Reg (coeff a)
  split : ∀ a, residue (O y) (coeff a y) = a

theorem through_of_span [IsNoetherianRing (O y)] (σ : Scalars y) (hsep : Separates D y)
    (hspan : Ideal.span (pointValues D y) = maximalIdeal (O y)) :
    Nonempty (Through D y) := by
  let _ : Module (κ y) B.Raw := Module.compHom B.Raw σ.coeff
  let V : Submodule (κ y) B.Raw := {
    carrier := {s | D.Reg s ∧ s y ∈ maximalIdeal (O y)}
    zero_mem' := ⟨LineBundle.reg_zero _,zero_mem _⟩
    add_mem' := fun hs ht => ⟨hs.1.add ht.1,add_mem hs.2 ht.2⟩
    smul_mem' := by
      intro a s hs
      change D.Reg (σ.coeff a * s) ∧ (σ.coeff a * s) y ∈ _
      exact ⟨by simpa only [one_mul] using (σ.regular a).mul hs.1,
        Ideal.mul_mem_left _ _ hs.2⟩ }
  let m (s : V) : maximalIdeal (O y) := ⟨s.val y,s.property.2⟩
  let d : V →ₗ[κ y] CotangentSpace (O y) := {
    toFun s := jet _ (m s)
    map_add' := fun s t => map_add (jet _) (m s) (m t)
    map_smul' := by
      intro a s
      let t : O y := σ.coeff a y
      change jet _ (t • (m s)) = a • jet _ (m s)
      rw [map_smul]
      exact (IsScalarTower.algebraMap_smul (κ y) t (jet _ (m s))).symm.trans
        (congrArg (fun c : κ y => c • jet _ (m s)) (σ.split a)) }
  let bad (z : B) : Submodule (κ y) V := {
    carrier := {s | s.val z ∈ maximalIdeal (B.Os z)}
    zero_mem' := zero_mem (maximalIdeal (B.Os z))
    add_mem' := by
      intro s t hs ht
      exact (maximalIdeal (B.Os z)).add_mem (show s.val z ∈ maximalIdeal (B.Os z) from hs)
        (show t.val z ∈ maximalIdeal (B.Os z) from ht)
    smul_mem' := fun a s hs => Ideal.mul_mem_left (maximalIdeal (B.Os z)) (σ.coeff a z) (show s.val z ∈ maximalIdeal (B.Os z) from hs) }
  let _ : Module (κ y) V := inferInstanceAs (Module (κ y) ↥V)
  refine ⟨⟨V,Subtype.val,fun v => v.property.1,fun v => v.property.2,d,
    fun _ => rfl,?_,bad,?_,?_⟩⟩
  · apply LinearMap.range_eq_top.mp
    have h : (maximalIdeal (O y)).cotangentImage = ⊤ := by
      rw [← direction_image]
      apply CotangentSpace.span_image_eq_top_iff.mpr
      exact top_unique fun v _ => Submodule.subset_span (show v.val ∈ maximalIdeal (O y) from v.property)
    apply top_unique
    rw [← ((congrArg Ideal.cotangentImage hspan).trans h)]
    let S : Set (maximalIdeal (O y)) := Set.range m
    have he : pointValues D y = (maximalIdeal (O y)).subtype '' S := by
      ext r
      constructor
      · rintro ⟨hr,s,hs,rfl⟩
        exact ⟨_,⟨⟨s,hs,hr⟩,rfl⟩,rfl⟩
      · rintro ⟨_,⟨s,rfl⟩,rfl⟩
        exact ⟨s.property.2,s.val,s.property.1,rfl⟩
    rw [he,Ideal.cotangentImage_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨s,rfl⟩
  · intro z hz h
    obtain ⟨s,hs,hy,hu⟩ := hsep z hz
    have h' : (⟨s,hs,hy⟩ : V) ∈ bad z := by rw [h]; exact Submodule.mem_top
    exact (show s z ∈ maximalIdeal (B.Os z) from h') hu
  · intro z s h
    by_contra hn
    exact h hn

end
end MSPN.SheafCuts

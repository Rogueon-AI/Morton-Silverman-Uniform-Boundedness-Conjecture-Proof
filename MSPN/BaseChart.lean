import MSPN.BaseRingSections
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Pullback in a chart for a line bundle

The frame comparison asks only that a local generator pull back to
a local generator. All scalar expansion and uniqueness follow.
-/
namespace MSPN.BaseSections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta
open scoped Classical
noncomputable section

variable {X Y T : Scheme.{0}} {ι : Type} {M : X.Modules} {N : Y.Modules}
variable {g : Y ⟶ X} (q : Y ⟶ T) (a : M ⟶ (Scheme.Modules.pushforward g).obj N)

abbrev app (U : X.Opens) : Γ(M,U) ⟶ Γ(N,g ⁻¹ᵁ U) := a.app U

/-- A frame on an open and its pullback to the inverse image. -/
def Frame (U : X.Opens) : Prop :=
  ∃ s : Γ(M,U), Function.Bijective (fun r : Γ(X,U) => r • s) ∧
    Function.Bijective (fun r : Γ(Y,g ⁻¹ᵁ U) =>
      r • (app a U s : Γ(N,g ⁻¹ᵁ U)))

def combine (b : ι → Γ(T,⊤)) (U : X.Opens) (d : Finset ι) (v : ι → Γ(M,U)) :
    Γ(N,g ⁻¹ᵁ U) :=
  ∑ i ∈ d, coeff q (g ⁻¹ᵁ U) (b i) • (app a U (v i) : Γ(N,g ⁻¹ᵁ U))

theorem pull_smul (U : X.Opens) (r : Γ(X,U)) (s : Γ(M,U)) :
    app a U (r • s) = g.app U r • (app a U s : Γ(N,g ⁻¹ᵁ U)) :=
  a.app_smul r s

theorem combine_frame (b : ι → Γ(T,⊤)) (U : X.Opens)
    (d : Finset ι) (v : ι → Γ(X,U)) (s : Γ(M,U)) :
    combine q a b U d (fun i => v i • s) =
      (∑ i ∈ d, g.app U (v i) * coeff q (g ⁻¹ᵁ U) (b i)) • (app a U s : Γ(N,g ⁻¹ᵁ U)) := by
  unfold combine
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pull_smul,smul_smul,mul_comm]

variable {b : ι → Γ(T,⊤)} {U : X.Opens}

theorem expand (h : Frame a U)
    (e : RingExpansion (g.app U) (fun i => coeff q (g ⁻¹ᵁ U) (b i)))
    (t : Γ(N,g ⁻¹ᵁ U)) :
    ∃ (d : Finset ι) (v : ι → Γ(M,U)), combine q a b U d v = t := by
  obtain ⟨s,_,hs⟩ := h
  obtain ⟨r,rfl⟩ := hs.2 t
  obtain ⟨d,v,hv⟩ := e.expand r
  refine ⟨d,fun i => v i • s,?_⟩
  rw [combine_frame,hv]

theorem unique_zero (h : Frame a U)
    (e : RingExpansion (g.app U) (fun i => coeff q (g ⁻¹ᵁ U) (b i)))
    {d : Finset ι} {v : ι → Γ(M,U)} (hz : combine q a b U d v = 0) :
    ∀ i ∈ d, v i = 0 := by
  obtain ⟨s,hs,ht⟩ := h
  choose r hr using fun i => hs.2 (v i)
  rw [← funext hr,combine_frame] at hz
  have he := e.unique d r (ht.1 (hz.trans (zero_smul _ _).symm))
  intro i hi
  rw [← hr,he i hi]
  exact zero_smul _ _

theorem unique (h : Frame a U)
    (e : RingExpansion (g.app U) (fun i => coeff q (g ⁻¹ᵁ U) (b i)))
    {d : Finset ι} {v w : ι → Γ(M,U)}
    (hz : combine q a b U d v = combine q a b U d w) :
    ∀ i ∈ d, v i = w i := by
  have he : combine q a b U d (v - w) = 0 := by
    unfold combine at *
    simp only [Pi.sub_apply,map_sub,smul_sub,Finset.sum_sub_distrib,hz,sub_self]
  exact fun i hi => sub_eq_zero.mp (unique_zero q a h e he i hi)

theorem combine_map (b : ι → Γ(T,⊤)) {V : X.Opens} (j : V ⟶ U)
    (d : Finset ι) (v : ι → Γ(M,U)) :
    ((Scheme.Modules.pushforward g).obj N).presheaf.map j.op (combine q a b U d v) =
      combine q a b V d (fun i => M.presheaf.map j.op (v i)) := by
  change N.presheaf.map ((TopologicalSpace.Opens.map g.base).map j).op
    (combine q a b U d v) = _
  unfold combine
  rw [map_sum (N.presheaf.map ((TopologicalSpace.Opens.map g.base).map j).op).hom]
  apply Finset.sum_congr rfl
  intro i _
  rw [Scheme.Modules.map_smul]
  have hc : Y.presheaf.map ((TopologicalSpace.Opens.map g.base).map j).op
      (coeff q (g ⁻¹ᵁ U) (b i)) = coeff q (g ⁻¹ᵁ V) (b i) :=
    ConcreteCategory.congr_hom (q.appLE_map (by simp : g ⁻¹ᵁ U ≤ q ⁻¹ᵁ ⊤)
      ((TopologicalSpace.Opens.map g.base).map j).op) (b i)
  have hn : N.presheaf.map ((TopologicalSpace.Opens.map g.base).map j).op
      (app a U (v i)) = app a V (M.presheaf.map j.op (v i)) :=
    (ConcreteCategory.congr_hom (a.mapPresheaf.naturality j.op) (v i)).symm
  rw [hc,hn]

end
end MSPN.BaseSections

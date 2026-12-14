import MSPN.NormalizeStep
import MSPN.LiveMarks

/-!
# Invariant markings on the normalization

Take all rational lifts of the given points. The isomorphism locus gives
density, while commutation carries points above the exceptional set too.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {K : Type} [Field K] {W X : Scheme.{0}}

theorem dense_birat_marks [IsIntegral X] (ν : X ⟶ W) [IsSeparated ν] (hν : Birat ν)
    (S : Set (W.pt K)) (dense : DenseRange fun t : S => t.val.support) :
    DenseRange fun t : (ν.pt ⁻¹' S) => t.val.support := by
  let U := ν ⁻¹ᵁ isoLocus ν
  let j := U.ι ≫ ν
  have : IsOpenImmersion j := by
    unfold j U
    rw [← morphismRestrict_ι]
    infer_instance
  apply dense_iff_inter_open.mpr
  intro V hV hn
  obtain ⟨x,hx,hU⟩ := dense_iff_inter_open.mp hν.dense_preimage_isoLocus V hV hn
  have hp : (U.ι ⁻¹' V).Nonempty := ⟨⟨x,hU⟩,hx⟩
  obtain ⟨t,ht⟩ := dense.exists_mem_open (j.isOpenMap _ (hV.preimage U.ι.continuous))
    (hp.image j)
  let a := t.val.lift j (Set.image_subset_range _ _ ht)
  have ha : j.pt a = t.val := Scheme.pt.pt_lift ..
  have hm : ν.pt (U.ι.pt a) ∈ S := by
    rw [← Scheme.pt.pt_comp,ha]
    exact t.property
  obtain ⟨z,hz,he⟩ := ht
  have eq : z = a.support := j.injective (he.trans (congrArg Scheme.pt.support ha).symm)
  exact ⟨U.ι a.support,eq ▸ hz,⟨_,hm⟩,rfl⟩

theorem normalize_marks [CharZero K] [IsIntegral W]
    (π : W ⟶ Sp K) [IsProper π] (g : W ⟶ W) [IsDominant g]
    {H : W.Line} (ha : H.IsAmple) (hf : H.GloballyGenerated)
    (S : Set (W.pt K))
    (over : ∀ y ∈ S, (π.pt y).toRingHom = RingHom.id K)
    (dense : DenseRange fun t : S => t.val.support) (stable : Set.MapsTo g.pt S S) :
    ∃ (X : Scheme.{0}) (ν : X ⟶ W)
      (V : BirationalSystems.Invariant (ν ≫ π) (ν.lineMap H)),
      IsFinite ν ∧ Birat ν ∧ V.g ≫ ν = ν ≫ g ∧ Set.range V.p = ν.pt ⁻¹' S := by
  obtain ⟨X,ν,G,hX,hN,hfin,hbir,hπ,hG,hcomm,hA,hF⟩ := normalize_step π g ha hf
  let T := ν.pt ⁻¹' S
  have hstep (t : T) : G.pt t.val ∈ T := by
    change ν.pt (G.pt t.val) ∈ S
    rw [← Scheme.pt.pt_comp,hcomm,Scheme.pt.pt_comp]
    exact stable t.property
  let V : BirationalSystems.Invariant (ν ≫ π) (ν.lineMap H) := {
    normal := hN, ample := hA, free := hF, g := G
    T := T, p := Subtype.val
    over := fun t => by rw [Scheme.pt.pt_comp]; exact over _ t.property
    dense := dense_birat_marks ν hbir S dense
    step := fun t => ⟨_,hstep t⟩, eq := fun _ => rfl }
  exact ⟨X,ν,V,hfin,hbir,hcomm,Subtype.range_val⟩

end
end MSPN

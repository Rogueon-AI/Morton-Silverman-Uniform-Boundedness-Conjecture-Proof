import MSPN.AdjacentSample
import MSPN.AdjacentScaling
import MSPN.Slices

/-!
# Moving the adjacent-system sample

Both determinant tests are natural under ring maps. Thus they belong to
the same algebra of functions as the coordinate labels on every slice.
The test for a chosen section has the same property. This lets each
node and graph pair move into an independently prescribed dense set.
-/

namespace MSPN
open Matrix Set Function
open scoped Classical
noncomputable section

variable {a b h R : ℕ} {K X Z : Type} [Field K]

namespace GraphPattern

theorem pivot_mem {J : ℕ} (P : GraphPattern J)
    (A : Subalgebra K (Z → K)) (v : Z → Fin J → K)
    (hv : ∀ i, (fun z => v z i) ∈ A) :
    (fun z => (P.wedge (v z)).toCols₁.det) ∈ A ∧
      (fun z => (P.rows (v z)).toCols₁.det) ∈ A := by
  let c : Fin J → A := fun i => ⟨_,hv i⟩
  let φ (z : Z) : A →+* K := (Pi.evalRingHom (fun _ : Z => K) z).comp A.val.toRingHom
  have he (z : Z) : φ z ∘ c = v z := rfl
  have hw : ((P.wedge c).toCols₁.det).val = fun z => (P.wedge (v z)).toCols₁.det := by
    funext z
    change φ z (P.wedge c).toCols₁.det = _
    rw [RingHom.map_det,← he z,← P.map_wedge]
    rfl
  have hr : ((P.rows c).toCols₁.det).val = fun z => (P.rows (v z)).toCols₁.det := by
    funext z
    change φ z (P.rows c).toCols₁.det = _
    rw [RingHom.map_det,← he z,← P.map_rows]
    rfl
  rw [← hw,← hr]
  exact ⟨Subtype.property _,Subtype.property _⟩

end GraphPattern

namespace AdjacentPlan
variable {U W : Submodule K (X → K)} {G : Set (X × X)}
  {D : AdjacentPlan a b h R}
  {u : Module.Basis (Fin a) K U} {w : Module.Basis (Fin b) K W}
  {Y : Fin D.q → X} {T : Fin D.s → G}

/-- Openness on a parameter space, allowing bases and nodes to vary.
Only the coordinate values and individual nonzero tests need to be regular. -/
theorem good_open_family [TopologicalSpace Z] (D : AdjacentPlan a b h R)
    (A : Subalgebra K (Z → K))
    (hA : ∀ f ∈ A, IsOpen {z | f z ≠ 0})
    (u : Z → Module.Basis (Fin a) K U) (w : Z → Module.Basis (Fin b) K W)
    (Y : Z → Fin D.q → X) (T : Z → Fin D.s → G)
    (hu : ∀ i k, (fun z => (u z k).val (Y z i)) ∈ A)
    (hw : ∀ i k, (fun z => (w z k).val (Y z i)) ∈ A)
    (hgu : ∀ j side, (fun z => (u z (D.test j side)).val (endpoint (T z j) side)) ∈ A)
    (hgw : ∀ j side k, (fun z => (w z k).val (endpoint (T z j) side)) ∈ A) :
    IsOpen {z | D.Good (u z) (w z) (Y z) (T z)} := by
  let v := fun z => D.values (u z) (w z) (Y z) (T z)
  have hv (i : Fin D.J) : (fun z => v z i) ∈ A := by
    obtain ⟨l,rfl⟩ := D.index.surjective i
    rcases l with ((⟨j,k⟩|⟨j,k⟩)|⟨j,side,k⟩)
    · simpa only [v,values,scaled,Equiv.symm_apply_apply,Pi.one_apply,one_mul] using hu j k
    · simpa only [v,values,scaled,Equiv.symm_apply_apply,Pi.one_apply,one_mul] using hw j k
    · simpa only [v,values,scaled,Equiv.symm_apply_apply,Pi.one_apply,one_mul] using hgw j side k
  obtain ⟨hp,hr⟩ := D.pattern.pivot_mem A v hv
  have ht : IsOpen {z | D.Tests (u z) (T z)} := by
    simp only [Tests,ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun side =>
      hA _ (hgu j side)
  have he : {z | D.Good (u z) (w z) (Y z) (T z)} =
      {z | (D.pattern.wedge (v z)).toCols₁.det ≠ 0} ∩ {z | D.Tests (u z) (T z)} ∩
      {z | (D.pattern.rows (v z)).toCols₁.det ≠ 0} := by
    ext z
    exact ⟨fun g => ⟨⟨g.wedge,g.tests⟩,g.rows⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  exact ((hA _ hp).inter ht).inter (hA _ hr)

variable [TopologicalSpace X] [TopologicalSpace G]

theorem const_mem (A : Subalgebra K (Z → K)) (c : K) :
    (fun _ : Z => c) ∈ A := A.algebraMap_mem c

theorem update_mem {I : Type} [DecidableEq I] (A : Subalgebra K (Z → K))
    (z : I → Z) (i j : I) (f : Z → K) (hf : f ∈ A) :
    (fun t => f (update z i t j)) ∈ A := by
  by_cases h : j = i
  · subst j
    simp only [update_self]; exact hf
  · simp only [update_of_ne h]
    exact const_mem A _

omit [TopologicalSpace G] in
theorem open_nodes (D : AdjacentPlan a b h R) (T : Fin D.s → G)
    (A : Subalgebra K (X → K))
    (hAU : ∀ i, (u i).val ∈ A) (hAW : ∀ i, (w i).val ∈ A)
    (hA : ∀ f ∈ A, IsOpen {z | f z ≠ 0}) :
    @IsOpen _ (slices (Fin D.q) X) {Y | D.Good u w Y T} := by
  let _ : DecidableEq (Fin D.q) := Classical.typeDecidableEq _
  intro Y i
  exact D.good_open_family A hA (fun _ => u) (fun _ => w)
    (fun z => update Y i z) (fun _ => T)
    (fun j k => update_mem A Y i j _ (hAU k)) (fun j k => update_mem A Y i j _ (hAW k))
    (fun _ _ => const_mem A _) (fun _ _ _ => const_mem A _)

omit [TopologicalSpace X] in
theorem open_graph (D : AdjacentPlan a b h R) (Y : Fin D.q → X)
    (B : Subalgebra K (G → K))
    (hBU : ∀ i side, (fun r : G => (u i).val (endpoint r side)) ∈ B)
    (hBW : ∀ i side, (fun r : G => (w i).val (endpoint r side)) ∈ B)
    (hB : ∀ f ∈ B, IsOpen {z | f z ≠ 0}) :
    @IsOpen _ (slices (Fin D.s) G) {T | D.Good u w Y T} := by
  let _ : DecidableEq (Fin D.s) := Classical.typeDecidableEq _
  intro T i
  exact D.good_open_family B hB (fun _ => u) (fun _ => w)
    (fun _ => Y) (fun z => update T i z)
    (fun _ _ => const_mem B _) (fun _ _ => const_mem B _)
    (fun j side => update_mem B T i j _ (hBU (D.test j side) side))
    (fun j side k => update_mem B T i j _ (hBW k side))

theorem slice_choose {I : Type} [Finite I] [TopologicalSpace Z]
    {p : (I → Z) → Prop} (ho : @IsOpen _ (slices I Z) {z | p z})
    {z : I → Z} (hz : p z) {M : I → Set Z} (hM : ∀ i, Dense (M i)) :
    ∃ w, p w ∧ ∀ i, w i ∈ M i := by
  let _ := slices I Z
  have hd := dense_marked_tuples (A := fun _ : I => Z) hM id denseRange_id
    (fun w i => continuous_update_slice w i)
  obtain ⟨_,⟨w,hw,rfl⟩,hp⟩ := hd.exists_mem_open ho ⟨z,hz⟩
  exact ⟨w,hp,hw⟩

theorem Good.move (g : D.Good u w Y T)
    (A : Subalgebra K (X → K)) (B : Subalgebra K (G → K))
    (hAU : ∀ i, (u i).val ∈ A) (hAW : ∀ i, (w i).val ∈ A)
    (hBU : ∀ i side, (fun r : G => (u i).val (endpoint r side)) ∈ B)
    (hBW : ∀ i side, (fun r : G => (w i).val (endpoint r side)) ∈ B)
    (hA : ∀ f ∈ A, IsOpen {z | f z ≠ 0}) (hB : ∀ f ∈ B, IsOpen {z | f z ≠ 0})
    (M : Fin D.q → Set X) (N : Fin D.s → Set G)
    (hM : ∀ i, Dense (M i)) (hN : ∀ j, Dense (N j)) :
    ∃ (Y' : Fin D.q → X) (T' : Fin D.s → G), D.Good u w Y' T' ∧ (∀ i, Y' i ∈ M i) ∧ ∀ j, T' j ∈ N j := by
  obtain ⟨Y',g',hy⟩ := slice_choose (D.open_nodes T A hAU hAW hA) g hM
  obtain ⟨T',g'',ht⟩ := slice_choose (D.open_graph Y' B hBU hBW hB) g' hN
  exact ⟨Y',T',g'',hy,ht⟩

theorem Good.move_open [IrreducibleSpace X] [IrreducibleSpace G] (g : D.Good u w Y T)
    (A : Subalgebra K (X → K)) (B : Subalgebra K (G → K))
    (hAU : ∀ i, (u i).val ∈ A) (hAW : ∀ i, (w i).val ∈ A)
    (hBU : ∀ i side, (fun r : G => (u i).val (endpoint r side)) ∈ B)
    (hBW : ∀ i side, (fun r : G => (w i).val (endpoint r side)) ∈ B)
    (hA : ∀ f ∈ A, IsOpen {z | f z ≠ 0}) (hB : ∀ f ∈ B, IsOpen {z | f z ≠ 0})
    (hc : ∀ side, Continuous (fun r : G => endpoint r side))
    (hd : ∀ side, DenseRange (fun r : G => endpoint r side))
    (M : Fin D.q → Set X) (N : Fin D.s → Bool → Set X)
    (hM : ∀ i, IsOpen (M i) ∧ (M i).Nonempty)
    (hN : ∀ j side, IsOpen (N j side) ∧ (N j side).Nonempty) :
    ∃ (Y' : Fin D.q → X) (T' : Fin D.s → G), D.Good u w Y' T' ∧ (∀ i, Y' i ∈ M i) ∧
      ∀ j side, endpoint (T' j) side ∈ N j side := by
  let L := fun j => {r : G | ∀ side, endpoint r side ∈ N j side}
  have hL (j : Fin D.s) : Dense (L j) := by
    have ho : IsOpen (L j) := by
      simp only [L,ofPred_forall]
      exact isOpen_iInter_of_finite fun side => (hN j side).1.preimage (hc side)
    obtain ⟨r,_,hr⟩ := simultaneous_avoidance (Y := fun _ : Bool => X)
      dense_univ (fun side (r : G) => endpoint r side) hc hd (N j)
      (fun side => (hN j side).1) (fun side => (hN j side).2)
    exact ho.dense ⟨r,hr⟩
  exact g.move A B hAU hAW hBU hBW hA hB M L (fun i => (hM i).1.dense (hM i).2) hL

end AdjacentPlan
end
end MSPN

import MSPN.MultiplierGluing

/-!
# Adjacent systems on a dense family of points

The two observed spaces can be proper subsystems. Completeness is
required only for the space of multipliers. A choice of local frames
on the observed locus also yields algebras with open nonvanishing tests.
-/
namespace MSPN
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open SectionGluing
open scoped Classical
noncomputable section

variable {K I J : Type} [Field K] {X : Scheme.{0}} {U W V : Submodule K (I → K)}

/-- A geometric presentation of adjacent section spaces. The test
sections generating M need not be the whole space of its sections. -/
structure LineSystems.Witness (U W V : Submodule K (I → K)) where
  X : Scheme.{0}
  [integral : IsIntegral X]
  π : X ⟶ Sp K
  p : I → X.pt K
  over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id K
  dense : DenseRange fun i => (p i).support
  M : X.Line
  L : X.Line
  small : U ≤ restriction p π over M
  large : W ≤ restriction p π over (M * L)
  complete : V = restriction p π over L
  generate : ∀ x : X, ∃ s : X.Raw, M.Reg s ∧ IsUnit (s x) ∧ restrict p s ∈ U
  free : ∀ i, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s (p i).support)
  products : ∀ v ∈ V, ∀ z : U, v * z.val ∈ W

attribute [instance] LineSystems.Witness.integral

def LineSystems (U W V : Submodule K (I → K)) : Prop := Nonempty (LineSystems.Witness U W V)

namespace LineSystems

theorem hU (h : LineSystems U W V) : GeneratesAtPoints U := by
  obtain ⟨S⟩ := h
  intro i
  obtain ⟨s,_,hs,hm⟩ := S.generate (S.p i).support
  exact ⟨⟨_,hm⟩,(hs.map (S.p i).evalOs).ne_zero⟩

theorem hV (h : LineSystems U W V) : GeneratesAtPoints V := by
  obtain ⟨S⟩ := h
  rw [S.complete]
  intro i
  obtain ⟨s,hs,hu⟩ := S.free i
  exact ⟨⟨restrict S.p s,s,hs,rfl⟩,(hu.map (S.p i).evalOs).ne_zero⟩

theorem hL (h : LineSystems U W V) : MultiplierExtension U W V := by
  obtain ⟨S⟩ := h
  choose u hu hi hm using S.generate
  have gen : S.M.Generates u := ⟨hu,fun x => ⟨x,hi x⟩⟩
  have hp := S.products
  rw [S.complete] at hp ⊢
  exact multiplier_subsystems S.p S.π S.over S.dense gen hm S.large hp

/-- All functions regular at the observed supports, in a common
algebra. The representing germs may be arbitrary elsewhere. -/
def algebra (p : I → X.pt K) (π : X ⟶ Sp K)
    (over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id K) : Subalgebra K (I → K) where
  carrier := {f | ∃ s : X.Raw, (∀ i, X.RegAt (p i).support s) ∧ restrict p s = f}
  mul_mem' := by
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨s*t,fun i => (hs i).mul (ht i),funext fun _ => map_mul _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨s+t,fun i => (hs i).add (ht i),funext fun _ => map_add _ _ _⟩
  algebraMap_mem' c := by
    refine ⟨π.spCoord c,fun i => π.regAt_spCoord c _,?_⟩
    funext i
    change (p i).eval _ = c
    rw [Scheme.Hom.eval_spCoord,over,RingHom.id_apply]

variable {p : I → X.pt K} {π : X ⟶ Sp K}
  {over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id K}

theorem regular [TopologicalSpace I] (hc : Continuous fun i => (p i).support) :
    ∀ f ∈ algebra p π over, IsOpen {i | f i ≠ 0} := by
  rintro _ ⟨s,hs,rfl⟩
  have he : {i | restrict p s i ≠ 0} =
      (fun i => (p i).support) ⁻¹' (X.unitOpen s : Set X) := by
    ext i
    change (p i).evalOs (s (p i).support) ≠ 0 ↔ (p i).support ∈ X.unitOpen s
    rw [← isUnit_iff_ne_zero,isUnit_map_iff,(hs i).mem_unitOpen]
  rw [he]
  exact (X.unitOpen s).isOpen.preimage hc

/-- In the chart of a nonvanishing section all ratios of sections
of the same bundle are regular at every sampled point. -/
theorem ratio_mem {L : X.Line} {f g : I → K}
    (hf : f ∈ restriction p π over L) (hg : g ∈ restriction p π over L)
    (hn : ∀ i, g i ≠ 0) : f / g ∈ algebra p π over := by
  obtain ⟨s,hs,rfl⟩ := hf
  obtain ⟨t,ht,rfl⟩ := hg
  have hu (i) : IsUnit (t (p i).support) :=
    (isUnit_map_iff (p i).evalOs _).mp (isUnit_iff_ne_zero.mpr (hn i))
  let a : X.Rawˣ := LineBundle.unitize t
  have ha (i) : L.RegAt (p i).support a.val := (ht _).unitize (hu i)
  refine ⟨(↑a⁻¹ : X.Raw) * s,fun i => (ha i).frame_iff'.mp (hs _),?_⟩
  funext i
  apply (eq_div_iff (hn i)).mpr
  have he : (p i).eval t = (p i).eval a.val :=
    (p i).eval_congr (LineBundle.unitize_apply (hu i)).symm
  change (p i).eval _ * (p i).eval t = (p i).eval s
  rw [he,← map_mul,mul_right_comm,Units.inv_mul,one_mul]

theorem regular_in_chart {L : X.Line}
    (h : (1 : I → K) ∈ restriction p π over L) :
    ∀ f ∈ restriction p π over L, f ∈ algebra p π over := by
  intro f hf
  simpa using ratio_mem hf h (fun i => one_ne_zero)

variable [TopologicalSpace I]

/-- On the sampled locus the functions in the two observed spaces are
normalized by reference sections. The references need not belong to the
observed subsystems. -/
def Framed (U W V : Submodule K (I → K)) : Prop :=
  ∃ S : Witness U W V, (Continuous fun i => (S.p i).support) ∧
    (1 : I → K) ∈ restriction S.p S.π S.over S.M ∧
    (1 : I → K) ∈ restriction S.p S.π S.over (S.M * S.L)

theorem Framed.systems (h : Framed U W V) : LineSystems U W V :=
  ⟨h.choose⟩

theorem Witness.framed (S : Witness U W V) (hc : Continuous fun i => (S.p i).support)
    (hu : (1 : I → K) ∈ U) (hw : (1 : I → K) ∈ W) : Framed U W V :=
  ⟨S,hc,S.small hu,S.large hw⟩

theorem Framed.algebra (h : Framed U W V) :
    ∃ A : Subalgebra K (I → K),
      (∀ f : U, f.val ∈ A) ∧ (∀ f : W, f.val ∈ A) ∧
      ∀ f ∈ A, IsOpen {z | f z ≠ 0} := by
  obtain ⟨S,hc,h₁,h₂⟩ := h
  exact ⟨LineSystems.algebra S.p S.π S.over, fun f => regular_in_chart h₁ _ (S.small f.property),
    fun f => regular_in_chart h₂ _ (S.large f.property), regular hc⟩

omit [TopologicalSpace I] in
/-- Pulling through a scheme morphism preserves the algebra of
functions regular on the chosen locus. -/
theorem pull_mem {Y : Scheme.{0}} {q : J → Y.pt K} {ρ : Y ⟶ Sp K}
    {base : ∀ i, (ρ.pt (q i)).toRingHom = RingHom.id K}
    (g : Y ⟶ X) (f : J → I) (he : ∀ i, g.pt (q i) = p (f i))
    {a : I → K} (ha : a ∈ algebra p π over) : (fun i => a (f i)) ∈ algebra q ρ base := by
  obtain ⟨s,hs,rfl⟩ := ha
  refine ⟨g.rawMap s,fun i => Scheme.RegAt.map g (q i).support ?_,?_⟩
  · have h := hs (f i)
    rwa [← he,Scheme.pt.support_pt] at h
  · funext i
    exact (Scheme.pt.eval_pt g (q i) s).symm.trans
      (congrArg (fun t : X.pt K => t.eval s) (he i))

variable [TopologicalSpace J]

/-- A graph chart with two actual projections to the source scheme.
The index type J can be a subset of pairs with its own topology. -/
def GraphFramed (U W V : Submodule K (I → K)) (ends : J → Bool → I) : Prop :=
  ∃ S : Witness U W V, (Continuous fun i => (S.p i).support) ∧
    (1 : I → K) ∈ restriction S.p S.π S.over S.M ∧
    (1 : I → K) ∈ restriction S.p S.π S.over (S.M * S.L) ∧
    ∃ (Y : Scheme.{0}) (q : J → Y.pt K) (g : Bool → (Y ⟶ S.X)),
      (Continuous fun i => (q i).support) ∧ ∀ i side, (g side).pt (q i) = S.p (ends i side)

variable {ends : J → Bool → I}

theorem GraphFramed.framed (h : GraphFramed U W V ends) : Framed U W V :=
  let ⟨S,hc,h₁,h₂,_⟩ := h
  ⟨S,hc,h₁,h₂⟩

theorem GraphFramed.algebras (h : GraphFramed U W V ends) :
    ∃ (A : Subalgebra K (I → K)) (B : Subalgebra K (J → K)),
      (∀ f : U, f.val ∈ A) ∧ (∀ f : W, f.val ∈ A) ∧
      (∀ (f : U) side, (fun r => f.val (ends r side)) ∈ B) ∧
      (∀ (f : W) side, (fun r => f.val (ends r side)) ∈ B) ∧
      (∀ f ∈ A, IsOpen {z | f z ≠ 0}) ∧ ∀ f ∈ B, IsOpen {z | f z ≠ 0} := by
  obtain ⟨S,hc,h₁,h₂,Y,q,g,hq,he⟩ := h
  let A := algebra S.p S.π S.over
  have hU : ∀ f : U, f.val ∈ A := fun f => regular_in_chart h₁ _ (S.small f.property)
  have hW : ∀ f : W, f.val ∈ A := fun f => regular_in_chart h₂ _ (S.large f.property)
  have base (i : J) : ((g false ≫ S.π).pt (q i)).toRingHom = RingHom.id K := by
    change (S.π.pt ((g false).pt (q i))).toRingHom = _
    rw [he,S.over]
  let B := algebra q (g false ≫ S.π) base
  have pull (a : I → K) (ha : a ∈ A) (side : Bool) :
      (fun r => a (ends r side)) ∈ B :=
    pull_mem (g side) (fun i => ends i side) (fun i => he i side) ha
  exact ⟨A,B,hU,hW,fun f => pull _ (hU f),fun f => pull _ (hW f),regular hc,regular hq⟩

end LineSystems
end
end MSPN

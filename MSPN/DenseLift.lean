import MSPN.TransportLift

/-!
# Descent from a dense set of graph pairs

Only the source projections of the recorded graph pairs must be dense.
The projected equations and the wedge identities are closed conditions,
so graph descent holds on the whole embedded variety.
-/
namespace MSPN
open Projectivization MvPolynomial Set
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski

variable {N d D q R : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

/-- A realization of graph pairs with dense first projection. -/
structure DenseDisplays (F : EmbeddedGraph s)
    (B : Module.Basis (Fin (q+1)) (LimitField s) F.V) (L : RawLift C q R) : Prop where
  hx : ∀ z : F.G, coords F B z.val.1 ≠ 0
  hy : ∀ z : F.G, coords F B z.val.2 ≠ 0
  range : closure (Set.range (fun z : F.G => Projectivization.mk _ (coords F B z.val.1) (hx z))) = L.X
  values : ∀ z : F.G, L.g (mk _ (coords F B z.val.1) (hx z)) =
    mk _ (coords F B z.val.2) (hy z)

variable {F : EmbeddedGraph s} {B B' : Module.Basis (Fin (q+1)) (LimitField s) F.V}
  {L : RawLift C q R}

theorem Displays.dense (h : Displays F B L) : DenseDisplays F B L :=
  ⟨h.hx,h.hy,by rw [h.range,L.closed.closure_eq],h.values⟩

theorem DenseDisplays.change (h : DenseDisplays F B L) (T : CoordinateChange s q)
    (he : ∀ x, coords F B' x = T (coords F B x)) (H : L.NewForms T) :
    DenseDisplays F B' (L.change T H) := by
  have hx (z : F.G) : coords F B' z.val.1 ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ T.injective).mpr (h.hx z)
  have hy (z : F.G) : coords F B' z.val.2 ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ T.injective).mpr (h.hy z)
  have hp (a : F.X) (ha : coords F B a ≠ 0) (ha' : coords F B' a ≠ 0) :
      Projectivization.mk _ (coords F B' a) ha' =
        projectivity T (Projectivization.mk _ (coords F B a) ha) := by
    rw [projectivity_mk]
    exact (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,by rw [one_smul,← he]⟩
  refine ⟨hx,hy,?_,?_⟩
  · change _ = projectivity T '' L.X
    rw [← h.range, (projectivity T).image_closure, ← range_comp]
    exact congrArg closure (congrArg Set.range (funext fun z => hp _ (h.hx z) (hx z)))
  · intro z
    change (projectivity T ∘ L.g ∘ (projectivity T).symm) _ = _
    rw [hp _ (h.hx z) _,hp _ (h.hy z) _,Function.comp_apply,Function.comp_apply,
      Homeomorph.symm_apply_apply,h.values]

/-- A polynomial law on the sampled source extends to its closure when
the original tuple is basepoint-free there. The projected tuple may
vanish, so only the original one is used as the reference line. -/
theorem ProjectionLaws.extend {K Ω : Type} [Field K] {E : Subfield K}
    {W : Set (Pt K q)} {P : Fin (q+1) → MvPolynomial (Fin (q+1)) K}
    (x : Ω → Fin (q+1) → K) (hx : ∀ a, x a ≠ 0)
    (hW : closure (Set.range (fun a => Projectivization.mk K (x a) (hx a))) = W)
    (h : ProjectionLaws E (Set.range (fun a => Projectivization.mk K (x a) (hx a))) P R)
    (hp : ∀ i, (P i).IsHomogeneous d)
    (hn : ∀ z (hz : z ≠ 0), Projectivization.mk K z hz ∈ W → (fun i => eval z (P i)) ≠ 0) :
    ProjectionLaws E W P R := by
  have sub : Set.range (fun a => Projectivization.mk K (x a) (hx a)) ⊆ W :=
    subset_closure.trans hW.subset
  constructor
  · intro p m hm hpm hv l
    apply equation_on_dense x hx hW.symm.subset (projForm_homogeneous l hpm)
    intro a
    exact h.vanish p m hm hpm (fun z hz h => hv z hz (sub h)) l _ (hx a) (Set.mem_range_self a)
  · intro l
    apply proportional_on_dense x (fun a i => eval (x a) (P i)) hx hW.symm.subset hp
      (fun i => projForm_homogeneous l (hp i)) hn
    · exact fun _ => ⟨1,(one_smul _ _).symm⟩
    · intro a
      obtain ⟨c,hc⟩ := h.scalar l _ (hx a) (Set.mem_range_self a)
      exact ⟨c,funext hc⟩

open WedgeDescent in
theorem RawLift.recover_dense (L : RawLift C q R) {k : ℕ} {c : Fin k → LimitField s}
    {F : EmbeddedGraph s} {B : Module.Basis (Fin (q+1)) (LimitField s) F.V}
    (h : DenseDisplays F B L) (hd : d^C.period ≤ R) (hR : 1 ≤ R)
    {ι : Type} [Fintype ι] {w : ι → Fin R → Fin (q+1) × Fin (q+1)}
    (full : Complete w)
    (desc : Descends (Subfield.closure (codeRatios limitFilter (codeAt c)))
      (wordRows w (fun z : F.G => coords F B z.val.1) (fun z : F.G => coords F B z.val.2))) :
    Nonempty (Polarization L.X L.g (codeRatios limitFilter (codeAt c)) (d^C.period)) := by
  let A := L.forms
  have sub : Set.range (fun z : F.G => Projectivization.mk _ (coords F B z.val.1) (h.hx z)) ⊆ L.X :=
    subset_closure.trans h.range.subset
  have laws := ProjectionLaws.of_graph (g := L.g) w _ _ desc full hR hd A.hP
    h.hx h.hy rfl h.values (fun v hv hvX => A.ha v hv (sub hvX))
  exact Polarization.of_projections A.P A.J A.hP A.hJ hd A.hb L.irreducible
    (laws.extend _ h.hx h.range A.hP (fun x hx hw => (A.ha x hx hw).choose))
    A.hn A.he A.ha A.hm

end
end MSPN

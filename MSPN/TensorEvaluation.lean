import MSPN.FrameGrid

/-!
# One product estimate supplies all determinant grids

From a single nonempty open for tensor evaluations, pull back along the
finitely many independent choices of grid entries. This uses only density
and continuity for one point at a time.
-/
namespace MSPN
open Set
open scoped Classical
noncomputable section
variable {N d D k n m J : ℕ} {s : ∀ i, Large N d D i}
  {C : Core s} {c : Fin k → LimitField s} {L : Normalized C c} {a : Costs}
  {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {M : Set X} {T : Set A}

def Copies (n : ℕ) (M : Set X) : Set (Fin n → X) := {z | ∀ i, z i ∈ M}

structure TensorEvaluation (L : Normalized C c) (a : Costs) (n m : ℕ)
    {X : Type} [TopologicalSpace X] (M : Set X) (S : LinearSystem X (LimitField s)) where
  Y : TotalSpace
  B : Matrix (S.Axis n) (S.Axis n) (LimitField s)
  det : B.det ≠ 0
  off : ∀ Z : Set Y.X, IsClosed Z → Z ≠ Set.univ →
    @Generically _ (slices (Fin n) X) (Copies n M) fun z =>
      ∃ y : Y.X, y ∉ Z ∧ OnFamily L a n m Y y (S.tensor B z)

variable {S : LinearSystem X (LimitField s)}

structure Usable (T : Set A) (M : Set X) (r : S.Slot A) : Prop where
  cont : ∀ i, Continuous (r.point i)
  dom : ∀ i, DenseRange (r.point i)
  marked : ∀ i, MapsTo (r.point i) T M
  nz : Generically T fun z => r.denom z ≠ 0

theorem Generically.pull {p : X → Prop} (h : Generically M p) (f : A → X)
    (hc : Continuous f) (hd : DenseRange f) (hm : MapsTo f T M) :
    Generically T fun z => p (f z) := by
  obtain ⟨O,ho,hn,hh⟩ := h
  exact ⟨f ⁻¹' O,ho.preimage hc,hd.exists_mem_open ho hn,
    fun _ hz => hh _ (hm hz)⟩

theorem Generically.copies [IrreducibleSpace A] {p : A → Prop}
    (h : Generically T p) (hd : Dense T) (n : ℕ) :
    @Generically _ (slices (Fin n) A) (Copies n T) fun z => ∀ i, p (z i) := by
  let _ := slices (Fin n) A
  have : IrreducibleSpace (Fin n → A) := slice_irreducible
  apply generic_finite (slice_dense hd) (p := fun i z => p (z i))
  intro i
  exact h.pull _ (slice_projection i)
    (show Function.Surjective (fun z : Fin n → A => z i) from fun x => ⟨fun _ => x,rfl⟩).denseRange
    (fun _ hz => hz i)

theorem TensorEvaluation.column [IrreducibleSpace A]
    (P : TensorEvaluation L a n m M S)
    {r : S.Slot A} (use : Usable T M r) (hdense : Dense T)
    (width : 2 * (S.dim : ℝ) ≤ a.width)
    (hn : 0 < n) (hd : 2 ≤ d) {R : ℝ} (hR : 1 ≤ R) (hb : L.Bounded R)
    (J t : ℕ) (Z : Set P.Y.X) (hc : IsClosed Z) (hz : Z ≠ Set.univ) :
    @Generically _ (slices (Fin n) A) (Copies n T) fun z =>
      Column (charges C J t R hR hd a) c n m P.Y Z (fun i => r.value (z i)) := by
  let _ := slices (Fin n) X
  let _ := slices (Fin n) A
  have : IrreducibleSpace (Fin n → A) := slice_irreducible
  let pred := fun (l : Fin n → Fin S.Count) (z : Fin n → A) =>
    ∃ y : P.Y.X, y ∉ Z ∧ OnFamily L a n m P.Y y (S.tensor P.B (r.select l z))
  have ok (l) : Generically (Copies n T) (pred l) :=
    (P.off Z hc hz).pull (r.select l)
      (slice_continuous _ (fun i => use.cont (S.enc.symm (l i))))
      (slice_dominant _ (fun i => use.dom (S.enc.symm (l i))))
      (fun _ hm i => use.marked _ (hm i))
  obtain ⟨O,hO,hne,hp⟩ := generic_finite (slice_dense hdense) ok
  obtain ⟨U,hU,hnu,hu⟩ := use.nz.copies hdense n
  refine ⟨O ∩ U, hO.inter hU,nonempty_preirreducible_inter hO hU hne hnu,?_⟩
  intro z hmark hz'
  refine ⟨r.data P.B z,S.positive,width,P.det,?_,fun _ => one_ne_zero,
    r.data_value P.B z,?_⟩
  · intro i
    rw [r.data_denom]
    exact hu z hmark hz'.2 i
  · intro l
    obtain ⟨y,hy,hf⟩ := hp z hmark hz'.1 l
    rw [← r.data_lift P.B z l] at hf
    exact hf.eventual hn hd hR hb hc hy J t

end
end MSPN

import MSPN.DivisorBound
import MSPN.GenericChart
import MSPN.CodePoint
import MSPN.GraphFrame

/-!
# Geometric data before choosing an exceptional set

Opens on the product are pulled back through fixed dominant maps. The
convergence of each tuple of algebraic points is ordinary Zariski convergence
along the chosen ultrafilter. Neither a discriminant estimate nor a Vojta
inequality is an input to these geometric data.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical Topology
noncomputable section
variable {N d D k J n m : ℕ} {s : ∀ i, Large N d D i}
  {C : Core s} {c : Fin k → LimitField s} {L : Normalized C c}
  {a : Costs} {Y : TotalSpace}

open OAI.NumberTheory.Vojta in
def center (Y : TotalSpace) (x : AlgPt Y.π) : Y.X := supp x.val

/-- The base point and one projected point per factor suffice to recover
the field. Each component can be put in a different projective space. -/
def tupleDim (b q : ℕ) : Option (Fin n) → ℕ
  | none => b
  | some _ => q

def joined {K : Type} [Field K] {b q : ℕ}
    (base : Pt K b) (v : Fin n → Pt K q) : ∀ j, Pt K (tupleDim (n := n) b q j)
  | none => base
  | some j => v j

/-- A single affine chart at the limiting point with rational formulas
in both directions. The base point is the actual projective graph code.
The remaining estimate is for representatives of this point on the family. -/
def OnFamily (L : Normalized C c) (a : Costs) (n m : ℕ) (Y : TotalSpace)
    (y : Y.X) {α : Type} [Finite α] (w : α → LimitField s) : Prop :=
  ∃ (t : MarkedTuple L n m) (b : ℕ) (e : Fin (b+1) ≃ Fin k) (hc : c ∘ e ≠ 0)
      (M : AffineModel limitFilter (fun i => (s i).K) y),
    PointField.Birational
      (joined (Projectivization.mk _ (c ∘ e) hc)
        (fun j => upoint limitFilter (t.original j))) (fun j => M.r (M.a j)) ∧
    ∀ x : ℕ → OAI.NumberTheory.Vojta.AlgPt Y.π, M.Realizes x →
      ∃ E : ℝ, ∀ᶠ i in limitFilter,
        DivisorEstimate a (↑(d ^ C.period : ℕ)) m (scaleOf c i) E (Y.hK (x i)) (Y.hA (x i))
          (ht (fun j => Ultrafield.rep (w j) i))
          (fun j => normalizedProjectiveHeight (t.original j i))
          (fun j => normalizedProjectiveHeight (t.image j i))

theorem OnFamily.eventual {α : Type} [Finite α] {w : α → LimitField s}
    {y : Y.X} {Z : Set Y.X} {R : ℝ} (h : OnFamily L a n m Y y w)
    (hn : 0 < n) (hd : 2 ≤ d) (hR : 1 ≤ R) (hb : L.Bounded R)
    (hc : IsClosed Z) (hy : y ∉ Z) (J r : ℕ) :
    ∃ E : ℝ, ∀ᶠ i in limitFilter, Y.Evaluation (charges C J r R hR hd a) n m Z
      (scaleOf c i) E (fun j => Ultrafield.rep (w j) i) := by
  obtain ⟨t,b,e,hc',M,hch,hest⟩ := h
  obtain ⟨z,hz,hbase⟩ := exists_codePoint c e hc'
  let T := fun i => joined (z i) (fun j => t.original j i)
  have hT : (fun j => upoint limitFilter (fun i => T i j)) =
      joined (Projectivization.mk _ (c ∘ e) hc') (fun j => upoint limitFilter (t.original j)) := by
    funext j
    cases j with
    | none => exact hz
    | some j => rfl
  obtain ⟨x,hreal,hx,hfield⟩ := M.charts Y.π T (by rw [hT]; exact hch)
  obtain ⟨E,he⟩ := hest x hreal
  refine ⟨E,?_⟩
  have ho : ∀ᶠ i in limitFilter, center Y (x i) ∈ Zᶜ :=
    hx.tendsto.eventually (hc.isOpen_compl.eventually_mem hy)
  filter_upwards [t.bounded hb, he, ho, hbase, hfield] with i hi hcost hs hzi hfi
  have hzb : normalizedProjectiveHeight (z i) ≤ scaleOf c i :=
    hzi.le.trans (le_add_of_nonneg_left zero_le_one)
  have hh := (zero_le_one.trans (scaleOf_ge c i))
  let rates := charges C J r R hR hd a
  have hpow : (1:ℝ) < ↑(d ^ C.period : ℕ) := rates.he
  obtain ⟨hA,hw⟩ := hcost.uniform hpow hh hn hi.1 hi.2
  have hpt : ∀ j, normalizedProjectiveHeight (T i j) ≤
      R * scaleOf c i := by
    rintro (_|j)
    · exact hzb.trans (le_mul_of_one_le_left hh hR)
    · exact hi.1 j
  exact TotalSpace.evaluation_of_chart hfi.some hs hpt hA hw

/-- One family of dominant evaluations per ratio position. Only finitely
many maps are needed for the grid. They all precede the exceptional set. -/
structure ProductSystem (L : Normalized C c) (a : Costs) (n m : ℕ)
    {A : Type} [TopologicalSpace A] (M : Set A)
    (v : A → Fin n → LimitField s) where
  space : TotalSpace
  I : Type
  [finite : Finite I]
  projection : I → A → space.X
  continuous : ∀ j, Continuous (projection j)
  dominant : ∀ j, DenseRange (projection j)
  evaluate : ∀ z ∈ M, ∃ g : GridData n (LimitField s),
    0 < g.a ∧ 2 * (g.a:ℝ) ≤ a.width ∧ g.C.det ≠ 0 ∧
    (∀ b, g.denominator b ≠ 0) ∧ (∀ t, g.scale t ≠ 0) ∧
    (∀ b, v z b = g.numerator b / g.denominator b) ∧
    ∀ t : Fin n → Fin g.b, ∃ j, OnFamily L a n m space (projection j z) (g.lift t)

attribute [instance] ProductSystem.finite

theorem ProductSystem.good_open {A : Type} [TopologicalSpace A] [IrreducibleSpace A]
    {M : Set A} {v : A → Fin n → LimitField s} (P : ProductSystem L a n m M v)
    (hM : Dense M) (hn : 0 < n) (hd : 2 ≤ d) {R : ℝ} (hR : 1 ≤ R) (hb : L.Bounded R)
    (J r : ℕ) (Z : Set P.space.X) (hc : IsClosed Z) (hne : Z ≠ Set.univ) :
    Generically M (fun z => Column (charges C J r R hR hd a) c n m P.space Z (v z)) := by
  let O := fun j => P.projection j ⁻¹' Zᶜ
  have hnz : (Zᶜ : Set P.space.X).Nonempty := Set.nonempty_compl.mpr hne
  obtain ⟨z,_,hz⟩ := simultaneous_avoidance (Y := fun _ : P.I => P.space.X)
    hM P.projection P.continuous P.dominant (fun _ => Zᶜ)
    (fun _ => hc.isOpen_compl) (fun _ => hnz)
  refine ⟨⋂ j, O j, isOpen_iInter_of_finite (fun j => hc.isOpen_compl.preimage
    (P.continuous j)), ⟨z,Set.mem_iInter.mpr hz⟩, ?_⟩
  intro w hw ho
  obtain ⟨g,hg,hl,hc',hd',hs,hv,h⟩ := P.evaluate w hw
  refine ⟨g,hg,hl,hc',hd',hs,hv,?_⟩
  intro t
  obtain ⟨j,hj⟩ := h t
  exact hj.eventual hn hd hR hb hc (Set.mem_iInter.mp ho j) J r

/-- The common reconstruction chart, before an exceptional set is known.
The allowed domain can be shrunk for each pair n,m. -/
structure AdjointProducts (L : Normalized C c) (a : Costs) (n m : ℕ)
    (P : GraphPattern J) {B : Type} (G : Set (B × B))
    (V : Submodule (LimitField s) (B → LimitField s)) where
  A : Type
  [top : TopologicalSpace A]
  [irr : IrreducibleSpace A]
  marks : Set A
  dense : Dense marks
  x : A → Fin n → Fin J → LimitField s
  samples : Generically marks fun z => ∀ b, Nonempty (P.Sample (x z b) G V)
  spaces : ∀ j, ProductSystem L a n m marks (fun z b => x z b j)

attribute [instance] AdjointProducts.top AdjointProducts.irr

def AdjointProducts.toProducts {B : Type} {P : GraphPattern J} {G : Set (B × B)}
    {V : Submodule (LimitField s) (B → LimitField s)}
    (U : AdjointProducts L a n m P G V)
    (hn : 0 < n) (hd : 2 ≤ d) {R : ℝ} (hR : 1 ≤ R) (hb : L.Bounded R) :
    Products (charges C J P.degree R hR hd a) P G V c n m where
  A := U.A
  marks := U.marks
  dense := U.dense
  x := U.x
  samples := U.samples
  Y := fun j => (U.spaces j).space
  opens := fun j => (U.spaces j).good_open U.dense hn hd hR hb J P.degree

end
end MSPN

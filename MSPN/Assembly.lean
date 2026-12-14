import MSPN.Normalized
import MSPN.GraphCode
import MSPN.UltraGrid
import MSPN.VojtaBridge

/-!
# A common finite configuration

This is the arithmetic conclusion once the total spaces and evaluations
are supplied. It uses the same scales and the same ultrafilter for every
axis. There is no interchange of a limit and a varying number of factors.
-/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
variable {N d D k n m : ℕ} {s : ∀ i, Large N d D i} {c : Fin k → LimitField s}
  {ε : ℚ} {p : Rates}

def ratioLift (x : Fin n → Fin p.J → LimitField s) (i : ℕ) :
    Fin n → Fin p.J → Fin 2 → (s i).K :=
  fun b j => ![Ultrafield.rep (x b j) i,1]

/-- On a single column, global section values on every whole tuple
are the coordinates of the same linear transform of the pure tensors.
Only comparisons with the canonical and auxiliary heights are required. -/
def Column (p : Rates) (c : Fin k → LimitField s) (n m : ℕ)
    (Y : TotalSpace) (Z : Set Y.X) (v : Fin n → LimitField s) : Prop :=
  ∃ g : GridData n (LimitField s), 0 < g.a ∧ 2 * (g.a:ℝ) ≤ p.L ∧
    g.C.det ≠ 0 ∧ (∀ b, g.denominator b ≠ 0) ∧ (∀ t, g.scale t ≠ 0) ∧
    (∀ b, v b = g.numerator b / g.denominator b) ∧
    ∀ t : Fin n → Fin g.b, ∃ E : ℝ, ∀ᶠ i in limitFilter,
      Y.Evaluation p n m Z (scaleOf c i) E (fun j => Ultrafield.rep (g.lift t j) i)

theorem Column.upper {Y : TotalSpace} {Z : Set Y.X} {v : Fin n → LimitField s}
    (col : Column p c n m Y Z v) (he : 0 < ε)
    (h : ∃ C : ℝ, Y.Inequality D ε Z C) :
    ∀ᶠ E : ℝ in atTop, ∀ᶠ i in limitFilter,
      Upper p m ε (scaleOf c i) E (fun b => ![Ultrafield.rep (v b) i,1]) := by
  obtain ⟨g,ha,hL,hc,hd,hw,hv,hg⟩ := col
  obtain ⟨C,hC⟩ := h
  refine g.upper_of_ultra ha hL hc hd hw ?_ ?_
  · intro t
    obtain ⟨E,ht⟩ := hg t
    filter_upwards [eventually_ge_atTop (C + E + (ε:ℝ) * E)] with E' hE
    filter_upwards [ht] with i hi
    exact Y.section_of_evaluation hC he (s i).degree hi hE
  · intro b
    exact (Ultrafield.mk_rep _).trans (hv b)

variable {X : Type} {G : Set (X × X)} {V : Submodule (LimitField s) (X → LimitField s)}

/-- The inequality follows by minimizing the graph code on the orbit of the
chosen anchor rows. The bound on polynomial coefficients is not an input. -/
def Cheapest (Q : GraphPattern p.J) (G : Set (X × X))
    (V : Submodule (LimitField s) (X → LimitField s)) (c : Fin k → LimitField s) : Prop :=
  ∀ x : Fin p.J → LimitField s, Q.Sample x G V →
    ∀ᶠ i in limitFilter, chartValue Q.polynomials (codeAt x i) ≠ 0 ∧
      ht (codeAt c i) ≤ ht (chartValue Q.polynomials (codeAt x i))

theorem lower_sample {Q : GraphPattern p.J} (hr : Q.degree ≤ p.r)
    (cheap : Cheapest (p := p) Q G V c)
    (x : Fin p.J → LimitField s) (hx : Q.Sample x G V) :
    ∀ᶠ E : ℝ in atTop, ∀ᶠ i in limitFilter,
      Lower p (scaleOf c i) E (fun j => ![Ultrafield.rep (x j) i,1]) := by
  filter_upwards [lower_of_chart (p := p) Q.polynomials
    (fun j => (Q.degree_le j).trans hr)] with E hE
  filter_upwards [cheap x hx] with i hi
  exact hE _ (codeAt x i) _ hi.1 (by rw [scaleOf,add_sub_cancel_left]; exact hi.2)

/-- A configuration space can be any irreducible space with dense marks.
The exceptional set may vary arbitrarily on each total space. -/
structure Products (p : Rates) (Q : GraphPattern p.J)
    (G : Set (X × X)) (V : Submodule (LimitField s) (X → LimitField s))
    (c : Fin k → LimitField s) (n m : ℕ) where
  A : Type
  [top : TopologicalSpace A]
  [irr : IrreducibleSpace A]
  marks : Set A
  dense : Dense marks
  x : A → Fin n → Fin p.J → LimitField s
  samples : Generically marks fun z => ∀ b, Nonempty (Q.Sample (x z b) G V)
  Y : Fin p.J → TotalSpace
  opens : ∀ j (Z : Set (Y j).X), IsClosed Z → Z ≠ Set.univ →
    Generically marks fun z => Column p c n m (Y j) Z (fun b => x z b j)

attribute [instance] Products.top Products.irr

variable {Q : GraphPattern p.J}

theorem Products.supply (P : Products p Q G V c n m)
    (vojta : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (hD : 1 ≤ D) (he : 0 < ε) (hr : Q.degree ≤ p.r)
    (cheap : Cheapest (p := p) Q G V c) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ i in limitFilter,
      Configuration (s i).K p n m ε (scaleOf c i) E := by
  choose Z hc hn hh using fun j => (P.Y j).off_closed vojta hD he
  let property : Option (Fin p.J) → P.A → Prop := fun j z =>
    match j with
    | none => ∀ b, Nonempty (Q.Sample (P.x z b) G V)
    | some t => Column p c n m (P.Y t) (Z t) (fun b => P.x z b t)
  have ok : ∀ j, Generically P.marks (property j) := by
    rintro (_|j)
    · exact P.samples
    · exact P.opens j (Z j) (hc j) (hn j)
  obtain ⟨z,_,hz⟩ := generic_together P.dense ok
  have lo (b : Fin n) := lower_sample hr cheap (P.x z b) ((hz none b).some)
  have hi (j : Fin p.J) := Column.upper (hz (some j)) he (hh j)
  obtain ⟨E,hE,hlo,hhi⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_all.mpr lo).and (eventually_all.mpr hi))).exists
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_all.mpr hlo, eventually_all.mpr hhi] with i hl hu
  exact ⟨ratioLift (p := p) (P.x z) i,fun _ _ => Function.ne_iff.mpr ⟨1,one_ne_zero⟩,hl,hu⟩

theorem impossible_products
    (vojta : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (hD : 1 ≤ D) (hr : Q.degree ≤ p.r) (cheap : Cheapest (p := p) Q G V c)
    (big : Tendsto (scaleOf c) limitFilter atTop)
    (products : ∀ n m : ℕ, 0 < n → 0 < m → Nonempty (Products p Q G V c n m)) : False := by
  apply no_configurations D p
  intro n m hn hm ε he
  obtain ⟨P⟩ := products n m hn hm
  obtain ⟨E,hE,ht⟩ := P.supply vojta hD he hr cheap
  refine ⟨E,hE,fun U => ?_⟩
  obtain ⟨i,hi,hg⟩ := (ht.and (big.eventually (eventually_gt_atTop U))).exists
  exact ⟨_,hg,scaleOf_ge c i,(s i).K,inferInstance,inferInstance,(s i).degree,hi⟩

end
end MSPN

import MSPN.SharedKernel

/-! # Minimization independent of the adjoint systems -/
namespace MSPN
open Matrix Module Projectivization WedgeDescent Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {N d D q R k a b : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

namespace PairLift
variable (E : PairLift C)

abbrev validOrder (w : WordOrder (E.q+1) E.R) :=
  finrank (LimitField s) ((GraphPattern.direct w.word).equations E.P.G E.P.v) = w.t

theorem exists_valid : ∃ w, E.validOrder w := by
  obtain ⟨u,v,w,T,hk,_⟩ := exists_pivot_words E.P.v E.P.G E.R
  exact ⟨⟨u,v,w⟩,hk⟩

abbrev reference (w : WordOrder (E.q+1) E.R) (hr : E.validOrder w) : EmbeddedGraph s :=
  ⟨_,GraphPattern.direct w.word,E.P.X,E.P.G,E.P.V,E.P.v,GraphPattern.direct_complete w.word,hr⟩

theorem display (w : WordOrder (E.q+1) E.R) (hr : E.validOrder w) :
    DenseDisplays (E.reference w hr) E.P.v E.L :=
  ⟨fun z => Function.ne_iff.mpr (exists_eval_ne_zero E.P.v E.P.hV z.val.1),
    fun z => Function.ne_iff.mpr (exists_eval_ne_zero E.P.v E.P.hV z.val.2),
    E.dense,E.graph⟩

/-- Keep the equations homogeneous for the scheme-theoretic descent. -/
def RecoveredOrder (c : Fin k → LimitField s) (L : Normalized C c) : Prop :=
  ∃ (T : CoordinateChange s E.q) (H : E.L.NewForms T)
    (A : Polarization (E.L.change T H).X (E.L.change T H).g
      (codeRatios limitFilter (codeAt c)) (d^C.period)),
    L = (E.L.change T H).withField c A ∧
      let K := Subfield.closure (codeRatios limitFilter (codeAt c))
      Ideal.map (MvPolynomial.map K.subtype)
        (Ideal.span ((MvPolynomial.map K.subtype) ⁻¹' equationsThrough L.X E.R)) =
          Ideal.span (supportEquations L.X)

theorem recover_order (w : WordOrder (E.q+1) E.R) (hr : E.validOrder w)
    (hd : 2 ≤ d) (hb : E.Cutoff)
    {c : Fin (GraphPattern.direct w.word).size → LimitField s}
    (hc : (GraphPattern.direct w.word).IsGraphCode E.P.G E.P.v c) :
    ∃ L : Normalized C c, E.RecoveredOrder c L := by
  let U : InitialGraph C := ⟨E.reference w hr,E.q,Equiv.refl _,E.L,E.P.v,E.display w hr,
    le_trans (show 1 ≤ d^C.period from (pow_pos (show 0 < d by omega) C.period : 0 < d^C.period)) E.degree,E.degree⟩
  obtain ⟨L,hL⟩ := U.recover_strict hc
  have hi := hL.ideal hb
  obtain ⟨T,H,A,he⟩ := hL.recovered
  exact ⟨L,T,H,A,he,hi⟩

def BoundsOrder (w : WordOrder (E.q+1) E.R) (c : Fin k → LimitField s) : Prop :=
  ∀ (F : EmbeddedGraph s) (B : Basis (Fin (E.q+1)) (LimitField s) F.V),
    DenseDisplays F B E.L → ∀ (a b : ℕ) (D' : AdjacentPlan a b (E.q+1) E.R),
    WordOrder.mk D'.s D'.t D'.word = w →
    (∀ e : Basis (Fin (E.q+1)) (LimitField s) F.V,
      finrank (LimitField s) (D'.pattern.equations F.G e) = D'.t) →
    ∀ (x : Fin D'.J → LimitField s), D'.pattern.Sample x F.G F.V →
      ∀ᶠ i in limitFilter, chartValue D'.pattern.polynomials (codeAt x i) ≠ 0 ∧
        ht (codeAt c i) ≤ ht (chartValue D'.pattern.polynomials (codeAt x i))

theorem compare_sample {F : EmbeddedGraph s}
    {B : Basis (Fin (E.q+1)) (LimitField s) F.V} (h : DenseDisplays F B E.L)
    (D' : AdjacentPlan a b (E.q+1) E.R)
    (hr : E.validOrder ⟨D'.s,D'.t,D'.word⟩)
    (hd : ∀ e : Basis (Fin (E.q+1)) (LimitField s) F.V,
      finrank (LimitField s) (D'.pattern.equations F.G e) = D'.t)
    (T : Fin D'.s → E.P.G) (hT : ∀ e : Basis (Fin (E.q+1)) (LimitField s) E.P.V,
      D'.pattern.minors ((D'.pattern.evaluations E.P.G e).submatrix T id) ≠ 0)
    {x : Fin D'.J → LimitField s} (S : D'.pattern.Sample x F.G F.V) :
    ∃ M, D'.pattern.admissible (D'.pattern.anchors T E.P.v) M ∧
      ∃ u : LimitField s, u ≠ 0 ∧ D'.pattern.orbitCode (D'.pattern.anchors T E.P.v) M =
        u • chartValue D'.pattern.polynomials x := by
  let w : WordOrder (E.q+1) E.R := ⟨D'.s,D'.t,D'.word⟩
  obtain ⟨e,he⟩ := D'.pattern.equations_eq S fun b => (hd b).ge
  obtain ⟨b,hb⟩ := h.match_kernel (E.display w hr) w e
  change D'.pattern.equations F.G e = D'.pattern.equations E.P.G b at hb
  have hk : LinearMap.ker (D'.pattern.rows x).mulVecLin ≤
      LinearMap.ker ((D'.pattern.evaluations E.P.G b).submatrix T id).mulVecLin := by
    rw [← he,hb]
    intro v hv
    change D'.pattern.evaluations E.P.G b *ᵥ v = 0 at hv
    exact funext fun i => congrFun hv (T i)
  obtain ⟨u,hu,hh⟩ := D'.pattern.minors_proportional _ _ S.rowPivot hk (hT b)
  refine ⟨_,D'.pattern.anchor_admissible T E.P.v b (hT b),u,hu,?_⟩
  rw [GraphPattern.orbitCode,D'.pattern.orbitRows_anchors T E.P.v b,GraphPattern.chartValue_eq,hh]

end PairLift
end
end MSPN

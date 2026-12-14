import MSPN.BeforeAdjoints

/-! # A single graph height bound for every subsequent dense adjoint chart -/
namespace MSPN
open Matrix Module Projectivization WedgeDescent Filter OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {N d D q R k a b : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

theorem height_of_proportional {J : ℕ} (P : GraphPattern J) {x : Fin J → LimitField s}
    (y : Fin P.size → LimitField s) (hne : chartValue P.polynomials x ≠ 0)
    (h : ∃ u : LimitField s, u ≠ 0 ∧ y = u • chartValue P.polynomials x) :
    ∀ᶠ i in limitFilter, chartValue P.polynomials (codeAt x i) ≠ 0 ∧
      ht (codeAt y i) = ht (chartValue P.polynomials (codeAt x i)) := by
  obtain ⟨u,hu,he⟩ := h
  have hz (j) : Ultrafield.mk (u := limitFilter) (fun i => codeAt x i j) = x j :=
    Ultrafield.mk_rep _
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  have hn : ∀ᶠ i in limitFilter, chartValue P.polynomials (codeAt x i) k ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rw [P.chartValue_ultra hz]; exact hk)
  have hc' : ∀ᶠ i in limitFilter, Ultrafield.rep u i ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rw [Ultrafield.mk_rep]; exact hu)
  have hall : ∀ᶠ i in limitFilter, ∀ j, Ultrafield.rep (y j) i =
      Ultrafield.rep u i * chartValue P.polynomials (codeAt x i) j := by
    apply eventually_all.mpr
    intro j
    apply Ultrafield.mk_eq_mk.mp
    change Ultrafield.mk (Ultrafield.rep _) =
      Ultrafield.mk (u := limitFilter) (Ultrafield.rep u * fun i =>
        chartValue P.polynomials (codeAt x i) j)
    rw [Ultrafield.mk_rep, map_mul, Ultrafield.mk_rep, P.chartValue_ultra hz]
    exact congrFun he j
  filter_upwards [hn,hc',hall] with i hi hci hei
  have hh : codeAt y i = Ultrafield.rep u i • chartValue P.polynomials (codeAt x i) := funext hei
  exact ⟨Function.ne_iff.mpr ⟨k,hi⟩,by rw [hh,ht_rescale _ hci]⟩

namespace PairLift
variable (E : PairLift C)

set_option maxHeartbeats 1400000 in
theorem cheapest_order (hd : 2 ≤ d) (hb : E.Cutoff)
    (w : WordOrder (E.q+1) E.R) (hr : E.validOrder w) :
    ∃ (c : Fin (GraphPattern.direct w.word).size → LimitField s) (L : Normalized C c),
      c ≠ 0 ∧ E.RecoveredOrder c L ∧ E.BoundsOrder w c := by
  let P := GraphPattern.direct w.word
  obtain ⟨T,hT⟩ := P.exists_frame E.P.G E.P.v (GraphPattern.direct_complete w.word) hr
  have hn (e : Basis _ _ E.P.V) := P.minors_ne_of_span _ (hT e).1
  obtain ⟨M,hM,hmin⟩ := P.orbit_minimum_ultra (P.anchors T E.P.v)
    ⟨_,P.anchor_admissible T E.P.v E.P.v (hn E.P.v)⟩
  let c := P.orbitCode (P.anchors T E.P.v) M
  have hc : P.IsGraphCode E.P.G E.P.v c := ⟨T,M,(hT E.P.v).1,hM,rfl⟩
  obtain ⟨L,hL⟩ := E.recover_order w hr hd hb hc
  refine ⟨c,L,hc.ne_zero,hL,?_⟩
  intro F B dis a b D' hw hdim x S
  subst w
  obtain ⟨N,hN,he⟩ := E.compare_sample dis D' hr hdim T hn S
  filter_upwards [hmin N hN,height_of_proportional D'.pattern _
    (D'.pattern.chartValue_ne_zero x S.rowPivot) he] with i hi ho
  exact ⟨ho.1,le_trans hi ho.2.le⟩

theorem cheap_before_adjoints (hd : 2 ≤ d) (hb : E.Cutoff) :
    ∃ (k : ℕ) (c : Fin k → LimitField s) (L : Normalized C c),
      c ≠ 0 ∧ E.RecoveredOrder c L ∧
      ∀ w : WordOrder (E.q+1) E.R, E.validOrder w → E.BoundsOrder w c := by
  choose c L h using E.cheapest_order hd hb
  obtain ⟨w,hw,hmin⟩ := cheapest_exists E.exists_valid (fun w hw i => ht (codeAt (c w hw) i))
  refine ⟨_,c w hw,L w hw,(h w hw).1,(h w hw).2.1,?_⟩
  intro w' hw' F B dis a b D' eq hdim x S
  filter_upwards [hmin w' hw',(h w' hw').2.2 F B dis a b D' eq hdim x S] with i hi ho
  exact ⟨ho.1,hi.trans ho.2⟩

end PairLift
end
end MSPN

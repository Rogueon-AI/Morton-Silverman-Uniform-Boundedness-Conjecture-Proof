import MSPN.PairData
import MSPN.OpenPopulation

namespace MSPN.PairData
open Module Set AdjacentPlan
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a b q : ℕ} (P : PairData K a b q) (R : ℕ)

theorem local_plan (O : Set P.X) (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ D : AdjacentPlan a b (q+1) R, P.Rank D ∧ ∃ z : P.Row D, P.family D z ⊆ O := by
  obtain ⟨F,hf,hfs⟩ := Frame.exists_on P.u (ho.dense hn) fun f => P.regA _ (P.AU f)
  obtain ⟨H,hh,hhs⟩ := Frame.exists_on P.w (ho.dense hn) fun f => P.regA _ (P.AW f)
  obtain ⟨D,Y,T,hg,hr⟩ := exists_adjacent_plan F.e H.e P.hU P.hV P.hL P.dimV P.G R
  let U := {z | (F.e P.i0).val z ≠ 0}
  let W := {z | (H.e P.j0).val z ≠ 0}
  have hu : IsOpen U := P.regA _ (P.AU _)
  have hw : IsOpen W := P.regA _ (P.AW _)
  have hf' : F.star ∈ U := by
    change (F.e P.i0).val F.star ≠ 0
    rw [F.ev, div_self (F.star_ne _)]
    exact one_ne_zero
  have hh' : H.star ∈ W := by
    change (H.e P.j0).val H.star ≠ 0
    rw [H.ev, div_self (H.star_ne _)]
    exact one_ne_zero
  obtain ⟨z,hz,hz'⟩ := (ho.inter hu).dense ⟨F.star,hfs,hf'⟩ |>.exists_mem_open hw ⟨H.star,hh'⟩
  let : TopologicalSpace P.G := P.gt
  let : IrreducibleSpace P.G := P.gi
  obtain ⟨Y',T',g,hy,ht⟩ := hg.move_open P.A P.B (fun i => P.AU _) (fun i => P.AW _)
    (fun i => P.BU _) (fun i => P.BW _) P.regA P.regB P.cont P.dom
    (fun _ => (O ∩ U) ∩ W) (fun _ _ => O ∩ W)
    (fun _ => ⟨(ho.inter hu).inter hw,z,hz,hz'⟩)
    (fun _ _ => ⟨ho.inter hw,H.star,hhs,hh'⟩)
  refine ⟨D,hr,⟨F,H,Y',T',g,fun i => (hy i).1.2,fun i => (hy i).2,
    fun j t => (ht j t).2⟩,?_⟩
  intro x hx
  cases hx with
  | ux i => exact hf i
  | us => exact hfs
  | wx j => exact hh j
  | ws => exact hhs
  | node j => exact (hy j).1.1
  | graph j t => exact (ht j t).1

/-- Choose the pivot pattern once and for all, before choosing powers or opens. -/
theorem uniform_plan : ∃ D : AdjacentPlan a b (q+1) R, P.Rank D ∧ P.Meets D := by
  let _ := finite_plans a b (q+1) R
  obtain ⟨D,h⟩ := uniform_open_choice
    (fun D : AdjacentPlan a b (q+1) R => fun O => P.Rank D ∧ ∃ z, P.family D z ⊆ O)
    (fun _ _ _ sub ⟨hr,z,hz⟩ => ⟨hr,z,hz.trans sub⟩) (P.local_plan R)
  exact ⟨D,(h univ isOpen_univ univ_nonempty).1,fun O ho hn => (h O ho hn).2⟩

end
end MSPN.PairData

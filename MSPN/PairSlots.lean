import MSPN.PairData
import MSPN.OpenPopulation
import MSPN.TensorEvaluation

/-!
# Turning the two framed systems into the labels of one graph sample

The determinant grids use the original systems. Their ratios give the
coordinates of the normalized bases, rescaled separately at each node
and endpoint. All selections stay in the configuration's population.
-/

namespace MSPN.PairData
open Set AdjacentPlan
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a b q R : ℕ}
  (P : PairData K a b q) (D : AdjacentPlan a b (q+1) R)

/-- The two kinds of interpolation labels and the graph labels each use
the frame of the appropriate system, with its chosen coordinate as divisor. -/
def packed (j : Fin D.J) : Σ side : Bool, (P.systems side).Slot (P.Row D) :=
  match D.index.symm j with
  | .inl (.inl (i,k)) =>
    ⟨false,Frame.slot (fun z : P.Row D => z.left) (fun z => z.Y i) k P.i0⟩
  | .inl (.inr (i,k)) =>
    ⟨true,Frame.slot (fun z : P.Row D => z.right) (fun z => z.Y i) k P.j0⟩
  | .inr (j,side,k) =>
    ⟨true,Frame.slot (fun z : P.Row D => z.right)
      (fun z => endpoint (z.T j) side) k P.j0⟩

theorem packed_values (z : P.Row D) :
    (fun j => (P.packed D j).2.value z) =
      D.scaled z.left.e z.right.e z.Y z.T
        (fun i => ((z.left.e P.i0).val (z.Y i))⁻¹)
        (fun i => ((z.right.e P.j0).val (z.Y i))⁻¹)
        (fun j side => ((z.right.e P.j0).val (endpoint (z.T j) side))⁻¹) := by
  funext j
  unfold packed scaled
  generalize D.index.symm j = l
  rcases l with ((⟨i,k⟩|⟨i,k⟩)|⟨i,side,k⟩)
  · exact Frame.value_eq (fun z : P.Row D => z.left) (fun z => z.Y i) k P.i0 z
  · exact Frame.value_eq (fun z : P.Row D => z.right) (fun z => z.Y i) k P.j0 z
  · exact Frame.value_eq (fun z : P.Row D => z.right)
      (fun z => endpoint (z.T i) side) k P.j0 z

theorem samples (z : P.Row D) :
    Nonempty (D.pattern.Sample (fun j => (P.packed D j).2.value z) P.G P.V) := by
  rw [P.packed_values D z]
  exact ⟨z.good.scaled_sample _ _ _ P.hU P.hV P.hL P.dimV
    (fun i => inv_ne_zero (z.nzU i)) (fun i => inv_ne_zero (z.nzW i))
    (fun j side => inv_ne_zero (z.nzG j side))⟩

theorem packed_denom_ne (j : Fin D.J) (z : P.Row D) : (P.packed D j).2.denom z ≠ 0 := by
  unfold packed
  generalize D.index.symm j = l
  rcases l with ((⟨i,k⟩|⟨i,k⟩)|⟨i,side,k⟩)
  · exact Frame.denom_ne (fun z : P.Row D => z.left) (fun z => z.Y i) k P.i0 z (z.nzU i)
  · exact Frame.denom_ne (fun z : P.Row D => z.right) (fun z => z.Y i) k P.j0 z (z.nzW i)
  · exact Frame.denom_ne (fun z : P.Row D => z.right)
      (fun z => endpoint (z.T i) side) k P.j0 z (z.nzG i side)

theorem packed_mem (j : Fin D.J) :
    ∀ i z, (P.packed D j).2.point i z ∈ P.family D z := by
  unfold packed
  generalize D.index.symm j = l
  rcases l with ((⟨i,k⟩|⟨i,k⟩)|⟨i,side,k⟩)
  · rintro (l|(_|_)) z <;> change P.InRow D z _
    · exact InRow.ux l
    · exact InRow.node i
    · exact InRow.us
  · rintro (l|(_|_)) z <;> change P.InRow D z _
    · exact InRow.wx l
    · exact InRow.node i
    · exact InRow.ws
  · rintro (l|(_|_)) z <;> change P.InRow D z _
    · exact InRow.wx l
    · exact InRow.graph i side
    · exact InRow.ws

theorem usable {N d dK : ℕ} {s : ∀ i, Large N d dK i}
    (P : PairData (LimitField s) a b q) (D : AdjacentPlan a b (q+1) R)
    (h : P.Meets D) (j : Fin D.J) :
    let _ := populationTopology (P.family D)
    Usable Set.univ Set.univ (P.packed D j).2 := by
  let _ := populationTopology (P.family D)
  obtain ⟨z,_⟩ := h univ isOpen_univ univ_nonempty
  exact ⟨fun i => population_continuous (P.family D) _ (P.packed_mem D j i),
    fun i => population_dense (P.family D) h _ (P.packed_mem D j i),
    fun _ _ _ => Set.mem_univ _,
    univ,isOpen_univ,⟨z,Set.mem_univ z⟩,fun r _ _ => P.packed_denom_ne D j r⟩

end
end MSPN.PairData

import MSPN.DenseLift
import MSPN.RawLift
import MSPN.AmbientCoordinates
import MSPN.DirectSample
import MSPN.PivotFrame

namespace MSPN
open Projectivization
open scoped Classical
noncomputable section
variable {N d D q R : ℕ} {s : ∀ i, Large N d D i} {C : Core s}

structure InitialGraph (C : Core s) where
  F : EmbeddedGraph s
  q : ℕ
  e : Fin F.P.h ≃ Fin (q+1)
  L : RawLift C q F.P.R
  B : Module.Basis (Fin (q+1)) (LimitField s) F.V
  display : DenseDisplays F B L
  pos : 1 ≤ F.P.R
  degree : d^C.period ≤ F.P.R

/-- A concrete sample from the graph in ambient coordinates. It uses
the constant small system. It makes no assertion about products. -/
theorem RawLift.initial (L : RawLift C q R) (hR : 1 ≤ R) (hd : d^C.period ≤ R) :
    ∃ U : InitialGraph C, U.q = q ∧ U.F.P.R = R ∧
      ∃ x, Nonempty (U.F.P.Sample x U.F.G U.F.V) := by
  obtain ⟨A,hA,G,V,B,hV,hx,hy,hr,hg⟩ := L.coordinates
  obtain ⟨u,v,word,T,hk,hdet⟩ := exists_pivot_words B G R
  let P := GraphPattern.direct word
  let F : EmbeddedGraph s := ⟨_,P,A,G,V,B,GraphPattern.direct_complete word,hk⟩
  have display : Displays F B L := ⟨hx,hy,hr,hg⟩
  refine ⟨⟨F,q,Equiv.refl _,L,B,display.dense,hR,hd⟩,rfl,rfl,GraphPattern.directLabels T B,?_⟩
  exact GraphPattern.direct_sample word T B hV hdet

theorem Core.sampled (C : Core s) :
    ∃ U : InitialGraph C, ∃ x, Nonempty (U.F.P.Sample x U.F.G U.F.V) := by
  let R := max C.deg (d^C.period)
  obtain ⟨L,_⟩ := C.rawLift (R := R) (le_max_left _ _)
  obtain ⟨U,_,_,hs⟩ := L.initial (C.pos.trans_le (le_max_left _ _)) (le_max_right _ _)
  exact ⟨U,hs⟩

theorem Core.initial (C : Core s) : Nonempty (InitialGraph C) :=
  ⟨C.sampled.choose⟩

end
end MSPN

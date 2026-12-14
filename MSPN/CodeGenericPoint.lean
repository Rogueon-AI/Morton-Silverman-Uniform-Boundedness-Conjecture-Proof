import MSPN.GenericClosure
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! # The code point factors through the ordinary generic point -/
namespace MSPN
open CategoryTheory AlgebraicGeometry
noncomputable section

theorem CodeBase.generic_factor {K ι : Type} [Field K] [CharZero K]
    {v : ι → K} (B : CodeBase v) :
    ∃ j : Sp K ⟶ Sp B.B.Fn, j ≫ B.B.ptFn.hom = B.G.w.hom :=
  ⟨Sp.map (B.G.w.evalFn B.G.hw),congrArg Scheme.pt.hom (B.G.w.map_evalFn B.G.hw)⟩

theorem flat_ptFn (X : Scheme.{0}) [IsIntegral X] : Flat X.ptFn.hom :=
  inferInstanceAs (Flat (X.fromSpecStalk (genericPoint X)))

theorem mono_ptFn (X : Scheme.{0}) [IsIntegral X] : Mono X.ptFn.hom :=
  inferInstanceAs (Mono (X.fromSpecStalk (genericPoint X)))

end
end MSPN

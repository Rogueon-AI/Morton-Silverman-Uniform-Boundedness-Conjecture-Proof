import MSPN.SectionIntersection
import MSPN.DistinguishedFiber
import MSPN.BaseRestriction

/-!
# Restricting sections defined over the original field

The intersection, pulled-back cut, open fiber, arrows of the flag, and
last sheaf comparison are constructed here. The list of rational
sections is fixed before making any square selection.
-/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf trivialization eval)
open scoped Classical RingSh.Realization
noncomputable section

open BaseSections
variable {X Y : Scheme.{0}} {K : Type} [Field K] {b : ℕ}

/-- The input consists of base sections, local regularity on the
total space, and generation of the maximal ideal at one closed point. -/
structure BaseCut (Y : Scheme.{0}) (A : Y.Line) (b : ℕ) where
  B : Scheme.{0}
  [noeth : AlgebraicGeometry.IsNoetherian B]
  p : Y ⟶ B
  D : B.Line
  pull : p.lineMap D = A
  s : ℕ → B.Raw
  sections : ∀ k, D.Reg (s k)
  y : B
  closed : IsClosed ({y} : Set B)
  full : cutIdeal (X := B) s b y = IsLocalRing.maximalIdeal (O y)
  regular : RegularCuts (X := Y) (fun k => p.rawMap (s k)) b

attribute [instance] BaseCut.noeth

namespace BaseCut
variable {A : Y.Line} (C : BaseCut Y A b)

def baseIdeal := intersection C.sections b
def ideal := C.baseIdeal.comap C.p
abbrev Z := C.ideal.subscheme
abbrev i : C.Z ⟶ Y := C.ideal.subschemeι

theorem clopen : IsClopen ((C.i ≫ C.p) ⁻¹' {C.y}) :=
  fiber_clopen C.p C.baseIdeal C.y C.closed
    ((intersection_stalk C.sections b C.y).trans C.full)

def U : C.Z.Opens := ⟨_,C.clopen.2⟩

theorem mem_U (z : C.Z) : z ∈ C.U ↔ C.p (C.i z) = C.y := Iff.rfl

def lifted (k : ℕ) : Y.Raw := C.p.rawMap (C.s k)
theorem reg (k : ℕ) : A.Reg (C.lifted k) := by
  exact (congrArg (fun L : Y.Line => L.Reg (C.lifted k)) C.pull).mp ((C.sections k).pull C.p)

variable (F : Y.Line)
abbrev target := sheaf (C.i.lineMap (twistBy F A b 0))
abbrev vs (q : Y ⟶ sp K) := sectionsOver C.i (C.target F) C.U q

def restrict (w : Γ(sheaf (twistBy F A b 0),⊤)) : Γ(C.target F,C.U) :=
  (C.target F).presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op
    ((closedMap C.i _).app ⊤ w)

theorem eval_restrict (w : Γ(sheaf (twistBy F A b 0),⊤)) (z : C.Z) (hz : z ∈ C.U) :
    eval _ (C.restrict F w) z hz = C.i.stalkMap z (eval _ w (C.i z) trivial) := by
  exact (congrArg (trivialization (C.i.lineMap (twistBy F A b 0)) z)
    ((C.target F).presheaf.germ_res_apply (homOfLE (le_top : C.U ≤ ⊤)) z hz
      ((closedMap C.i (twistBy F A b 0)).app ⊤ w))).trans
      (closedMap_eval C.i _ ⊤ w z trivial)

variable {k α ι : Type} [Field k] {f : sp K ⟶ sp k}
    {p : X ⟶ sp k} {q : Y ⟶ sp K} {g : Y ⟶ X} {M : X.Modules}
    [CompactSpace X] [IsAffineHom (CategoryTheory.Limits.pullback.diagonal (CategoryTheory.Limits.terminal.from X))]

theorem restrictionData (bc : IsPullback g q p f) (hM : IsLine M)
    (hv : ∀ j : ℕ, 0 < j → j ≤ b → Subsingleton (H (sheaf (twistBy F A b j)) j))
    (e₀ : pb g M ≅ sheaf (twistBy F A b 0)) (v : α → Γ(M,⊤)) :
    letI := globals p M
    letI := C.vs F q
    Submodule.span k (Set.range v) = ⊤ →
    ∀ π : Γ(C.target F,C.U) ≃ₗ[K] (ι → K),
      RestrictionData (fun j => π (C.restrict F (rational e₀ v j))) := by
  intro hs π
  let T := lineCuts F A b C.lifted C.reg
  let S := T.flag (b := b) C.regular
  obtain ⟨e,he⟩ := cut_last F b C.reg C.regular C.ideal (intersection_pull C.p C.sections b)
  have h := RestrictionData.ofBaseChange bc hM S hv e₀ C.i (C.target F) e C.U C.clopen.1 v hs π
  have hw (w : Γ(sheaf (twistBy F A b 0),⊤)) :
      finalRestriction C.i (C.target F) C.U e ((S.restriction b).app ⊤ w) =
        C.restrict F w := by
    apply congrArg (fun z : Γ(C.target F,⊤) =>
      (C.target F).presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op z)
    exact congrArg (fun u : sheaf (twistBy F A b 0) ⟶
        (Scheme.Modules.pushforward C.i).obj (C.target F) => u.app ⊤ w) he
  exact (congrArg RestrictionData (funext fun j => congrArg π (hw (rational e₀ v j)))).mp h

end BaseCut
end
end MSPN.SheafCuts

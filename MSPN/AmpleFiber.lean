import MSPN.AmpleCuts
import MSPN.FiberSquare
import MSPN.AdjointVanishing

/-!
# Extending from a prescribed fiber

The ample exponent is chosen on the base, uniformly for all total
spaces flat along this fiber. The construction retains the morphism
and the point in the cartesian square identifying the resulting open.
-/
namespace MSPN.SheafCuts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {B X Y : Scheme.{0}} {A : Y.Line} {b Q : ℕ}

/-- Constants for a rational point, in the coordinates of its residue field. -/
def rationalScalars (p : B ⟶ Sp K) (x : B.pt K)
    (hx : (p.pt x).toRingHom = RingHom.id K) : Scalars x.support := by
  let t := ResidueField.lift x.evalOs
  refine ⟨p.spCoord.comp t,fun a z => (p.regAt_spCoord _ z).line,?_⟩
  intro a
  apply t.injective
  change x.eval (p.spCoord (t a)) = t a
  rw [Scheme.Hom.eval_spCoord,hx]
  rfl

theorem BaseCut.onto (C : BaseCut Y A b) (F : Y.Line)
    (hv : ∀ j : ℕ, 0 < j → j ≤ b → Subsingleton (H (sheaf (twistBy F A b j)) j)) :
    Function.Surjective (C.restrict F) := by
  let S := (lineCuts F A b C.lifted C.reg).flag (b := b) C.regular
  obtain ⟨e,he⟩ := cut_last F b C.reg C.regular C.ideal (intersection_pull C.p C.sections b)
  intro v
  obtain ⟨w,hw⟩ := S.clopen_surjective C.i (C.target F) C.U hv e C.clopen.1 v
  refine ⟨w,Eq.trans ?_ hw⟩
  apply congrArg (fun z : Γ(C.target F,⊤) =>
    (C.target F).presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op z)
  exact congrArg (fun u : sheaf (twistBy F A b 0) ⟶
    (Scheme.Modules.pushforward C.i).obj (C.target F) => u.app ⊤ w) he.symm

variable (y : B) [AlgebraicGeometry.IsNoetherian B] [IsRegularLocalRing (O y)]
    [Infinite (ResidueField (O y))]

/-- A property of the polarized base alone, before choosing the total space. -/
def CanCut (D : B.Line) (y : B) (b : ℕ) : Prop :=
  ∀ {Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Z] (p : Z ⟶ B),
    Through.flatOver p y → ∀ T : Z.Line, p.lineMap D = T →
    ∃ C : BaseCut Z T b, ∃ u : C.U.toScheme ⟶ Spec (B.residueField y),
      IsPullback (C.U.ι ≫ C.i) u p (B.fromSpecResidueField y)

theorem canCut_of_through {D : B.Line} (V : Through D y) (closed : IsClosed ({y} : Set B))
    (dim : finrank (ResidueField (O y)) (CotangentSpace (O y)) = b) :
    CanCut D y b := by
  intro Z _ p hflat T he
  obtain ⟨w,h,h'⟩ := V.until_full p (V.clear_of_flat p hflat dim.ge) b le_rfl
  have top : directions (V.downstairs w b) = ⊤ := h'.elim id fun r =>
    Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (dim.le.trans r))
  let C : BaseCut Z T b := ⟨B,p,D,he,V.s ∘ w,fun i => V.reg _,y,closed,
    directions_full (V.contained w b) top,h⟩
  exact ⟨C,C.cartesian⟩

theorem eventually_canCut {L : B.Line} (hL : L.IsAmple) (σ : Scalars y)
    (closed : IsClosed ({y} : Set B))
    (dim : finrank (ResidueField (O y)) (CotangentSpace (O y)) = b) :
    ∀ᶠ n : ℕ in atTop, (L^n).GloballyGenerated ∧ CanCut (L^n) y b := by
  have : IsNoetherianRing (B.Os y) := inferInstanceAs (IsNoetherianRing (O y))
  filter_upwards [hL.eventually_globallyGenerated,eventually_separates y hL closed,
    eventually_spans y hL] with n hn hs ht
  obtain ⟨V⟩ := through_of_span _ y σ hs ht
  exact ⟨hn,canCut_of_through y V closed dim⟩

end
end MSPN.SheafCuts

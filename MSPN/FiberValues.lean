import MSPN.FiberTensor

/-! # Transport of actual section values through field extension and the cut -/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf eval)
open SheafCuts BaseSections SectionHeight
open scoped Classical
noncomputable section

variable {K T : Type} [Field K] {X Y : Scheme.{0}} {b n : ℕ}
  {A : Y.Line} {S : LinearSystem T K}

def allSections (J : X.Line) : System X Γ(sheaf J,⊤) :=
  ⟨sheaf J,(Comparison.represents_sheaf J).line,frames J,id⟩

/-- Keep the comparison isomorphism and its action on germs together. -/
def Compatible (g : Y ⟶ X) (J : X.Line) (L : Y.Line)
    (e : pb g (sheaf J) ≅ sheaf L) : Prop :=
  ∀ (s : Γ(sheaf J,⊤)) (x : Y),
    eval L (rational e id s) x trivial = g.stalkMap x (eval J s (g x) trivial)

theorem exists_compatible (g : Y ⟶ X) (J : X.Line) (L : Y.Line)
    (h : g.lineMap J = L) :
    ∃ e : pb g (sheaf J) ≅ sheaf L, Compatible g J L e := by
  subst L
  obtain ⟨e,he⟩ := lineMeaning.pullback g J
  exact ⟨e,fun s x => he ⊤ s x trivial⟩

variable {C : BaseCut Y A b} {F : Y.Line} {J : X.Line}
    {g : Y ⟶ X} {q : Y ⟶ sp K}
    {e : pb g (sheaf J) ≅ sheaf (twistBy F A b 0)}

theorem value_on_cut (C : BaseCut Y A b) (h : Compatible g J (twistBy F A b 0) e)
    (w : sp K ⟶ C.Z) (hw : supp w ∈ C.U) (s : Γ(sheaf J,⊤)) :
    value (frames _) (C.restrict F (rational e id s)) w hw =
      value (frames J) s ((w ≫ C.i) ≫ g) trivial := by
  have eq := C.eval_restrict F (rational e id s) (supp w) hw
  rw [h s] at eq
  refine (congrArg (fun a : C.Z.Os (supp w) => Scheme.stalkClosedPointTo w a) eq).trans ?_
  unfold value
  rw [Scheme.stalkClosedPointTo_comp (w ≫ C.i) g,Scheme.stalkClosedPointTo_comp w C.i]
  rfl

/-- The fiber evaluation may have an arbitrary common nonzero scaling
at each tuple. It must apply to all sections in the fiber space. -/
def AtFiber (E : FiberModel q C F S n) (z : Fin n → T) (w : sp K ⟶ C.Z) : Prop :=
  ∃ (hw : supp w ∈ C.U) (a : K), a ≠ 0 ∧
    ∀ t : Γ(C.target F,C.U), value (frames _) t w hw = a * E.ev t z

theorem AtFiber.realizes {E : FiberModel q C F S n} {z : Fin n → T} {w : sp K ⟶ C.Z}
    (hv : AtFiber E z w) (he : Compatible g J (twistBy F A b 0) e) :
    (allSections J).Realizes ((w ≫ C.i) ≫ g)
      (fun s => E.ev (C.restrict F (rational e id s)) z) := by
  obtain ⟨hw,a,ha,hh⟩ := hv
  refine ⟨a,ha,funext fun s => ?_⟩
  exact (value_on_cut C he w hw s).symm.trans (hh _)

theorem product_ne_zero (S : LinearSystem T K) {α : Type}
    {r : α → S.Axis n → K} (hr : RestrictionData r)
    (z : Fin n → T) (hn : ∀ i, S.v (z i) ≠ 0) : S.expanded r z ≠ 0 := by
  obtain ⟨f,hf⟩ := hr.select
  rw [Subsingleton.elim (fun i j : S.Axis n => Classical.propDecidable (i = j))
    (inferInstance : DecidableEq (S.Axis n))] at hf
  let B := Matrix.of (fun i => r (f i))
  let x : S.Axis n → K := fun j => ∏ i, S.v (z i) (j i)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hf))
  intro h
  have hx : x = 0 := hinj ((show B.mulVec x = 0 from funext fun i =>
    congrFun h (f i)).trans (Matrix.mulVec_zero B).symm)
  choose j hj using fun i => Function.ne_iff.mp (hn i)
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hj i)) (congrFun hx j)

end
end MSPN

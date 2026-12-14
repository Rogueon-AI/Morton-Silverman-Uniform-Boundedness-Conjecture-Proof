import MSPN.SectionTransfer

/-!
# Incidence at the generic point suffices

Each linear system and the effective correction need only be tested over
the ultrafield. The chart and its specialization transfer the evaluations
and the common support to the coefficient fields.
-/
namespace MSPN
open Filter AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

namespace AffineModel

variable {I α : Type} [Finite α] {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter I} {Y : TotalSpace} {y : Y.X} {b n q Q j : ℕ}
    (M : AffineModel u F y) (S : SectionHeight.Decomposition Y n b q Q j α)

private theorem support_eq {i : I} (s : M.A →ₐ[ℚ] F i) (φ : F i →ₐ[ℚ] AlgebraicClosure ℚ) :
    supp (M.specialized i s).hom = supp (spMap (φ.toRingHom.comp s.toRingHom) ≫ M.j) := by
  have eq : spMap (φ.toRingHom.comp s.toRingHom) =
      spMap φ.toRingHom ≫ spMap s.toRingHom := by
    unfold spMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [eq,Category.assoc]
  exact congrArg (spMap s.toRingHom ≫ M.j) (Subsingleton.elim _ _)

/-- One system of section identities at the generic point supplies
the identities simultaneously in all factors, including when n is zero. -/
theorem transfer_decomposition (z : ∀ i, MSPN.Pt (F i) b)
    (p g : Fin n → ∀ i, MSPN.Pt (F i) q) (w : ∀ i, α → F i)
    (h : S.Realizes M.generic.hom (upoint u z) (fun i => upoint u (p i))
      (fun i => upoint u (g i)) (uvec u w))
    (x : I → AlgPt Y.π) (hx : M.Realizes x) :
    ∀ᶠ i in u, ∃ r : sp (F i) ⟶ Y.X, supp r = supp (x i).val ∧
      S.Realizes r (z i) (fun k => p k i) (fun k => g k i) (w i) := by
  obtain ⟨v,hv,he⟩ := hx
  have hp := eventually_all.mpr fun k =>
    M.transfer_projective v hv (S.P k) (p k) (h.original k)
  have hg := eventually_all.mpr fun k =>
    M.transfer_projective v hv (S.G k) (g k) (h.image k)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h.nonzero
  filter_upwards [he,M.transfer_projective v hv S.base z h.base,hp,hg,
    M.transfer_system v hv S.J w h.adjoint,Ultrafield.mk_ne_zero.mp hk,
    M.transfer_generates v hv S.line S.effective h.outside] with i hi hb hp hg hw hn hd
  obtain ⟨s,φ,hs,hx⟩ := hi
  exact ⟨(M.specialized i s).hom, hx.symm ▸ M.support_eq s φ,
    hb s hs,fun k => hp k s hs,fun k => hg k s hs,hw s hs,
    Function.ne_iff.mpr ⟨k,hn⟩,hd s hs⟩

end AffineModel

variable {N d D k n m : ℕ} {s : ∀ i, Large N d D i}
  {C : Core s} {c : Fin k → LimitField s} {L : Normalized C c}
  {a : Costs} {Y : TotalSpace}

private theorem code_family {b : ℕ} (e : Fin (b+1) ≃ Fin k) (hc : c ∘ e ≠ 0) :
    ∃ z : ∀ i, MSPN.Pt (s i).K b,
      upoint limitFilter z = Projectivization.mk _ _ hc ∧
      ∀ᶠ i in limitFilter, ∃ hz : codeAt c i ∘ e ≠ 0, z i = Projectivization.mk _ _ hz := by
  let f := fun i => codeAt c i ∘ e
  have hf : uvec limitFilter f = c ∘ e := funext fun j => Ultrafield.mk_rep _
  have hn : uvec limitFilter f ≠ 0 := hf.trans_ne hc
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let z := fun i => if h : f i ≠ 0 then Projectivization.mk (s i).K _ h
    else Projectivization.mk (s i).K (fun _ : Fin (b+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)
  have hz : ∀ᶠ i in limitFilter, ∃ h : f i ≠ 0, z i = Projectivization.mk _ _ h := by
    filter_upwards [Ultrafield.mk_ne_zero.mp hj] with i hi
    have h : f i ≠ 0 := Function.ne_iff.mpr ⟨j,hi⟩
    exact ⟨h,by simp [z,h]⟩
  exact ⟨z,(upoint_of_lifts limitFilter hn hz).trans
    ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,(one_smul _ _).trans hf.symm⟩),hz⟩
def IncidentFamily (L : Normalized C c) (a : Costs) (n m : ℕ) (Y : TotalSpace)
    (y : Y.X) {α : Type} [Finite α] (w : α → LimitField s) : Prop :=
  ∃ (t : MarkedTuple L n m) (b : ℕ) (e : Fin (b+1) ≃ Fin k) (hc : c ∘ e ≠ 0)
      (M : AffineModel limitFilter (fun i => (s i).K) y),
    PointField.Birational
      (joined (Projectivization.mk _ (c ∘ e) hc)
        (fun j => upoint limitFilter (t.original j))) (fun j => M.r (M.a j)) ∧
    ∃ (Q j : ℕ) (S : SectionHeight.Decomposition Y n b L.q Q j α),
      (Q : ℝ) = (↑(d ^ C.period : ℕ) : ℝ)^m ∧ 0 < Q ∧
      (S.rA : ℝ) ≤ a.base ∧ (S.rK : ℝ) ≤ Q * a.base ∧ (j : ℝ) ≤ a.adj ∧
      S.Realizes (spMap M.r.toRingHom ≫ M.j) (Projectivization.mk _ _ hc)
        (fun j => upoint limitFilter (t.original j))
        (fun j => upoint limitFilter (t.image j)) w

theorem IncidentFamily.evaluatedFamily {α : Type} [Finite α] {w : α → LimitField s} {y : Y.X}
    (h : IncidentFamily L a n m Y y w) : EvaluatedFamily L a n m Y y w := by
  obtain ⟨t,b,e,hc,M,hbir,Q,j,S,hQ,hpos,ha,hk,hj,hr⟩ := h
  refine ⟨t,b,e,hc,M,hbir,Q,j,S,hQ,hpos,ha,hk,hj,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := code_family e hc
  let f := fun i k => Ultrafield.rep (w k) i
  have hf : uvec limitFilter f = w := funext fun k => Ultrafield.mk_rep _
  have ht := M.transfer_decomposition S z t.original t.image f (by rw [hz,hf]; exact hr) x hx
  filter_upwards [ht,he] with i hi hei
  obtain ⟨r,hs,heq⟩ := hi
  obtain ⟨hn,hn'⟩ := hei
  exact ⟨r,hn,hs,hn' ▸ heq⟩

theorem IncidentFamily.onFamily {α : Type} [Finite α] {w : α → LimitField s} {y : Y.X}
    (h : IncidentFamily L a n m Y y w) : OnFamily L a n m Y y w :=
  h.evaluatedFamily.onFamily

end
end MSPN

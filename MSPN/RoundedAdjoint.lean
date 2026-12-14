import MSPN.Rounding

/-! # Construct the effective correction sheaf and the adjunction isomorphism -/
namespace MSPN
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence SectionHeight
open scoped Classical
noncomputable section

variable {X : Scheme.{0}} {n b q Q j : ℕ} {α : Type}

theorem represents_append {L : X.Line} {M : X.Modules}
    {f : Fin n → X.Line} {F : Fin n → X.Modules}
    (h : Represents L M) (hf : ∀ i, Represents (f i) (F i)) :
    Represents (L * ∏ i, f i) (appendLines M F) := by
  induction n generalizing M L with
  | zero => simpa [appendLines] using h
  | succ n ih =>
    rw [Fin.prod_univ_succ,← mul_assoc,appendLines]
    exact ih (h.mul (hf 0)) (fun i => hf i.succ)

namespace BoundaryPresentation
variable {Y : TotalSpace} (B : BoundaryPresentation Y.X Q)

/-- The two pre-rounding identities suffice. The second compares the fixed
twist and full boundary with a power of the code hyperplane. -/
theorem decompose (hQ : 0 < Q) (j : ℕ)
    (base : System Y.X (Fin (b+1)))
    (P G : Fin n → System Y.X (Fin (q+1))) (J : System Y.X α)
    (hg : base.Generated) (hp : ∀ i, (P i).Generated) (hi : ∀ i, (G i).Generated)
    (K H : Y.X.Line) (A I : Fin n → Y.X.Line)
    (hK : Represents K (logCanonicalBundle Y.π Y.boundary))
    (hH : Represents H base.L)
    (hA : ∀ i, Represents (A i) (P i).L) (hI : ∀ i, Represents (I i) (G i).L)
    (hbig : Represents (H * ∏ i, A i) Y.A)
    (hJ : Represents (B.rounded K) J.L)
    (power : (B.original ^ Q * B.F).Isomorphic (∏ i, I i ^ j))
    (twist : (B.twist * B.E * B.baseDiv).Isomorphic (H ^ B.r)) :
    ∃ S : Decomposition Y n b q Q j α,
      S.base = base ∧ S.P = P ∧ S.G = G ∧ S.J = J ∧ S.rA = 1 ∧ S.rK = Q * B.r ∧
        ∀ x, B.outside x → Generates S.D S.effective x trivial := by
  have hh : Represents H (tensorPow base.L 1) := by simpa using hH.pow 1
  obtain ⟨e₁⟩ := hbig
  obtain ⟨e₂⟩ := represents_append hh hA
  have hd := represents_sheaf B.correction
  obtain ⟨s,hs⟩ := lift_global (Iso.refl _) B.reg
  obtain ⟨a₁⟩ := ((hJ.pow Q).mul hd).congr (B.adjoint hQ K H _ power twist)
  obtain ⟨a₂⟩ := represents_append ((hK.pow Q).mul (hH.pow (Q * B.r)))
    (fun i => (hI i).pow j)
  refine ⟨⟨base,P,G,J,hg,hp,hi,_,hd.line,s,1,Q * B.r,e₁ ≪≫ e₂.symm,a₁ ≪≫ a₂.symm⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro x hx
  apply (raw_generates (Iso.refl _) s x trivial).mpr
  rw [hs]
  exact B.generates hx

end BoundaryPresentation
end
end MSPN

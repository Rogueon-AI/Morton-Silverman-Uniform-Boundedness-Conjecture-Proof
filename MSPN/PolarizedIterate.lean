import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-! # Iterating a polarized endomorphism and its intertwining maps -/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
noncomputable section

variable {X Y : Scheme.{0}}

def morIter (g : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n+1 => morIter g n ≫ g

theorem morIter_polar (g : X ⟶ X) {L : X.Line} {Q : ℕ}
    (h : (L^Q).Isomorphic (g.lineMap L)) (m : ℕ) :
    (L^(Q^m)).Isomorphic ((morIter g m).lineMap L) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_one,morIter,Scheme.Hom.id_lineMap,MonoidHom.id_apply]
  | succ m ih =>
    rw [pow_succ Q m,pow_mul,morIter,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
    have h' := h.pull (morIter g m)
    rw [map_pow] at h'
    exact (ih.pow Q).trans h'

theorem morIter_comm {f : X ⟶ X} {g : Y ⟶ Y} {i : X ⟶ Y}
    (h : i ≫ g = f ≫ i) (m : ℕ) :
    i ≫ morIter g m = morIter f m ≫ i := by
  induction m with
  | zero => rw [morIter,morIter,Category.comp_id,Category.id_comp]
  | succ m ih =>
    rw [morIter,morIter,← Category.assoc,ih,Category.assoc,h,Category.assoc]

end
end MSPN

import MSPN.TupleMap
import MSPN.TupleBiratMono

/-!
# Generic joint separation gives birationality of the tuple map

The proof of cancellation is stalkwise. At a chosen stalk, fix one unit
coordinate in every factor on one side. Varying one coordinate recovers
the cross identities in that factor. The argument works over arbitrary
test schemes, including nonreduced schemes.
-/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

namespace TupleBirat
variable {ι : Type} [Fintype ι] {α : ι → Type} {M : Type} [CommMonoid M]

theorem prod_update (F : ∀ i, α i → M) (z : ∀ i, α i) (i : ι) (r : α i) :
    (∏ j, F j (Function.update z i r j)) =
      F i r * ∏ j ∈ Finset.univ.erase i, F j (z j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  exact congrArg (F i r * ·) (Finset.prod_congr rfl fun j hj =>
    congrArg (F j) (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _))

theorem cross_of_products (F G : ∀ i, α i → M) (u : M)
    (h : ∀ z : ∀ i, α i, u * ∏ j, F j (z j) = ∏ j, G j (z j))
    (hg : ∀ i, ∃ x, IsUnit (G i x)) (i : ι) (r s : α i) :
    F i r * G i s = F i s * G i r := by
  choose z hz using hg
  have hk (t : α i) := h (Function.update z i t)
  simp only [prod_update] at hk
  have hu : IsUnit (∏ j ∈ Finset.univ.erase i, G j (z j)) :=
    IsUnit.prod_iff.mpr fun j _ => hz j
  apply hu.mul_left_inj.mp
  rw [mul_assoc,mul_assoc (F i s),← hk s,← hk r]
  ac_rfl

end TupleBirat

variable {X : Scheme.{0}} {a n q : ℕ} (π : X ⟶ Sp ℚ)
  (b : X ⟶ PSpace (Fin (a+1))) (p : Fin n → (X ⟶ PSpace (Fin (q+1))))

theorem tupleEntry_eq {π' : X ⟶ Sp ℚ}
    {b' : X ⟶ PSpace (Fin (a+1))} {p' : Fin n → (X ⟶ PSpace (Fin (q+1)))}
    (he : tupleMap π b p = tupleMap π' b' p') (i : Option (Fin n)) :
    tupleEntry b p i = tupleEntry b' p' i := by
  have hs := congrArg (fun f => f ≫ prod.snd) he
  simp only [tupleMap,prod.lift_snd] at hs
  obtain ⟨u,hu⟩ := ((tuple_generates b p).hasCoords.eq_iff
    (tuple_generates b' p').hasCoords).mp hs
  apply ((PSpace.hasCoords_pull_X _).eq_iff_cross (PSpace.hasCoords_pull_X _)).mpr
  intro r s
  funext x
  refine TupleBirat.cross_of_products
    (fun j k => (tupleEntry b p j).rawMap (PSpace.X k) x)
    (fun j k => (tupleEntry b' p' j).rawMap (PSpace.X k) x)
    (u.val x) ?_ (fun j => (PSpace.hasCoords_pull_X (tupleEntry b' p' j)).exists_isUnit x)
    i r s
  intro z
  have h := congrFun (hu z) x
  simp only [tupleCoords,Pi.mul_apply,Finset.prod_apply] at h
  exact h

theorem mono_tupleMap (H : ∀ {W : Scheme.{0}} (u v : W ⟶ X),
    u ≫ b = v ≫ b → (∀ i, u ≫ p i = v ≫ p i) → u = v) :
    Mono (tupleMap π b p) := by
  constructor
  intro W u v h
  rw [← tupleMap_comp,← tupleMap_comp] at h
  have hh := tupleEntry_eq _ _ _ h
  exact H u v (hh none) (fun i => hh (some i))

/-- A single nonempty open suffices for joint monicity. -/
theorem birat_tupleMap [IsIntegral X] [IsProper π] (V : X.Opens)
    (hv : (V : Set X).Nonempty)
    (H : ∀ {W : Scheme.{0}} (u v : W ⟶ V.toScheme),
      u ≫ V.ι ≫ b = v ≫ V.ι ≫ b → (∀ i, u ≫ V.ι ≫ p i = v ≫ V.ι ≫ p i) → u = v) :
    Birat (tupleMap π b p).toImage := by
  have : IsProper (tupleMap π b p ≫ prod.fst) := by
    rw [tupleMap,prod.lift_fst]
    infer_instance
  have := IsProper.of_comp (tupleMap π b p) prod.fst
  have : Mono (V.ι ≫ tupleMap π b p) := by
    rw [← tupleMap_comp]
    exact mono_tupleMap _ _ _ H
  exact TupleBirat.birat_image _ V hv

end
end MSPN

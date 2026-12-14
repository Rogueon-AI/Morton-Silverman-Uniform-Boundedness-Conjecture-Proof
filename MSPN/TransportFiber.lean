import MSPN.ProductEvaluation
import MSPN.FixedBase

/-! # Transport from the geometric product to the selected open fiber -/
namespace MSPN.FactorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open SheafCuts
open scoped Classical
noncomputable section

variable {Y Z W B : Scheme.{0}} {T K : Type} [Field K] {S : LinearSystem T K}
  {F : Factor S} {b n : ℕ}

def transport (P : FactorProduct F Z n) (e : W ≅ Z) : FactorProduct F W n where
  p i := e.hom ≫ P.p i
  w z := e.inv.pt (P.w z)
  hit z i := by
    rw [← Scheme.pt.pt_comp, Iso.inv_hom_id_assoc,P.hit]
  d z i := P.d z i ≫ e.inv
  right z i := by simp [P.right]
  fixed z i j hj x := by
    change ((P.d z i ≫ e.inv) ≫ e.hom ≫ P.p j) x = _
    rw [Category.assoc,Iso.inv_hom_id_assoc]
    exact P.fixed z i j hj x
  update z i t := by rw [Scheme.pt.pt_comp,P.update]

theorem external_transport (P : FactorProduct F Z n) (e : W ≅ Z) :
    (P.transport e).external = e.hom.lineMap P.external := by
  simp only [external,transport,map_prod,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]

theorem dense_transport (P : FactorProduct F Z n) (e : W ≅ Z)
    (dense : DenseRange fun z => (P.w z).support) :
    DenseRange fun z => ((P.transport e).w z).support := by
  intro x
  have h : e.inv (e.hom x) ∈ closure (e.inv '' Set.range (fun j => (P.w j).support)) :=
    image_closure_subset_closure_image e.inv.continuous ⟨e.hom x,dense _,rfl⟩
  have he : e.inv (e.hom x) = x := congrArg (fun f : W ⟶ W => f x) e.hom_inv_id
  rw [he,← Set.range_comp] at h
  exact h

variable {A J : Y.Line} {y : B} {u : Y ⟶ B} {k : Z ⟶ Y} {t : Z ⟶ Spec (B.residueField y)}

theorem from_product [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsReduced Z]
    (q : Y ⟶ sp K) (C : BaseCut Y A b) (v : C.U.toScheme ⟶ Spec (B.residueField y))
    (square : IsPullback (C.U.ι ≫ C.i) v u (B.fromSpecResidueField y))
    (fiber : IsPullback k t u (B.fromSpecResidueField y))
    (P : FactorProduct F Z n) (iso : P.external.Isomorphic (k.lineMap (twistBy J A b 0)))
    (grid : ∃ x : Fin S.dim → T, (Matrix.of fun i j => S.v (x i) j).det ≠ 0)
    (rat : ∀ z, ((k ≫ q).pt (P.w z)).toRingHom = RingHom.id K)
    (dense : DenseRange fun z => (P.w z).support) :
    ∃ (E : FiberModel q C J S n) (w : (Fin n → T) → (sp K ⟶ C.Z)),
      ∀ z, AtFiber E z (w z) ∧ w z ≫ C.i = (P.w z).hom ≫ k := by
  let e := square.isoPullback ≪≫ fiber.isoPullback.symm
  have eh : e.hom ≫ k = C.U.ι ≫ C.i := by
    simp only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      fiber.isoPullback_inv_fst,square.isoPullback_hom_fst]
  have ei : e.inv ≫ C.U.ι ≫ C.i = k := by rw [← eh,Iso.inv_hom_id_assoc]
  have : AlgebraicGeometry.IsReduced C.U.toScheme := isReduced_of_isOpenImmersion e.hom
  have he : (P.transport e).external.Isomorphic (C.U.ι.lineMap (onCut C J)) := by
    rw [external_transport]
    have hi := iso.pull e.hom
    have h := congrArg (fun f : C.U.toScheme ⟶ Y => f.lineMap (twistBy J A b 0)) eh
    simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at h
    rw [h] at hi
    exact hi
  have hr (z : Fin n → T) :
      ((C.i ≫ q).pt (C.U.ι.pt ((P.transport e).w z))).toRingHom = RingHom.id K := by
    change ((C.i ≫ q).pt (C.U.ι.pt (e.inv.pt (P.w z)))).toRingHom = _
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,← Category.assoc C.U.ι,
      ← Category.assoc e.inv,ei]
    exact rat z
  obtain ⟨E,hE⟩ := model (J := J) q (P.transport e) he grid hr (P.dense_transport e dense)
  refine ⟨E,_,fun z => ⟨hE z,?_⟩⟩
  change (((P.w z).hom ≫ e.inv) ≫ C.U.ι) ≫ C.i = _
  rw [Category.assoc,Category.assoc,ei]

end
end MSPN.FactorProduct

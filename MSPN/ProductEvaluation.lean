import MSPN.FactorProduct
import MSPN.DenseValues
import MSPN.PointLinear

/-! # Construct the evaluation isomorphism, with the actual marked points -/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf eval)
open SheafCuts
open scoped Classical
noncomputable section

variable {Y X : Scheme.{0}} {T K : Type} [Field K] {S : LinearSystem T K} {b n : ℕ}

theorem PairData.grid {a c r : ℕ} (P : PairData K a c r) (side : Bool) :
    ∃ x : Fin (P.systems side).dim → P.X,
      (Matrix.of fun i j => (P.systems side).v (x i) j).det ≠ 0 := by
  cases side
  · obtain ⟨x,_,_,_,h,_⟩ := exists_good_anchors_on P.u dense_univ
      (fun s => P.regA _ (P.AU s))
    exact ⟨x,by rw [← Matrix.det_transpose]; exact h⟩
  · obtain ⟨x,_,_,_,h,_⟩ := exists_good_anchors_on P.w dense_univ
      (fun s => P.regA _ (P.AW s))
    exact ⟨x,by rw [← Matrix.det_transpose]; exact h⟩

theorem reduced_on_open (U : X.Opens) [AlgebraicGeometry.IsReduced U.toScheme]
    (x : X) (hx : x ∈ U) : IsReduced (X.Os x) := by
  let z : U.toScheme := ⟨x,hx⟩
  exact isReduced_of_injective (U.ι.stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap z)).injective

namespace FactorProduct
variable {A : Y.Line} {C : BaseCut Y A b} {J : Y.Line} {F : Factor S}

abbrev onCut (C : BaseCut Y A b) (J : Y.Line) :=
  C.i.lineMap (twistBy J A b 0)

theorem model [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsReduced C.U.toScheme]
    (q : Y ⟶ sp K) (P : FactorProduct F C.U.toScheme n)
    (iso : P.external.Isomorphic (C.U.ι.lineMap (onCut C J)))
    (grid : ∃ x : Fin S.dim → T, (Matrix.of fun i j => S.v (x i) j).det ≠ 0)
    (rat : ∀ z, ((C.i ≫ q).pt (C.U.ι.pt (P.w z))).toRingHom = RingHom.id K)
    (dense : DenseRange fun z => (P.w z).support) :
    ∃ E : FiberModel q C J S n, ∀ z, AtFiber E z (C.U.ι.pt (P.w z)).hom := by
  have : AlgebraicGeometry.IsNoetherian C.Z := noetherian_cut _
  let L := onCut C J
  let w := fun z => C.U.ι.pt (P.w z)
  have hw (z : Fin n → T) : (w z).support ∈ C.U := (P.w z).support.property
  obtain ⟨u,hu⟩ := iso
  change C.U.toScheme.Rawˣ at u
  let D (z : Fin n → T) := (P.w z).eval u.val * scale F z
  have hD (z : Fin n → T) : D z ≠ 0 :=
    mul_ne_zero (isUnit_iff_ne_zero.mp (u.isUnit.map (P.w z).eval)) (scale_ne F z)
  let _ := C.vs J q
  let ev : Γ(C.target J,C.U) →ₗ[K] ((Fin n → T) → K) :=
    LinearMap.pi (fun z => pointLinear C.i q (w z) L (hw z) (rat z) (D z))
  have he (s : Γ(C.target J,C.U)) (z : Fin n → T) :
      ev s z = value (frames L) s (w z).hom (hw z) / D z := rfl
  have vis (s : Γ(C.target J,C.U)) (v : C.U.toScheme.Raw)
      (hv : ∀ x, v x = C.U.ι.rawMap (Comparison.raw (Iso.refl (sheaf L)) s) x)
      (z : Fin n → T) :
      ev s z = (P.w z).eval v / D z := by
    rw [he,funext hv,← Scheme.pt.eval_pt,Scheme.pt.eval_def,Comparison.raw_eval _ _ _ (hw z)]
    rfl
  obtain ⟨x,hx⟩ := grid
  refine ⟨⟨x,hx,ev,?_,?_,?_⟩,?_⟩
  · apply (injective_iff_map_eq_zero ev).mpr
    intro s hs
    have hd : (C.U : Set C.Z) ⊆ closure (Set.range fun j => (w j).support) := by
      intro y hy
      let z : C.U.toScheme := ⟨y,hy⟩
      have h : C.U.ι z ∈ closure (C.U.ι '' Set.range (fun j => (P.w j).support)) :=
        image_closure_subset_closure_image C.U.ι.continuous ⟨z,dense z,rfl⟩
      rw [← Set.range_comp] at h
      exact h
    apply section_dense_zero (reduced_on_open C.U) w hw hd
    intro z
    exact (div_eq_zero_iff.mp ((he s z).symm.trans (congrFun hs z))).resolve_right (hD z)
  · intro j
    obtain ⟨v,hv,heval⟩ := P.pure j
    have h : (C.U.ι.lineMap L).Reg (u.val * v) := by
      unfold L
      rw [← hu,LineBundle.reg_principal_mul]
      exact hv
    obtain ⟨r,hr,hr'⟩ := LineBundle.exists_of_reg_pull C.U.ι h
    rw [C.U.range_ι] at hr
    obtain ⟨s,hs⟩ := Comparison.lift_section (Iso.refl (sheaf L)) (U := C.U) hr
    refine ⟨s,fun z => ?_⟩
    rw [vis s (u.val * v) (by
      intro a
      rw [← hr',Scheme.Hom.rawMap_apply,Scheme.Hom.rawMap_apply,hs (C.U.ι a) a.property]),map_mul,heval]
    apply (div_eq_iff (hD z)).mpr
    unfold D
    ac_rfl
  · intro s z i
    let r := Comparison.raw (Iso.refl (sheaf L)) s
    let t := C.U.ι.rawMap r
    have ht : (C.U.ι.lineMap L).Reg t :=
      (Comparison.raw_regOn (Iso.refl (sheaf L)) s).pull_ι
    have hv : P.external.Reg ((u⁻¹).val * t) := by
      rw [← LineBundle.reg_principal_mul (u := u),hu,Units.mul_inv_cancel_left]
      exact ht
    obtain ⟨c,hc⟩ := P.slice _ hv z i
    refine ⟨c,fun a => ?_⟩
    rw [vis s t (fun _ => rfl),← hc,map_mul]
    let m := P.w (Function.update z i a)
    have hunit : m.eval (u⁻¹).val = (m.eval u.val)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul,Units.inv_mul,map_one])
    change m.eval t / (m.eval u.val * _) = m.eval (u⁻¹).val * m.eval t / _
    rw [hunit,div_mul_eq_div_div,div_eq_inv_mul (m.eval t)]
  · intro z
    refine ⟨hw z,D z,hD z,fun s => ?_⟩
    exact (mul_div_cancel₀ _ (hD z)).symm

end FactorProduct
end
end MSPN

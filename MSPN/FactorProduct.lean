import MSPN.FiberValues
import MSPN.PairData

/-! # One-factor completeness implies interpolation on a product -/
namespace MSPN
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped Classical
noncomputable section

variable {X Z : Scheme.{0}} {T K : Type} [Field K] {S : LinearSystem T K} {n : ℕ}

/-- Only on the single factor do we ask that the system is complete. -/
structure Factor (S : LinearSystem T K) where
  X : Scheme.{0}
  L : X.Line
  m : T → X.pt K
  a : T → K
  nz : ∀ z, a z ≠ 0
  s : Fin S.dim → X.Raw
  reg : ∀ j, L.Reg (s j)
  rep : ∀ t j, (m t).eval (s j) = a t * S.v t j
  complete : ∀ v : X.Raw, L.Reg v → ∃ c : Fin S.dim → K,
    ∀ t, (m t).eval v = a t * ∑ j, c j * S.v t j

/-- The geometric product only needs the projections and the coordinate
slices at marked points. All other factors are constant on a slice. -/
structure FactorProduct (F : Factor S) (Z : Scheme.{0}) (n : ℕ) where
  p : Fin n → (Z ⟶ F.X)
  w : (Fin n → T) → Z.pt K
  hit : ∀ z i, (p i).pt (w z) = F.m (z i)
  d : (Fin n → T) → Fin n → (F.X ⟶ Z)
  right : ∀ z i, d z i ≫ p i = 𝟙 F.X
  fixed : ∀ z i j, j ≠ i → ∀ x : F.X, p j (d z i x) = (F.m (z j)).support
  update : ∀ z i t, (d z i).pt (F.m t) = w (Function.update z i t)

namespace FactorProduct
variable {F : Factor S} (P : FactorProduct F Z n)

def external := ∏ i, (P.p i).lineMap F.L

def scale (F : Factor S) (z : Fin n → T) := ∏ i, F.a (z i)

theorem scale_ne (F : Factor S) (z : Fin n → T) : scale F z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => F.nz _

theorem pure (j : S.Axis n) : ∃ v : Z.Raw, P.external.Reg v ∧
    ∀ z, (P.w z).eval v = scale F z * ∏ i, S.v (z i) (j i) := by
  refine ⟨∏ i, (P.p i).rawMap (F.s (j i)), LineBundle.reg_prod
    (fun i _ => (F.reg (j i)).pull (P.p i)),?_⟩
  intro z
  rw [map_prod, scale,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Scheme.pt.eval_pt,P.hit,F.rep]

theorem slice (v : Z.Raw) (hv : P.external.Reg v) (z : Fin n → T) (i : Fin n) :
    ∃ c : Fin S.dim → K, ∀ t,
      (P.w (Function.update z i t)).eval v / scale F (Function.update z i t) =
        ∑ j, c j * S.v t j := by
  let U := Finset.univ.erase i
  choose u hu using fun j : Fin n => F.L.exists_frame' (F.m (z j)).support
  let I (j : Fin n) := (P.p j).lineMap F.L
  let b (j : Fin n) := (P.p j).rawMap (u j).val
  let t := P.d z i
  have reg (j : Fin n) (hj : j ∈ U) : (t.lineMap (I j)).Reg (t.rawMap (b j)) := by
    intro x
    apply LineBundle.RegAt.pull
    apply LineBundle.RegAt.pull
    rw [P.fixed z i j (Finset.mem_erase.mp hj).1]
    exact hu j
  let W : F.X.Rawˣ := ∏ j ∈ U, Units.map t.rawMap.toMonoidHom
      (Units.map (P.p j).rawMap.toMonoidHom (u j))
  have hw : (∏ j ∈ U, t.lineMap (I j)).Reg W.val := by
    rw [show W.val = ∏ j ∈ U, t.rawMap (b j) from map_prod (Units.coeHom F.X.Raw) _ _]
    exact LineBundle.reg_prod reg
  have hl : t.lineMap P.external = F.L * ∏ j ∈ U, t.lineMap (I j) := by
    change t.lineMap (∏ j, I j) = _
    rw [map_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h : t.lineMap (I i) = F.L := by
      have e := congrArg (fun f : F.X ⟶ F.X => f.lineMap F.L) (P.right z i)
      simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,Scheme.Hom.id_lineMap,
        MonoidHom.id_apply] at e
      exact e
    rw [h]
  have hr := (hv.pull t).mul hw.inv
  rw [hl,mul_inv_cancel_right] at hr
  obtain ⟨c,hc⟩ := F.complete _ hr
  let D := ∏ j ∈ U, (F.m (z j)).eval (u j).val
  let A := ∏ j ∈ U, F.a (z j)
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => F.nz _
  have hw' (x : T) : (F.m x).eval W.val = D := by
    rw [show W.val = ∏ j ∈ U, t.rawMap (b j) from map_prod (Units.coeHom F.X.Raw) _ _,
      map_prod]
    apply Finset.prod_congr rfl
    intro j hj
    change (F.m x).eval ((P.d z i).rawMap ((P.p j).rawMap (u j).val)) = _
    rw [← Scheme.pt.eval_pt, P.update, ← Scheme.pt.eval_pt,P.hit,
      Function.update_of_ne (Finset.mem_erase.mp hj).1]
  refine ⟨fun j => (D/A) * c j,?_⟩
  intro x
  have eq := hc x
  rw [map_mul,← Scheme.pt.eval_pt,P.update] at eq
  have hh := congrArg (fun r => r * (F.m x).eval W.val) eq
  rw [mul_assoc,← map_mul,Units.inv_mul,map_one,mul_one,hw'] at hh
  have sc : scale F (Function.update z i x) = F.a x * A := by
    rw [scale,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    exact congrArg (F.a x * ·) (Finset.prod_congr rfl fun j hj =>
      congrArg F.a (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _))
  rw [sc,hh]
  simp only [mul_assoc,← Finset.mul_sum]
  have hn := F.nz x
  field_simp

end FactorProduct
end
end MSPN

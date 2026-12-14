import MSPN.PointFamily
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre

/-! # The graph of a projective morphism in Segre coordinates -/
namespace MSPN.PointClosure
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Projectivization MvPolynomial
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K : Type} [Field K] {q n : ℕ} {Y : Scheme.{0}}

variable {r : ℕ} (e : Fin (r+1) ≃ Fin (q+1) × Fin (n+1))

private theorem split_tensor {a x : Fin (q+1) → K} {b y : Fin (n+1) → K}
    (hx : x ≠ 0) (hy : y ≠ 0) (u : Kˣ)
    (h : ∀ i j, a i * b j = u.val * (x i * y j)) :
    (∀ i k, a i * x k = a k * x i) ∧ (∀ j l, b j * y l = b l * y j) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  have hn : a i * b j ≠ 0 := by rw [h]; exact mul_ne_zero u.ne_zero (mul_ne_zero hi hj)
  constructor
  · intro k l
    apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
    rw [mul_right_comm, mul_right_comm (a l),h,h]
    ac_rfl
  · intro k l
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    rw [← mul_assoc,← mul_assoc (a i),h,h]
    ac_rfl

variable (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace (Fin (q+1))) (ψ : Y ⟶ PSpace (Fin (n+1)))

private theorem tensor_hom :
    ∃ t : Y ⟶ PSpace (Fin (r+1)), PSpace.HasCoords t
      (fun i => φ.rawMap (PSpace.X (e i).1) * ψ.rawMap (PSpace.X (e i).2)) ∧
      ∀ {Z : Scheme.{0}} (u v : Z ⟶ Y), u ≫ t = v ≫ t → u ≫ φ = v ≫ φ := by
  have hg := (PSpace.generates_pull_X φ).mul (PSpace.generates_pull_X ψ)
  have ht : (φ.lineMap (PSpace.O1 _) * ψ.lineMap (PSpace.O1 _)).Generates
      (fun i => φ.rawMap (PSpace.X (e i).1) * ψ.rawMap (PSpace.X (e i).2)) := by
    refine ⟨fun i => hg.reg (e i),fun y => ?_⟩
    obtain ⟨i,hi⟩ := hg.exists_isUnit y
    exact ⟨e.symm i,by rw [e.apply_symm_apply]; exact hi⟩
  refine ⟨ht.hom,ht.hasCoords,?_⟩
  intro Z u v h
  have h' := ((ht.hasCoords.comp u).eq_iff_cross (ht.hasCoords.comp v)).mp h
  have hs := (PSpace.hasCoords_pull_X φ).segre (PSpace.hasCoords_pull_X ψ)
  have he : u ≫ prod.lift φ ψ ≫ PSpace.segre _ _ = v ≫ prod.lift φ ψ ≫ PSpace.segre _ _ := by
    apply ((hs.comp u).eq_iff_cross (hs.comp v)).mpr
    intro i j
    simpa only [e.apply_symm_apply] using h' (e.symm i) (e.symm j)
  rw [← Category.assoc,← Category.assoc, cancel_mono] at he
  simpa only [Category.assoc,prod.lift_fst] using congrArg (fun a => a ≫ prod.fst) he

private theorem tensor_rep (t : Y ⟶ PSpace (Fin (r+1)))
    (ht : PSpace.HasCoords t
      (fun i => φ.rawMap (PSpace.X (e i).1) * ψ.rawMap (PSpace.X (e i).2)))
    (z : Y.pt K) {x : Fin (q+1) → K} {y : Fin (n+1) → K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hn : (fun i => x (e i).1 * y (e i).2) ≠ 0) :
    t.pt z = proj (mk K _ hn) ↔
      φ.pt z = proj (mk K _ hx) ∧ ψ.pt z = proj (mk K _ hy) := by
  have hr := ht.rep z
  simp only [map_mul] at hr
  have a := (PSpace.hasCoords_pull_X φ).rep z
  have b := (PSpace.hasCoords_pull_X ψ).rep z
  constructor
  · intro h
    obtain ⟨u,hu⟩ := ((rep_mk hn).eq_iff hr).mp h.symm
    rw [a.eq_iff_cross (rep_mk hx), b.eq_iff_cross (rep_mk hy)]
    apply split_tensor hx hy u
    intro i j
    simpa only [e.apply_symm_apply,Pi.smul_apply,Units.smul_def,smul_eq_mul] using
      congrFun hu.symm (e.symm (i,j))
  · rintro ⟨ha,hb⟩
    obtain ⟨u,hu⟩ := (a.eq_iff (rep_mk hx)).mp ha
    obtain ⟨v,hv⟩ := (b.eq_iff (rep_mk hy)).mp hb
    apply (hr.eq_iff (rep_mk hn)).mpr
    refine ⟨u*v,?_⟩
    funext i
    rw [← hu,← hv]
    exact mul_mul_mul_comm _ _ _ _

variable [IsClosedImmersion (prod.lift π φ)] [IsProper π]

include e in
private theorem graph_reindexed : SegreGraph (imagePoints π φ) (induced π φ (point ∘ ψ.pt)) := by
  obtain ⟨t,ht,hm⟩ := tensor_hom e φ ψ
  have hmono : Mono (prod.lift π t) := by
    constructor
    intro Z u v h
    have ha := congrArg (fun a => a ≫ prod.fst) h
    have hb := congrArg (fun a => a ≫ prod.snd) h
    simp only [Category.assoc, prod.lift_fst,prod.lift_snd] at ha hb
    rw [← cancel_mono (prod.lift π φ)]
    exact prod.hom_ext (by rw [Category.assoc,Category.assoc,prod.lift_fst,ha])
      (by rw [Category.assoc,Category.assoc,prod.lift_snd,hm u v hb])
  have hcl : IsClosedImmersion (prod.lift π t) := by
    have : IsProper (prod.lift π t ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
    rw [IsClosedImmersion.iff_isProper_and_mono]
    exact ⟨IsProper.of_comp _ prod.fst,hmono⟩
  obtain ⟨m,d,F,_,hf,he⟩ := projective_closed_iff.mp (isClosed_imagePoints π t)
  refine ⟨m,d,fun i => rename e (F i),fun i => (hf i).rename_isHomogeneous,?_⟩
  intro x hx y hy hmem
  have hn : (fun k => x (e k).1 * y (e k).2) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    refine Function.ne_iff.mpr ⟨e.symm (i,j),?_⟩
    rw [e.apply_symm_apply]
    exact mul_ne_zero hi hj
  simp only [eval_rename,Function.comp_def]
  rw [← he _ hn]
  constructor
  · intro h
    obtain ⟨z,hz,hx'⟩ := lift_exists π φ hmem
    have hz' := induced_eq π φ (point ∘ ψ.pt) z hz
    rw [hx',point_proj,Function.comp_apply] at hz'
    have ha := congrArg proj (hz'.symm.trans h)
    rw [proj_point] at ha
    have hv := (tensor_rep e φ ψ t ht z hx hy hn).mpr ⟨hx',ha⟩
    have hi := mem_imagePoints π t z hz
    rwa [hv,point_proj] at hi
  · intro h
    obtain ⟨z,hz,hz'⟩ := lift_exists π t h
    obtain ⟨ha,hb⟩ := (tensor_rep e φ ψ t ht z hx hy hn).mp hz'
    have hi := induced_eq π φ (point ∘ ψ.pt) z hz
    rwa [ha,Function.comp_apply,hb,point_proj,point_proj] at hi

theorem segre_graph : SegreGraph (imagePoints π φ) (induced π φ (point ∘ ψ.pt)) := by
  let I := Fin (q+1) × Fin (n+1)
  let k := Fintype.card I - 1
  have hk : Fintype.card I = k + 1 := (Nat.sub_add_cancel (Fintype.card_pos (α := I))).symm
  exact graph_reindexed (Fintype.equivFinOfCardEq hk).symm π φ ψ

end
end MSPN.PointClosure

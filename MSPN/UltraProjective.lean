import MSPN.UltraForm
import MSPN.HomogeneousScale

/-! Projective points and dynamics over an ultraproduct of varying number fields. -/
namespace MSPN
open Filter OAI.NumberTheory.Vojta.Geometry Projectivization
open scoped Classical
noncomputable section
variable {N d D : ℕ} {ι : Type} {F : ι → Type} [∀ i, Field (F i)] (u : Ultrafilter ι)

/-- Form a vector of classes, one for each coordinate. -/
def uvec {J : Type} (x : ∀ i, J → F i) : J → Ultrafield u F :=
  fun j => Ultrafield.mk (fun i => x i j)

theorem uvec_eq {J : Type} [Finite J] (x y : ∀ i, J → F i) :
    uvec u x = uvec u y ↔ ∀ᶠ i in u, x i = y i := by
  simp only [funext_iff, uvec, Ultrafield.mk_eq_mk, eventually_all]

theorem uvec_nonzero {J : Type} [Finite J] {x : ∀ i, J → F i}
    (hx : ∀ᶠ i in u, x i ≠ 0) : uvec u x ≠ 0 := by
  intro h
  have he := (uvec_eq u x (fun _ => 0)).mp (by
    refine h.trans ?_
    funext j
    exact (map_zero (Ultrafield.mk (u := u) (F := F))).symm)
  obtain ⟨_,hb,hz⟩ := (hx.and he).exists
  exact hb hz

def upoint (x : ∀ i, Pt (F i) N) : Pt (Ultrafield u F) N :=
  Projectivization.mk _ (uvec u (fun i => (x i).rep))
    (uvec_nonzero u (.of_forall fun i => (x i).rep_nonzero))

/-- Lifts may be chosen independently, with exceptional indices allowed. -/
theorem upoint_of_lifts {x : ∀ i, Pt (F i) N} {v : ∀ i, Fin (N+1) → F i}
    (hv : uvec u v ≠ 0)
    (h : ∀ᶠ i in u, ∃ hn : v i ≠ 0, x i = Projectivization.mk _ (v i) hn) :
    upoint u x = Projectivization.mk _ (uvec u v) hv := by
  let a : ∀ i, F i := fun i =>
    if e : ∃ c : F i, c • v i = (x i).rep then e.choose else 0
  apply (mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨Ultrafield.mk a, ?_⟩
  have he : (Ultrafield.mk (u := u) a) • uvec u v =
      uvec u (fun i => a i • v i) := by
    funext j
    change Ultrafield.mk a * Ultrafield.mk (fun i => v i j) =
      Ultrafield.mk (u := u) (a * (fun i => v i j))
    rw [map_mul]
  rw [he, uvec_eq]
  filter_upwards [h] with i hi
  obtain ⟨hn,he⟩ := hi
  have ht := (mk_eq_mk_iff' _ _ _ _ hn).mp ((x i).mk_rep.trans he)
  simp only [a,dite_eq_left ht]
  exact ht.choose_spec

theorem upoint_eq (x y : ∀ i, Pt (F i) N) :
    upoint u x = upoint u y ↔ ∀ᶠ i in u, x i = y i := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' _ _ _ _ _).mp h
    obtain ⟨b, rfl⟩ := Ultrafield.mk_surjective a
    have he : uvec u (fun i => b i • (y i).rep) = uvec u (fun i => (x i).rep) := by
      rw [← ha]
      funext j
      exact map_mul (Ultrafield.mk (u := u)) b (fun i => (y i).rep j)
    filter_upwards [(uvec_eq u _ _).mp he] with i hi
    exact (x i).mk_rep.symm.trans (((mk_eq_mk_iff' _ _ _ _ _).mpr ⟨b i,hi⟩).trans
      (y i).mk_rep)
  · intro h
    apply upoint_of_lifts u
    filter_upwards [h] with i hi
    exact ⟨(y i).rep_nonzero,hi.trans (y i).mk_rep.symm⟩

/-- No field enlargement is needed to represent a point of the generic space. -/
theorem upoint_surjective : Function.Surjective
    (upoint (F := F) (N := N) u) := by
  intro P
  let v := fun i j => Ultrafield.rep (P.rep j) i
  have hv : uvec u v = P.rep := funext fun j => Ultrafield.mk_rep _
  have hn : uvec u v ≠ 0 := hv ▸ P.rep_nonzero
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let x := fun i => if h : v i ≠ 0 then Projectivization.mk (F i) (v i) h
                    else Projectivization.mk (F i) (fun _ : Fin (N+1) => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)
  refine ⟨x, (upoint_of_lifts u hn ?_).trans ?_⟩
  · filter_upwards [Ultrafield.mk_ne_zero.mp hj] with i hi
    have h : v i ≠ 0 := Function.ne_iff.mpr ⟨j,hi⟩
    exact ⟨h, by simp [x,h]⟩
  · apply Eq.trans _ P.mk_rep
    apply (mk_eq_mk_iff' _ _ _ _ _).mpr
    exact ⟨1, (one_smul _ _).trans hv.symm⟩

open MvPolynomial
/-- A single degree-d morphism on the ultraproduct projective space.
The commuting identity holds on every family of representatives. -/
theorem exists_ultra_dynamics (f : ∀ i, Pt (F i) N → Pt (F i) N)
    (hf : ∀ i, Presented d (f i)) :
    ∃ g : Pt (Ultrafield u F) N → Pt (Ultrafield u F) N, Presented d g ∧
      ∀ x : ∀ i, Pt (F i) N, g (upoint u x) = upoint u (fun i => f i (x i)) := by
  choose p hp hn he using hf
  let q := fun j => ultraForm u d (fun i => p i j)
  have hq : ∀ j, (q j).IsHomogeneous d := fun _ => ultraForm_homogeneous u _
  have hfree := ultraForm_no_zero u p hp hn
  let K := Ultrafield u F
  let v := fun x j => eval x (q j)
  have hv (x : Fin (N+1) → K) (hx : x ≠ 0) : v x ≠ 0 := hfree K x hx
  let g : Pt K N → Pt K N := Projectivization.lift
    (fun x => Projectivization.mk K _ (hv x.val x.property)) (by
      intro x y t ht
      apply (mk_eq_mk_iff' _ _ _ _ _).mpr
      refine ⟨t ^ d, ?_⟩
      funext j
      rw [ht]
      exact (eval_homogeneous_smul (hq j) y.val t).symm)
  refine ⟨g, ⟨q,hq,hfree,fun x hx => ⟨hv x hx,rfl⟩⟩, ?_⟩
  intro x
  let a := fun i => (x i).rep
  let b := fun i j => eval (a i) (p i j)
  have eb : v (uvec u a) = uvec u b :=
    funext fun j => eval_ultraForm_id u (fun i => p i j) (fun i => hp i j) a
  have ha : uvec u a ≠ 0 := uvec_nonzero u (.of_forall fun i => (x i).rep_nonzero)
  change Projectivization.mk K _ (hv _ ha) = _
  have hb : uvec u b ≠ 0 := eb ▸ hv _ ha
  refine Eq.trans ((mk_eq_mk_iff' K _ _ _ hb).mpr ⟨1,(one_smul _ _).trans eb.symm⟩) ?_
  symm
  apply upoint_of_lifts
  apply Eventually.of_forall
  intro i
  obtain ⟨hb,hh⟩ := he i (x i).rep (x i).rep_nonzero
  rw [(x i).mk_rep] at hh
  exact ⟨hb,hh⟩

end
end MSPN

import MSPN.FieldMarks
import MSPN.ImageEndomorphism
import MSPN.Polarization

/-! # Descent of the graph-field forms, including generation at all residue fields -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry MvPolynomial SectionGluing
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K F I : Type} [Field K] [Field F] {E : Subfield K} {q d R : ℕ}
  {X T : Scheme.{0}}

theorem generates_over_field {n : ℕ} (b : T ⟶ Sp F) (h : T ⟶ PSpace (Fin (q+1)))
    (r : E →+* F) (G : Fin (q+1) → MvPolynomial (Fin (q+1)) E)
    (J : Fin n → MvPolynomial (Fin (q+1)) E) (a : Fin n → ℕ)
    (hg : ∀ i, (G i).IsHomogeneous d) (hj : ∀ t, (J t).IsHomogeneous (a t))
    (hn : ∀ x : Fin (q+1) → AlgebraicClosure E, x ≠ 0 → (∀ t, aeval x (J t) = 0) →
      (fun j => aeval x (G j)) ≠ 0)
    (hz : ∀ i, substCoords b h (MvPolynomial.map r (J i)) = 0) :
    ((h.lineMap (PSpace.O1 _))^d).Generates
      (fun i => substCoords b h (MvPolynomial.map r (G i))) := by
  refine ⟨fun i => b.reg_polyRaw ((hg i).map r) (PSpace.generates_pull_X h).reg, fun y => ?_⟩
  let z := T.ptRes y
  let x := fun i => z.eval (h.rawMap (PSpace.X i))
  let ev := eval₂Hom ((b.pt z).toRingHom.comp r) x
  have he (P : MvPolynomial (Fin (q+1)) E) :
      z.eval (substCoords b h (MvPolynomial.map r P)) = ev P := by
    rw [substCoords,Scheme.pt.eval_polyRaw]
    exact eval₂_map _ _ _ _
  have hj' (i) : ev (J i) = 0 := by rw [← he,hz,map_zero]
  obtain ⟨k,hk⟩ := ((PSpace.hasCoords_pull_X h).rep z).unimod.exists_isUnit
  obtain ⟨w,A,B,_,_,e⟩ := subvariety_nullstellensatz G J a hg hj hn
  have hne : ∃ i, ev (G i) ≠ 0 := by
    by_contra! bad
    have eq := congrArg ev (e k)
    simp only [map_add,map_sum,map_mul,map_pow,bad,hj',mul_zero,Finset.sum_const_zero,
      add_zero] at eq
    have hu : ev (MvPolynomial.X k) = x k := eval₂Hom_X' _ _ _
    rw [hu] at eq
    exact pow_ne_zero _ (show x k ≠ 0 from hk.ne_zero) eq.symm
  obtain ⟨i,hi⟩ := hne
  refine ⟨i,(T.res_ne_zero_iff _ _).mp ?_⟩
  rw [← Scheme.pt.eval_ptRes]
  exact (he _).trans_ne hi

open Filter
variable {ι : Type} {U : Ultrafilter ι} {A : ι → Type} [∀ i, Field (A i)]
local notation "L" => Ultrafield U A

set_option maxHeartbeats 1300000 in
theorem field_dynamics [IsIntegral X] [IsIntegral T] (π : X ⟶ Sp L)
    (φ : X ⟶ PSpace (Fin (q+1))) (p : I → X.pt L)
    (over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id L)
    (dense : DenseRange fun i => (p i).support)
    (z : I → Pt L q) (he : ∀ i, PSpace.Rep (φ.pt (p i)) (z i).rep)
    {W : Set (Pt L q)} (hz : closure (Set.range z) = W) {g₀ : Pt L q → Pt L q}
    {S : Set L} (P : Polarization W g₀ S d)
    (G : X ⟶ X) (hg : G ≫ π = π) (step : I → I) (hs : ∀ i, G.pt (p i) = p (step i))
    (hd : ∀ i, g₀ (z i) = z (step i))
    (b : T ⟶ Sp F) (h : T ⟶ PSpace (Fin (q+1))) [IsClosedImmersion (prod.lift b h)]
    (f : F →+* L) (r : Subfield.closure S →+* F) (hr : f.comp r = (Subfield.closure S).subtype)
    (u : X ⟶ T) [IsDominant u] (hb : u ≫ b = π ≫ Sp.map f) (hh : u ≫ h = φ) :
    ∃ g : T ⟶ T, u ≫ g = G ≫ u ∧
      ((h.lineMap (PSpace.O1 _))^d).Isomorphic (g.lineMap (h.lineMap (PSpace.O1 _))) := by
  let E := Subfield.closure S
  have mem (i) : Projectivization.mk L (z i).rep (z i).rep_nonzero ∈ W := by
    rw [(z i).mk_rep,← hz]
    exact subset_closure ⟨i,rfl⟩
  have hJ (j) : substCoords b h (MvPolynomial.map r (P.J j)) = 0 := by
    apply subst_vanish u b h ((P.homogeneous j).map r)
    rw [hb,hh,← subst_along π φ f r hr]
    apply (subst_eq_zero_iff π φ p over dense z he hz ((P.homogeneous j).map E.subtype)).mpr
    intro x hx hw
    rw [eval_map]
    exact (P.equations x hx).mp hw j
  have gen := generates_over_field b h r P.G P.J P.b P.degree P.homogeneous P.base_free hJ
  refine image_endomorphism b h u G (by rw [hb,← Category.assoc,hg]) gen ?_
  apply eq_at_marks p dense
  intro i
  rw [hh,Scheme.pt.pt_comp,Scheme.pt.pt_comp,hs]
  obtain ⟨a,ha⟩ := subst_eval_smul π φ (p i) (over i) (z i) (he i)
  let v := fun j => eval₂ E.subtype (z i).rep (P.G j)
  have ev : (fun j => (u.pt (p i)).eval (substCoords b h (MvPolynomial.map r (P.G j)))) =
      (a^d : Lˣ) • v := by
    funext j
    rw [Scheme.pt.eval_pt,subst_pull,hb,hh,← subst_along π φ f r hr,
      ha _ _ ((P.degree j).map E.subtype),eval_map]
    rfl
  have hrep := gen.hasCoords.rep (u.pt (p i))
  rw [ev] at hrep
  obtain ⟨hn,ha'⟩ := P.action _ _ (mem i)
  rw [(z i).mk_rep,hd] at ha'
  have hz' := (he (step i)).unique (PointClosure.rep _)
  rw [hz',ha']
  exact hrep.unique ((PointClosure.rep_mk hn).unit_smul _)

end
end MSPN

import MSPN.EvaluatedFamily

/-!
# Transfer of evaluations of line-bundle sections

At a chosen affine point, every germ is a fraction. After a local frame
is fixed, the transfer of each coordinate is reduced to this fact.
No rational points are required at the exceptional indices.
-/
namespace MSPN
open Filter AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Comparison
open scoped Classical Topology
noncomputable section

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {X : Scheme.{0}} {y : X} {α : Type} [Finite α]

namespace AffineModel
variable (M : AffineModel u F y) (v : ∀ i, M.A → F i)
    (hv : ∀ a, Ultrafield.mk (fun i => v i a) = M.r a)

def generic : X.pt (Ultrafield u F) := M.j.pt (Sp.pt M.r.toRingHom)
def specialized (i : ι) (s : M.A →ₐ[ℚ] F i) : X.pt (F i) := M.j.pt (Sp.pt s.toRingHom)

include hv in
private theorem near {P : sp M.A → Prop}
    (hP : ∀ᶠ z in 𝓝 (Sp.pt M.r.toRingHom).support, P z) :
    ∀ᶠ i in u, ∀ s : M.A →ₐ[ℚ] F i, (∀ a, s a = v i a) →
      P (Sp.pt s.toRingHom).support := by
  obtain ⟨_,⟨a,rfl⟩,ha,hs⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := M.A)).mem_nhds_iff.mp hP
  have hn : M.r a ≠ 0 := (supp_mem_basicOpen M.r.toRingHom a).mp ha
  rw [← hv] at hn
  filter_upwards [Ultrafield.mk_ne_zero.mp hn] with i hi
  intro s he
  apply hs
  exact (supp_mem_basicOpen s.toRingHom a).mpr ((he a).trans_ne hi)

private theorem fraction {A : Type} [CommRing A] (x : Sp A) (a : (Sp A).Os x) :
    ∃ p q : A, IsUnit (Sp.raw q x) ∧ a * Sp.raw q x = Sp.raw p x := by
  let z : PrimeSpectrum A := x
  let B := (Spec.structureSheaf A).presheaf.stalk z
  have e (p) : Sp.raw p x = algebraMap A B p := Sp.raw_eq_germ p x
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj z.asIdeal.primeCompl (show B from a)
  refine ⟨p,q,?_,?_⟩
  · rw [e]
    exact IsLocalization.map_units B q
  · rw [e,e]
    exact he

include hv in
theorem transfer_eval (f : X.Raw) (hf : X.RegAt M.generic.support f) :
    ∀ᶠ i in u, ∀ s : M.A →ₐ[ℚ] F i, (∀ a, s a = v i a) →
      (M.specialized i s).eval f = Ultrafield.rep (M.generic.eval f) i := by
  let z := Sp.pt M.r.toRingHom
  let g := M.j.rawMap f
  have hg : (Sp M.A).RegAt z.support g := Scheme.RegAt.map M.j z.support hf
  obtain ⟨a,b,hb,he⟩ := fraction z.support (g z.support)
  have hn : z.toRingHom b ≠ 0 := by
    rw [← Sp.eval_raw]
    exact (hb.map z.evalOs).ne_zero
  have hn' : Ultrafield.mk (u := u) (fun i => v i b) ≠ 0 := by
    rw [hv]
    simpa only [z,Sp.toRingHom_pt, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hn
  have hfrac : z.eval g = z.toRingHom a / z.toRingHom b := by
    apply (eq_div_iff hn).mpr
    rw [← Sp.eval_raw,← Sp.eval_raw,← map_mul]
    exact z.eval_congr he
  have hh : Ultrafield.mk (u := u) (fun i => v i a / v i b) = M.generic.eval f := by
    refine (Ultrafield.mk_div (fun i => v i a) (fun i => v i b)).trans ?_
    rw [hv,hv]
    simpa only [generic, z, g, Scheme.pt.eval_pt, Sp.toRingHom_pt, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hfrac.symm
  have heq := (hg.mul (Sp.regAt_raw b _)).eventuallyEq (Sp.regAt_raw a _) he
  filter_upwards [M.near v hv heq, Ultrafield.mk_eq_iff.mp hh,
    Ultrafield.mk_ne_zero.mp hn'] with i hi hi' hni
  intro s hs
  rw [← hi',← hs,← hs]
  apply (eq_div_iff ((hs b).trans_ne hni)).mpr
  let t := Sp.pt s.toRingHom
  have hm : t.eval g * t.toRingHom b = t.toRingHom a := by
    rw [← Sp.eval_raw,← Sp.eval_raw,← map_mul]
    exact t.eval_congr (hi s hs)
  simpa only [specialized, t, g, Scheme.pt.eval_pt, Sp.toRingHom_pt, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hm

open SectionHeight

include hv in
/-- After a local frame has been chosen, the same scalar can be used
for every coordinate of the section vector. -/
theorem transfer_system (S : System X α) (a : ∀ i, α → F i)
    (h : S.Realizes M.generic.hom (uvec u a)) :
    ∀ᶠ i in u, ∀ s : M.A →ₐ[ℚ] F i, (∀ z, s z = v i z) →
      S.Realizes (M.specialized i s).hom (a i) := by
  obtain ⟨L,e,he⟩ := present_coords S.line S.b
  obtain ⟨d,hd⟩ := L.exists_frame' M.generic.support
  let r := fun k => raw e (S.s k)
  let f := fun k => (↑d⁻¹ : X.Raw) * r k
  have reg (k) : X.RegAt M.generic.support (f k) :=
    hd.frame_iff'.mp (raw_reg e (S.s k) _)
  have eq {K : Type} [Field K] (z : X.pt K) (k : α) :
      z.eval (f k) = z.eval (↑d⁻¹ : X.Raw) * values S.b S.s z.hom k := by
    rw [← he]
    exact (map_mul z.eval _ _).trans (congrArg (_ * ·) (value_eq e (S.s k) z trivial).symm)
  have unit {K : Type} [Field K] (z : X.pt K) : z.eval (↑d⁻¹ : X.Raw) ≠ 0 :=
    ((d⁻¹).isUnit.map z.eval).ne_zero
  obtain ⟨c,hc,heq⟩ := h
  let b := M.generic.eval (↑d⁻¹ : X.Raw) * c
  have hb : b ≠ 0 := mul_ne_zero (unit _) hc
  have hm (k : α) : Ultrafield.mk (u := u) (fun i => Ultrafield.rep b i * a i k) =
      M.generic.eval (f k) := by
    rw [eq,heq,Pi.smul_apply,smul_eq_mul]
    change Ultrafield.mk (u := u) (Ultrafield.rep b * (fun i => a i k)) = _
    rw [map_mul, Ultrafield.mk_rep]
    exact mul_assoc _ _ _
  have hbn := Ultrafield.mk_ne_zero.mp ((Ultrafield.mk_rep b).trans_ne hb)
  have htr := eventually_all.mpr (fun k => M.transfer_eval v hv (f k) (reg k))
  have hmul := eventually_all.mpr (fun k => Ultrafield.mk_eq_iff.mp (hm k))
  filter_upwards [htr,hmul,hbn] with i hi hi' hne
  intro s hs
  let z := M.specialized i s
  refine ⟨Ultrafield.rep b i / z.eval (↑d⁻¹ : X.Raw),div_ne_zero hne (unit z),?_⟩
  funext k
  have hh := (hi k s hs).trans (hi' k).symm
  rw [eq] at hh
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact (eq_div_iff (unit z)).mpr ((mul_comm _ _).trans hh)

include hv in
theorem transfer_projective {q : ℕ} (S : System X (Fin (q+1)))
    (p : ∀ i, MSPN.Pt (F i) q) (h : S.Realizes M.generic.hom (upoint u p).rep) :
    ∀ᶠ i in u, ∀ s : M.A →ₐ[ℚ] F i, (∀ z, s z = v i z) →
      S.Realizes (M.specialized i s).hom (p i).rep := by
  apply M.transfer_system v hv S (fun i => (p i).rep)
  obtain ⟨c,hc,he⟩ := h
  have hn := uvec_nonzero u (x := fun i => (p i).rep) (.of_forall fun i => (p i).rep_nonzero)
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ (upoint u p).rep_nonzero hn).mp
    (upoint u p).mk_rep
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at ha
    exact (upoint u p).rep_nonzero ha.symm
  exact ⟨c*a,mul_ne_zero hc ha0,by rw [he,← ha, mul_smul]⟩

include hv in
theorem transfer_generates {D : X.Modules} (hd : IsLine D) (z : Γ(D, ⊤))
    (h : Generates D z M.generic.support trivial) :
    ∀ᶠ i in u, ∀ s : M.A →ₐ[ℚ] F i, (∀ a, s a = v i a) →
      Generates D z (M.specialized i s).support trivial := by
  obtain ⟨L,⟨e⟩⟩ := isLine_iff_exists_representation.mp hd
  let U := X.unitOpen (raw e z)
  have iff (x : X) : Generates D z x trivial ↔ x ∈ U :=
    (raw_generates e z x trivial).trans (raw_reg e z).mem_unitOpen.symm
  have ho : ∀ᶠ a in 𝓝 (Sp.pt M.r.toRingHom).support, M.j a ∈ U :=
    (M.j.continuous.tendsto _).eventually (U.isOpen.eventually_mem ((iff _).mp h))
  filter_upwards [M.near v hv ho] with i hi
  exact fun s hs => (iff _).mpr (hi s hs)

end AffineModel
end
end MSPN

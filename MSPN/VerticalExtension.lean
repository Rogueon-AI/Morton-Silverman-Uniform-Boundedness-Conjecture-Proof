import MSPN.CartierPowers

/-!
# From the polarization on the open family to a signed vertical divisor

Extend the trivialization after clearing poles by a single multiple
of the pulled-back boundary. The divisor of the extension and the
boundary have the same support, so both have positive multiplicities
on exactly the given prime components. Subtracting yields signed
coefficients. No per-factor rounding occurs.
-/
namespace MSPN
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
noncomputable section

variable {X B : Scheme.{0}} {c Q : ℕ} {D : Fin c → X.IdealSheafData} {η : Fin c → X}

theorem Components.signed (P : Fin c → X.Line) (d e : Fin c → ℕ) (l : ℕ)
    (A O I : X.Line) (hd : (∏ i, P i ^ d i).Isomorphic A)
    (he : (∏ i, P i ^ e i).Isomorphic (A^l * (I/O))) :
    (O * ∏ i, P i ^ ((e i : ℤ) - (d i : ℤ) * l)).Isomorphic I := by
  have h := (LineBundle.Isomorphic.refl O).mul (he.mul (hd.pow l).inv)
  have hmul : O * (A^l * (I/O) * (A^l)⁻¹) = I := by
    rw [mul_comm (A^l),mul_inv_cancel_right,mul_div_cancel]
  rw [hmul] at h
  have heq : (∏ i, P i ^ ((e i : ℤ) - (d i : ℤ) * l)) =
      (∏ i, P i ^ e i) * ((∏ i, P i ^ d i)^l)⁻¹ := by
    simp only [zpow_sub,zpow_mul,zpow_natCast,Finset.prod_mul_distrib]
    rw [Finset.prod_inv_distrib,Finset.prod_pow]
  rw [heq]
  exact h

theorem vertical_of_open [AlgebraicGeometry.IsNoetherian X] [QuasiSeparatedSpace X]
    (p : X ⟶ B) (Δ : B.Line) (O I : X.Line) (Q : ℕ)
    (h : CartierLabels D η)
    (snc : ∀ x : X, Crossing ((∏ i, D i).stalk x))
    (δ : X.Raw) (hδ : (p.lineMap Δ).Reg δ)
    (support : (X.unitOpen δ : Set X)ᶜ = ⋃ i, ((D i).support : Set X))
    (v : X.Rawˣ) (hv : (I / O^Q).RegOn (X.unitOpen δ) v.val) :
    ∃ V : Vertical p Δ,
      (O ^ Q * ∏ i, V.P i ^ (V.f i)).Isomorphic I ∧
      (∀ x : X, (∏ i, V.s i x) ∈ (X.Os x)⁰) ∧
      (∀ x : X, Crossing (Ideal.span {∏ i, V.s i x})) ∧
      (∀ i, 0 < V.d i) ∧
      (∀ x, IsUnit (δ x) → ∀ i, IsUnit (V.s i x)) := by
  choose P a hp ha using fun i => (h.cartier i).exists_line
  obtain ⟨d,hd,hD⟩ := Components.multiplicities h hp ha hδ support
  obtain ⟨l,w,hw,_,he⟩ := (hδ.eventually_extend hv).exists
  rw [Scheme.unitOpen_coe_unit,inf_top_eq] at he
  obtain ⟨e,_,hE⟩ := Components.multiplicities h hp ha hw (by rw [he,support])
  let V : Vertical p Δ := ⟨c,P,a,hp,fun i => (e i : ℤ) - (d i : ℤ)*l,d,
    fun i _ => hd i,hD⟩
  have eq (x : X) : (∏ i, D i).stalk x = Ideal.span {∏ i, a i x} := by
    simpa only [pow_one] using Components.prod_ideal ha (fun _ => 1) x Finset.univ
  refine ⟨V,Components.signed P d e l _ _ _ hD hE,?_,?_,hd,?_⟩
  · intro x
    exact ((isCartier_prod (s := Finset.univ) (fun i _ => h.cartier i)).principal x).of_le_span
      (eq x).le
  · intro x
    have hh := snc x
    rw [eq] at hh
    exact hh
  · intro x hx i
    change IsUnit (a i x)
    rw [← Ideal.span_singleton_eq_top,← ha]
    by_contra hn
    have hi := (mem_support_iff_stalk_ne_top (D i)).mpr hn
    have hx' : x ∈ (X.unitOpen δ : Set X)ᶜ := support.ge (Set.mem_iUnion.mpr ⟨i,hi⟩)
    exact hx' (hδ.mem_unitOpen.mpr hx)

end
end MSPN

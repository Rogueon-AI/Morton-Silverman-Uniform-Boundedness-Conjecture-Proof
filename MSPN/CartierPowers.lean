import MSPN.BaseCharge
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-! # Recovering a line from the multiplicities of its zero divisor -/
namespace MSPN
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
open scoped Classical nonZeroDivisors
noncomputable section

namespace Components
variable {X : Scheme.{0}} {c : ℕ} {L M : X.Line} {s t : X.Raw}

theorem iso_of_ideal (hs : L.Reg s) (ht : M.Reg t)
    (hr : ∀ x, s x ∈ (X.Os x)⁰)
    (he : ∀ x, Ideal.span {s x} = Ideal.span {t x}) : L.Isomorphic M := by
  choose v hv h using fun x => exists_unit_of_span_eq (hr x) (he x)
  let u : X.Rawˣ := (Pi.isUnit_iff.mpr (show ∀ x, IsUnit (v x) from hv) : IsUnit (v : X.Raw)).unit
  have e : s * u.val = t := funext fun x => (mul_comm (s x) (v x)).trans (h x)
  refine ⟨u,LineBundle.principal_mul_eq_iff.mpr ?_⟩
  apply hs.div hr
  rw [mul_div_cancel, e]
  exact ht

variable {D : Fin c → X.IdealSheafData} {η : Fin c → X}
  {P : Fin c → X.Line} {a : Fin c → X.Raw}

theorem prod_ideal (ha : ∀ i x, (D i).stalk x = Ideal.span {a i x})
    (d : Fin c → ℕ) (x : X) (I : Finset (Fin c)) :
    (∏ i ∈ I, D i ^ d i).stalk x = Ideal.span {∏ i ∈ I, (a i x) ^ d i} := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,stalk_mul,stalk_pow,ha,ih,
      Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

theorem multiplicities [IsLocallyNoetherian X] (h : CartierLabels D η)
    (hp : ∀ i, (P i).Reg (a i)) (ha : ∀ i x, (D i).stalk x = Ideal.span {a i x})
    (hs : L.Reg s) (hu : (X.unitOpen s : Set X)ᶜ = ⋃ i, ((D i).support : Set X)) :
    ∃ d : Fin c → ℕ, (∀ i, 0 < d i) ∧ (∏ i, P i ^ d i).Isomorphic L := by
  obtain ⟨I,hI⟩ := exists_ideal_line hs
  have he : (I.support : Set X) = ⋃ i, ((D i).support : Set X) := by
    rw [← hu]
    ext x
    change x ∈ I.support ↔ x ∉ X.unitOpen s
    rw [mem_support_iff_stalk_ne_top,hI,hs.mem_unitOpen,Ne,Ideal.span_singleton_eq_top]
  obtain ⟨d,hd,hd'⟩ := h.exists_decomposition (fun x => ⟨_,hI x⟩) he
  let w : X.Raw := ∏ i, a i ^ d i
  have hw : (∏ i, P i ^ d i).Reg w := LineBundle.reg_prod fun i _ => (hp i).pow _
  have hh (x : X) : I.stalk x = Ideal.span {w x} := by
    rw [hd',prod_ideal ha]
    simp only [w,Finset.prod_apply,Pi.pow_apply]
  have hc : I.IsCartier := by
    rw [hd']
    exact isCartier_prod fun i _ => (h.cartier i).pow _
  exact ⟨d,hd,iso_of_ideal hw hs (fun x => (hc.principal x).of_le_span (hh x).le)
    (fun x => (hh x).symm.trans (hI x))⟩

end Components
end
end MSPN

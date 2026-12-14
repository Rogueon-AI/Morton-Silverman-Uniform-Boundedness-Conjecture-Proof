import MSPN.VerticalExtension

/-! # Polarization specified only on the open family -/
namespace MSPN
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
noncomputable section

variable {X B : Scheme.{0}} {H A Δ : B.Line} {b Q : ℕ} {p : X ⟶ B} {O I : X.Line}

theorem unit_from_open {U : X.Opens} {M L : X.Line}
    (iso : (U.ι.lineMap M).Isomorphic (U.ι.lineMap L)) :
    ∃ u : X.Rawˣ, (L/M).RegOn U u.val := by
  obtain ⟨v,hv⟩ := iso
  change U.toScheme.Rawˣ at v
  obtain ⟨r,hr⟩ := U.ι.rawMap_surjective v.val
  let s : X.Raw := fun x => if x ∈ U then r x else 1
  have hu : IsUnit s := by
    apply Pi.isUnit_iff.mpr
    intro x
    by_cases hx : x ∈ U
    · have hx' : x ∈ Set.range U.ι := by rw [U.range_ι]; exact hx
      obtain ⟨a,rfl⟩ := hx'
      simp only [s,ite_eq_left hx]
      apply (U.ι.isUnit_rawMap r a).mp
      rw [hr]
      exact Pi.isUnit_iff.mp v.isUnit a
    · simp [s,hx]
  have he : U.ι.rawMap s = v.val := by
    rw [← hr]
    funext x
    rw [Scheme.Hom.rawMap_apply,Scheme.Hom.rawMap_apply]
    exact congrArg (U.ι.mapOs x) (ite_eq_left (show U.ι x ∈ U from x.property))
  refine ⟨hu.unit,?_⟩
  rw [← LineBundle.reg_pull_ι, map_div,hu.unit_spec,he]
  exact LineBundle.principal_mul_eq_iff.mp hv

structure OpenPolarization (p : X ⟶ B) (Δ : B.Line) (O I : X.Line) (Q : ℕ) where
  c : ℕ
  D : Fin c → X.IdealSheafData
  η : Fin c → X
  labels : CartierLabels D η
  snc : ∀ x : X, Crossing ((∏ i, D i).stalk x)
  δ : B.Raw
  reg : Δ.Reg δ
  nonzero : ∃ x, IsUnit (δ x)
  support : (X.unitOpen (p.rawMap δ) : Set X)ᶜ = ⋃ i, ((D i).support : Set X)
  polarization :
    let U := X.unitOpen (p.rawMap δ)
    (U.ι.lineMap (O^Q)).Isomorphic (U.ι.lineMap I)

namespace OpenPolarization
variable [AlgebraicGeometry.IsNoetherian X] [QuasiSeparatedSpace X]
    (S : OpenPolarization p Δ O I Q)

include S in
theorem build :
    ∃ V : Vertical p Δ,
      (O ^ Q * ∏ i, V.P i ^ (V.f i)).Isomorphic I ∧
      (∀ x : X, (∏ i, V.s i x) ∈ (X.Os x)⁰) ∧
      (∀ x : X, Crossing (Ideal.span {∏ i, V.s i x})) ∧
      (∀ i, 0 < V.d i) ∧
      (∀ x, IsUnit (p.rawMap S.δ x) → ∀ i, IsUnit (V.s i x)) := by
  obtain ⟨v,hv⟩ := unit_from_open S.polarization
  exact vertical_of_open p Δ O I Q S.labels S.snc _ (S.reg.pull p) S.support v hv

def vertical := S.build.choose

theorem outside [IsIntegral B] [IsIntegral X] (C : BaseCharge H A Δ b) (x : X) (hx : p x = genericPoint B) :
    (C.present S.vertical O Q).outside x := by
  refine ⟨(p.isUnit_rawMap C.t x).mpr ?_,S.build.choose_spec.2.2.2.2 x ?_⟩
  · rw [hx]
    exact C.reg.isUnit_gen C.somewhere
  · rw [p.isUnit_rawMap,hx]
    exact S.reg.isUnit_gen S.nonzero

end OpenPolarization
end
end MSPN

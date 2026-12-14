import MSPN.DiagonalMaps
import MSPN.Target
import MSPN.Binary

/-! The projective-line theorem in the very same coordinates and quantifiers
as the arbitrary-dimensional target, including the true point at infinity. -/
namespace MSPN
open Morton MortBasis Function
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {d : ℕ}

theorem binary_nonzero (v : Fin 2 → K) (h : v ≠ 0) : (v 0, v 1) ≠ (0,0) := by
  intro hh
  apply h
  funext i
  fin_cases i
  · exact congrArg Prod.fst hh
  · exact congrArg Prod.snd hh

theorem binary_pair_nonzero (v : K × K) (h : v ≠ (0,0)) : ![v.1,v.2] ≠ 0 := by
  intro hh
  exact h (Prod.ext (congrFun hh 0) (congrFun hh 1))

def lineChart : Pt K 1 ≃ Option K where
  toFun := chartRatio 0 1
  invFun z := Projectivization.mk K _ (binary_pair_nonzero (lift z) (lift_ne z))
  left_inv P := by
    induction P using Projectivization.ind with | h x hx =>
    change Projectivization.mk K _
      (binary_pair_nonzero _ (lift_ne (project (x 0,x 1)))) = Projectivization.mk K x hx
    obtain ⟨c,h₀,h₁⟩ := proportional (binary_nonzero x hx) (wedge_project _)
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    refine ⟨c, ?_⟩
    funext j
    fin_cases j
    · exact h₀.symm
    · exact h₁.symm
  right_inv z := project_lift z

theorem line_semiconj [CharZero K] {f : Pt K 1 → Pt K 1} (hd : 1 ≤ d)
    (hf : Presented d f) :
    ∃ F : Morton.Presentation K d, Semiconj lineChart f F.action := by
  obtain ⟨p,hp,hn,hact⟩ := hf
  obtain ⟨a,ha⟩ := binary_expansion (p 0) (hp 0)
  obtain ⟨b,hb⟩ := binary_expansion (p 1) (hp 1)
  have hpair : Morphism.NoCommonZero d a b := by
    let L := AlgebraicClosure K
    let φ := algebraMap K L
    intro v hv hz
    apply hn L ![v.1,v.2] (binary_pair_nonzero v hv)
    funext j
    fin_cases j
    · exact (ha L φ ![v.1,v.2]).trans (congrArg Prod.fst hz)
    · exact (hb L φ ![v.1,v.2]).trans (congrArg Prod.snd hz)
  let F := Morton.Presentation.ofCoefficients hd a b hpair
  refine ⟨F, ?_⟩
  intro P
  induction P using Projectivization.ind with | h x hx =>
  obtain ⟨hne,he⟩ := hact x hx
  rw [he]
  change project (MvPolynomial.eval x (p 0), MvPolynomial.eval x (p 1)) =
    project (F.F (lift (project (x 0, x 1))))
  rw [project_comp F.fst F.snd (binary_nonzero x hx)]
  apply congrArg project
  exact Prod.ext (ha K (RingHom.id K) x) (hb K (RingHom.id K) x)

/-- No additional hypotheses on extraction or extension for dimension one. -/
theorem uniform_one (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) : Uniform 1 d D := by
  obtain ⟨L,hL⟩ := (Morton.small_points d D hd hD).uniformity
  refine ⟨L, ?_⟩
  intro K _ _ hk f hf
  obtain ⟨F,hF⟩ := line_semiconj (by omega) hf
  obtain ⟨T,hT,hm⟩ := hL K hk F
  apply MortOrbit.enumerate (MortOrbit.Preperiodic f)
  intro S hS
  refine (Finset.card_le_card_of_injOn lineChart ?_ (Equiv.injective _).injOn).trans hT
  intro P hP
  obtain ⟨a,b,hab,he⟩ := hS _ hP
  refine (hm _).mpr ⟨a,b,hab,?_⟩
  exact (hF.iterate_right a P).symm.trans
    ((congrArg lineChart he).trans (hF.iterate_right b P))

end
end MSPN

import MSPN.OneGraph
import MSPN.TupleBirat

/-! # Birationality of the original tuple projection on the main component -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {N d D k a n m j : ℕ} {s : ∀ i, Large N d D i} {C : Core s}
  {c : Fin k → LimitField s} {L : Normalized C c} {E : PairLift C}
  {e : Fin (a+1) ≃ Fin k} {B : CodeBase (c ∘ e)} {Δ : B.B.Line}
  {q d₀ : ℕ} {V Z X : Scheme.{0}} {π : V ⟶ Sp (LimitField s)}
  {r : Z ⟶ Sp (LimitField s)} {P : GeoPower π r n} {φ ψ : V ⟶ PSpace (Fin (q+1))}

namespace OneGraph
variable {Q : ℕ} (G : OneGraph B π φ ψ Q)
  {Y : Scheme.{0}} {b : Y ⟶ B.B} (R : RelPower G.p b n)

theorem separate {T : Scheme.{0}} (u v : T ⟶ G.X)
    (hu : Set.range u ⊆ (G.W : Set G.X)) (hv : Set.range v ⊆ (G.W : Set G.X))
    (hp : u ≫ G.p = v ≫ G.p) (hs : u ≫ G.s = v ≫ G.s) : u = v := by
  rw [← G.W.range_ι] at hu hv
  let u' := IsOpenImmersion.lift G.W.ι u hu
  let v' := IsOpenImmersion.lift G.W.ι v hv
  have eu : u' ≫ G.W.ι = u := IsOpenImmersion.lift_fac ..
  have ev : v' ≫ G.W.ι = v := IsOpenImmersion.lift_fac ..
  suffices u' = v' by rw [← eu,← ev,this]
  rw [← cancel_mono (G.W.ι ≫ prod.lift G.p G.s),← Category.assoc,← Category.assoc,eu,ev]
  apply prod.hom_ext
  · simpa only [Category.assoc,prod.lift_fst] using hp
  · simpa only [Category.assoc,prod.lift_snd] using hs

set_option maxHeartbeats 1400000 in
theorem power_bir [IsIntegral X] [Nonempty V] (f : X ⟶ Y) [Mono f]
    [IsProper ((f ≫ b) ≫ B.G.b)] (l : Z ⟶ X) (P : GeoPower π r n)
    (hit : ∀ h, l ≫ f ≫ R.p h = P.p h ≫ G.i) :
    Birat (tupleMap ((f ≫ b) ≫ B.G.b) ((f ≫ b) ≫ B.map)
      (fun h => f ≫ R.p h ≫ G.s)).toImage := by
  let O : X.Opens := ⟨{x | ∀ h, (f ≫ R.p h) x ∈ G.W},by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun h => G.W.isOpen.preimage (f ≫ R.p h).continuous⟩
  have ho : (O : Set X).Nonempty := by
    obtain ⟨x,hx⟩ := G.dominant.denseRange.exists_mem_open G.W.isOpen G.inhabited
    let diag := P.lift π (fun _ => 𝟙 _) (fun _ => Category.id_comp _)
    refine ⟨l (diag x),fun h => ?_⟩
    have e : diag ≫ l ≫ f ≫ R.p h = G.i := by
      rw [hit,← Category.assoc,show diag ≫ P.p h = 𝟙 _ from P.lift_p ..,Category.id_comp]
    exact (congrArg (fun t : V ⟶ G.X => t x) e).symm ▸ hx
  have hmono : Mono B.map := by
    have := PointField.forget_rational (PSpace (Fin (a+1)))
    unfold CodeBase.map
    infer_instance
  apply birat_tupleMap _ _ _ O ho
  intro T u v hc hs

  rw [← cancel_mono O.ι,← cancel_mono f]
  apply R.ext
  · rw [← cancel_mono B.map]
    simpa only [Category.assoc] using hc
  intro h
  apply G.separate
  · rintro _ ⟨t,rfl⟩
    exact (u t).property h
  · rintro _ ⟨t,rfl⟩
    exact (v t).property h
  · rw [Category.assoc,Category.assoc _ (R.p h),R.over]
    rw [← cancel_mono B.map]
    simpa only [Category.assoc] using hc
  · simpa only [Category.assoc] using hs h

end OneGraph
end
end MSPN

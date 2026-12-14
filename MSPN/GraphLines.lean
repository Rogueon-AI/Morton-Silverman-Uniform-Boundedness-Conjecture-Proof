import MSPN.GenericClosure
import MSPN.CrossingLabels
import MSPN.ImageBig

/-! # The original and iterated polarizations on a resolved graph -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [CharZero K] {n q a Q m j d₀ : ℕ}
  {v : Fin (a+1) → K} {B : CodeBase v} {Δ : B.B.Line}
  {X Y Z V : Scheme.{0}}

def hyperplanes (p : Fin n → (X ⟶ PSpace (Fin (q+1)))) : X.Line :=
  ∏ i, (p i).lineMap (PSpace.O1 _)

theorem hyperplanes.generated (p : Fin n → (X ⟶ PSpace (Fin (q+1)))) :
    (hyperplanes p).GloballyGenerated := by
  unfold hyperplanes
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact LineBundle.globallyGenerated_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (PSpace.generates_pull_X (p i)).globallyGenerated.mul ih

theorem hyperplanes.pull (p : Fin n → (X ⟶ PSpace (Fin (q+1)))) (f : Y ⟶ X) :
    hyperplanes (fun i => f ≫ p i) = f.lineMap (hyperplanes p) := by
  simp only [hyperplanes,map_prod,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]

def PolarizedOn (p : X ⟶ B.B) (U : B.B.Opens)
    (s g : Fin n → (X ⟶ PSpace (Fin (q+1)))) (Q : ℕ) : Prop :=
  let i := (p ⁻¹ᵁ U).ι
  (i.lineMap ((hyperplanes s)^Q)).Isomorphic (i.lineMap (hyperplanes g))

theorem PolarizedOn.pull {p : X ⟶ B.B} {U : B.B.Opens}
    {s g : Fin n → (X ⟶ PSpace (Fin (q+1)))} (h : PolarizedOn p U s g Q) (f : Y ⟶ X) :
    PolarizedOn (f ≫ p) U (fun i => f ≫ s i) (fun i => f ≫ g i) Q := by
  have he := LineBundle.Isomorphic.pull (f ∣_ (p ⁻¹ᵁ U)) h
  unfold PolarizedOn
  rw [hyperplanes.pull,hyperplanes.pull,← map_pow,Scheme.Hom.comp_preimage]
  simp only [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,morphismRestrict_ι] at he
  simp only [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap]
  exact he

theorem graph_lines [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    {π : X ⟶ Sp ℚ} {p : X ⟶ B.B} [IsDominant p]
    {s g : Fin n → (X ⟶ PSpace (Fin (q+1)))} {δ : B.B.Raw}
    (hδ : Δ.Reg δ) (hn : ∃ x, IsUnit (δ x))
    (hs : SNC π (p ⁻¹' (B.B.unitOpen δ : Set B.B)ᶜ))
    (hp : PolarizedOn p (B.B.unitOpen δ) s g Q)
    (big : Big (p.lineMap B.H * hyperplanes s)) (hQ : 0 < Q) (hj : 0 < j) :
    let O := ∏ i, (s i).lineMap (PSpace.O1 _) ^ j
    let I := ∏ i, (g i).lineMap (PSpace.O1 _) ^ j
    Nonempty (OpenPolarization p Δ O I Q) ∧ Big (I * p.lineMap B.H) := by
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType B.G.b
  dsimp only
  simp only [Finset.prod_pow]
  change Nonempty (OpenPolarization p Δ (hyperplanes s ^ j) (hyperplanes g ^ j) Q) ∧
    Big (hyperplanes g ^ j * p.lineMap B.H)
  obtain ⟨A⟩ := OpenPolarization.of_preimage (O := hyperplanes s ^ j)
    (I := hyperplanes g ^ j) (Q := Q) hδ hn hs (by
      dsimp only
      rw [pow_right_comm,map_pow,map_pow _ (hyperplanes g)]
      exact LineBundle.Isomorphic.pow hp j)
  refine ⟨⟨A⟩,A.image_big B.big ?_ ((hyperplanes.generated s).pow j).eff
    ((hyperplanes.generated g).pow j).eff hQ⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ',← mul_assoc]
  exact big.mul_eff ((hyperplanes.generated s).pow l).eff

end
end MSPN

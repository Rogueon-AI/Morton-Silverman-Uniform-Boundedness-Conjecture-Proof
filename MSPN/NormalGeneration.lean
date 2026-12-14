import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! # Normal generation by a high power of an ample line bundle -/
namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence Filter
open scoped Classical
noncomputable section

variable {K ι : Type} [Field K] {X : Scheme.{0}} {H : X.Line}

namespace NormalGeneration
open ModSh

private theorem eventually_multiply (π : X ⟶ Sp K) [IsProper π]
    [Fintype ι] (g : X ⟶ PSpace ι) [IsClosedImmersion (prod.lift π g)]
    (h : H = g.lineMap (PSpace.O1 _)) {s : ι → X.Raw} (hs : H.Generates s) :
    ∀ᶠ n : ℕ in atTop, ∀ z, (H ^ (n+1)).Reg z →
      ∃ t : ι → X.Raw, (∀ i, (H ^ n).Reg (t i)) ∧ z = ∑ i, s i * t i := by
  subst H
  let A := g.lineMap (PSpace.O1 _)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let O (_ : ι) := (1 : X.Line).toMod
  let f (i : ι) : (O i).Hom A.toMod := homOfLine (s i) (by
    rw [inv_one, twRegOn_one]
    exact fun x _ => hs.reg i x)
  let p := Hom.lsum f
  have sur (x : X) : Function.Surjective (p x) := by
    obtain ⟨i, hi⟩ := hs.exists_isUnit x
    intro y
    obtain ⟨a, ha⟩ := hi.smul_bijective.surjective (show X.Os x from y)
    refine ⟨single O i x a, ?_⟩
    change ((Hom.lsum f).comp (single O i)) x a = y
    rw [Hom.lsum_single]
    exact (mul_comm a (s i x)).trans ha
  have ex := p.shortExact_ker sur
  have fp : p.ker.mod.FP := FP.ker p (VB.pi fun _ => LineBundle.vb _).fp A.fp.qc
  filter_upwards [PeriodRelations.Proper.Twists.vanishing_affine π g fp] with n hn
  intro z hz
  rw [pow_succ] at hz
  have e : ModSh.ShortExact (p.ker.subtype.twist (A^n)) (p.twist (A^n)) :=
    ⟨ex.inj, ex.exact, ex.surj⟩
  obtain ⟨w, hw⟩ := e.surjective_sections hn ((A^n * A).sectionOfReg z hz)
  refine ⟨fun i x => w x () i, fun i => ?_, ?_⟩
  · let r := ((proj O i).twist (A^n)).sections w
    have hr : (A^n * 1).Reg (fun x => w x () i) :=
      LineBundle.reg_sections (A^n * 1) r
    rwa [mul_one] at hr
  · funext x
    have hx := congrArg (fun u => u x ()) hw
    change p x (w x ()) = z x at hx
    rw [Finset.sum_apply, ← hx, show p = Hom.lsum f from rfl, Hom.lsum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Strip a block of k generating sections. The residual degree stays at
least N, so each individual multiplication map is surjective. -/
private theorem block [Fintype ι] {s : ι → X.Raw} (hs : H.Generates s) {N : ℕ}
    (h : ∀ n ≥ N, ∀ z, (H ^ (n+1)).Reg z →
      ∃ t : ι → X.Raw, (∀ i, (H ^ n).Reg (t i)) ∧ z = ∑ i, s i * t i)
    (k n : ℕ) (hn : N ≤ n) :
    ∃ (J : Type) (_ : Fintype J), ∀ z, (H ^ (n+k)).Reg z →
      ∃ a b : J → X.Raw, (∀ i, (H^k).Reg (a i)) ∧ (∀ i, (H^n).Reg (b i)) ∧
        z = ∑ i, a i * b i := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun z hz => ⟨fun _ => 1, fun _ => z, ?_, fun _ => hz, ?_⟩⟩
    · rw [pow_zero]
      exact fun _ x => LineBundle.regAt_one _ x
    · simp
  | succ k ih =>
    obtain ⟨J, hJ, hj⟩ := ih
    refine ⟨ι × J, inferInstance, fun z hz => ?_⟩
    rw [← Nat.add_assoc] at hz
    obtain ⟨t,ht,rfl⟩ := h (n+k) (by omega) z hz
    choose a b ha hb he using fun i => hj (t i) (ht i)
    refine ⟨fun ij => s ij.1 * a ij.1 ij.2, fun ij => b ij.1 ij.2,
      fun ij => ?_, fun ij => hb _ _, ?_⟩
    · rw [pow_succ']
      exact (hs.reg _).mul (ha _ _)
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [he, Finset.mul_sum]; simp only [mul_assoc]

end NormalGeneration

/-- Positive-degree sections are sums of products of degree-one sections.
This formulation does not require the ground field to equal the constants. -/
def NormallyGenerated (H : X.Line) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ z : X.Raw, (H^(d+1)).Reg z →
    ∃ (J : Type) (_ : Fintype J) (a b : J → X.Raw), (∀ i, H.Reg (a i)) ∧
       (∀ i, (H^d).Reg (b i)) ∧ z = ∑ i, a i * b i

theorem NormallyGenerated.isomorphic {B : X.Line} (h : NormallyGenerated H)
    (e : H.Isomorphic B) : NormallyGenerated B := by
  obtain ⟨u,rfl⟩ := LineBundle.isomorphic_iff.mp e
  intro d hd z hz
  let v := u ^ (d+1)
  have hz' : (H ^ (d+1)).Reg ((v⁻¹).val * z) := by
    apply (LineBundle.reg_principalLine_mul (u := v)).mp
    rw [Units.mul_inv_cancel_left, show v = u ^ (d+1) from rfl, map_pow, ← mul_pow]
    exact hz
  obtain ⟨J,hJ,a,b,ha,hb,he⟩ := h d hd _ hz'
  refine ⟨J,hJ,fun i => u.val * a i, fun i => (u^d).val * b i,
    fun i => LineBundle.reg_principalLine_mul.mpr (ha i), fun i => ?_, ?_⟩
  · rw [mul_pow, ← map_pow]
    exact LineBundle.reg_principalLine_mul.mpr (hb i)
  · calc
      z = v.val * ((v⁻¹).val * z) := (Units.mul_inv_cancel_left v z).symm
      _ = _ := by
        rw [he, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show v = u * u^d from pow_succ' _ _, Units.val_mul]
        exact mul_mul_mul_comm _ _ _ _

theorem exists_normallyGenerated (π : X ⟶ Sp K) [IsProper π] (ha : H.IsAmple) :
    ∃ l : ℕ, 0 < l ∧ (H^l).IsVeryAmple π ∧ NormallyGenerated (H^l) := by
  obtain ⟨m,hm,hva⟩ := ha.exists_isVeryAmple π
  obtain ⟨I, hI, g, hg, e⟩ := hva.exists_closed
  let := Fintype.ofFinite I
  have hs := PSpace.generates_pull_X g
  obtain ⟨N,hN⟩ := eventually_atTop.mp (NormalGeneration.eventually_multiply π g rfl hs)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ha.eventually_isVeryAmple π)
  let k := max N M + 1
  have hk : 0 < k := Nat.succ_pos _
  have hm' : k ≤ m*k := Nat.le_mul_of_pos_left _ hm
  refine ⟨m*k, Nat.mul_pos hm hk, hM _ (by omega), ?_⟩
  rw [pow_mul]
  apply NormallyGenerated.isomorphic _ (e.pow k)
  intro d hd z hz
  have hkd : k ≤ k*d := Nat.le_mul_of_pos_right _ hd
  obtain ⟨J,hJ,hj⟩ := NormalGeneration.block hs hN k (k*d) (by omega)
  rw [← pow_mul, Nat.mul_succ] at hz
  obtain ⟨a,b,ha,hb,he⟩ := hj z hz
  exact ⟨J,hJ,a,b,ha,fun i => by rw [← pow_mul]; exact hb i, he⟩

open MvPolynomial

theorem NormallyGenerated.polynomial (h : NormallyGenerated H)
    (π : X ⟶ Sp K) {a : ι → X.Raw} [Fintype ι]
    (hc : ∀ z, H.Reg z → ∃ c : ι → K, z = ∑ i, π.spCoord (c i) * a i)
    {d : ℕ} (hd : 0 < d) {z : X.Raw} (hz : (H^d).Reg z) :
    ∃ P : MvPolynomial ι K, P.IsHomogeneous d ∧ π.polyRaw a P = z := by
  have h1 (x : X.Raw) (hx : H.Reg x) :
      ∃ P : MvPolynomial ι K, P.IsHomogeneous 1 ∧ π.polyRaw a P = x := by
    obtain ⟨c,rfl⟩ := hc x hx
    refine ⟨∑ i, C (c i) * MvPolynomial.X i, ?_, ?_⟩
    · exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _
    · simp
  induction d, hd using Nat.le_induction generalizing z with
  | base =>
    rw [pow_one] at hz
    exact h1 z hz
  | succ d hd ih =>
    obtain ⟨J,hJ,x,y,hx,hy,rfl⟩ := h d hd z hz
    choose P hP eP using fun i => h1 (x i) (hx i)
    choose Q hQ eQ using fun i => ih (hy i)
    refine ⟨∑ i, Q i * P i, IsHomogeneous.sum _ _ _ fun i _ => (hQ i).mul (hP i), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eP, eQ, mul_comm]

end
end MSPN

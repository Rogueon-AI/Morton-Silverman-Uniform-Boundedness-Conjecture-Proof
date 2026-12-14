import MSPN.RatioTransfer
import MSPN.Specializes

/-!
# Specializing rational coordinate descriptions of projective tuples

Changing the representative of a projective point does not change which
coordinates are nonzero or the ratios of coordinates. We use this to
index the ratios uniformly by the finite set of their values at the
ultraproduct point.
-/
namespace MSPN.PointField
open Filter OAI.NumberTheory.Vojta.Geometry Projectivization
open scoped Classical
noncomputable section

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] {u : Ultrafilter ι}
  {α : Type} [Fintype α] {n : α → ℕ} {m : ℕ}

private theorem point_ratio_transfer {N : ℕ} (u : Ultrafilter ι)
    (p : ∀ i, Pt (F i) N) (a b : Fin (N+1)) :
    ∀ᶠ i in u,
      ((upoint u p).rep b ≠ 0 ↔ (p i).rep b ≠ 0) ∧
      Ultrafield.rep ((upoint u p).rep a / (upoint u p).rep b) i =
        (p i).rep a / (p i).rep b := by
  let v := uvec u (fun i => (p i).rep)
  have hn : v ≠ 0 := uvec_nonzero u (.of_forall fun i => (p i).rep_nonzero)
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' _ _ _ (upoint u p).rep_nonzero hn).mp (upoint u p).mk_rep
  have hc0 : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact (upoint u p).rep_nonzero hc.symm
  have he : Ultrafield.mk (u := u) (fun i => (p i).rep a / (p i).rep b) =
      (upoint u p).rep a / (upoint u p).rep b := by
    rw [← hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc0]
    exact Ultrafield.mk_div (fun i => (p i).rep a) (fun i => (p i).rep b)
  have hb : ∀ᶠ i in u, (upoint u p).rep b ≠ 0 ↔ (p i).rep b ≠ 0 := by
    rw [← hc,Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff,and_iff_right hc0]
    by_cases h : v b = 0
    · filter_upwards [Ultrafield.mk_eq_zero.mp h] with i hi
      simp [h,hi]
    · filter_upwards [Ultrafield.mk_ne_zero.mp h] with i hi
      exact iff_of_true h hi
  filter_upwards [hb, Ultrafield.mk_eq_iff.mp he] with i hi hi'
  exact ⟨hi,hi'.symm⟩

/-- The specialized ratio sets have a fixed indexing by the generic
ratios, on a single set belonging to the ultrafilter. -/
theorem ratios_transfer (u : Ultrafilter ι) (t : ∀ i, ∀ j, Pt (F i) (n j)) :
    ∀ᶠ i in u,
      Set.range (fun z : ↥(ratios (fun j => upoint u (fun i => t i j))) =>
        Ultrafield.rep z.val i) = (ratios (t i) : Set (F i)) := by
  let Z := fun j => upoint u (fun i => t i j)
  have h : ∀ᶠ i in u, ∀ j, ∀ a b : Fin (n j + 1),
      ((Z j).rep b ≠ 0 ↔ (t i j).rep b ≠ 0) ∧
      Ultrafield.rep ((Z j).rep a / (Z j).rep b) i =
        (t i j).rep a / (t i j).rep b :=
    eventually_all.mpr fun j => eventually_all.mpr fun a => eventually_all.mpr fun b =>
      point_ratio_transfer u (fun i => t i j) a b
  filter_upwards [h] with i hi
  ext z
  constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨j,k,l,hl,rfl⟩ := mem_ratios.mp ha
    exact mem_ratios.mpr ⟨j,k,l,(hi j k l).1.mp hl,(hi j k l).2.symm⟩
  · intro hz
    obtain ⟨j,k,l,hl,rfl⟩ := mem_ratios.mp hz
    exact ⟨⟨(Z j).rep k / (Z j).rep l,
      mem_ratios.mpr ⟨j,k,l,(hi j k l).1.mpr hl,rfl⟩⟩,(hi j k l).2⟩

/-- At this tuple each projective ratio and each affine generator has a
rational expression in the other list with nonzero denominator. -/
def Birational {K : Type} [Field K] [CharZero K] (z : ∀ j, Pt K (n j)) (w : Fin m → K) : Prop :=
  (∀ a ∈ ratios z, RationalAt w a) ∧
  (∀ k, RationalAt (fun a : ↥(ratios z) => a.val) (w k))

/-- One rational reconstruction in both directions over the ultrafield
yields both reconstructions together at almost every index. -/
theorem birational_transfer [∀ i, CharZero (F i)]
    (t : ∀ i, ∀ j, Pt (F i) (n j)) (v : ∀ i, Fin m → F i)
    (h : Birational (fun j => upoint u (fun i => t i j))
      (fun k => Ultrafield.mk (u := u) (fun i => v i k))) :
    ∀ᶠ i in u, Birational (t i) (v i) := by
  let Z := fun j => upoint u (fun i => t i j)
  let A := ↥(ratios Z)
  let f : ∀ i, A → F i := fun i z => Ultrafield.rep z.val i
  have hf : uvec u f = (fun z : A => z.val) := funext fun z => Ultrafield.mk_rep z.val
  have forward : ∀ z, RationalAt (uvec u v) (uvec u f z) := by
    rw [hf]
    exact fun z => h.1 z.val z.property
  have backward : ∀ k, RationalAt (uvec u f) (uvec u v k) := by
    rw [hf]
    exact h.2
  filter_upwards [ratios_transfer u t, rational_transfer v f forward,
    rational_transfer f v backward] with i hr h1 h2
  change Set.range (f i) = (ratios (t i) : Set (F i)) at hr
  constructor
  · intro z hz
    obtain ⟨a,rfl⟩ := hr.symm.subset hz
    exact h1 a
  · intro k
    apply (h2 k).reindex
    rw [hr]
    exact fun z hz => ⟨⟨z,hz⟩,rfl⟩

end
end MSPN.PointField

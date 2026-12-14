import MSPN.VojtaBridge
import OAI.NumberTheory.Vojta.Comparison.WeilHeight
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Section heights on a proper scheme

A finite list of regular sections gives an upper bound off the common
base locus. A generating list gives a two-sided comparison. Both
estimates apply in any number field realizing the same support.
-/
namespace MSPN.SectionHeight
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ sp ℚ} [IsProper π]
    {M N : X.Modules} {h g : AlgPt π → ℝ} {α : Type} [Finite α]

def values (b : StalkCoordinates M) (s : α → Γ(M, ⊤)) {F : Type} [Field F]
    (y : sp F ⟶ X) : α → F := fun i => value b (s i) y trivial

/-- The projective height of a section vector is bounded by the
Weil height of its line bundle off the base locus. -/
theorem section_le (hM : IsLine M) (hh : Weil M h) (b : StalkCoordinates M)
    (s : α → Γ(M, ⊤)) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (y : sp F ⟶ X)
      (x : AlgPt π), supp y = supp x.val → values b s y ≠ 0 →
      ht (values b s y) ≤ h x + C := by
  obtain ⟨L,e,rfl⟩ := present_coords hM b
  have hr : Represents L M := ⟨e⟩
  obtain ⟨f,hf,A,ha⟩ := (hr.weil.mp hh).near
  obtain ⟨B,hb⟩ := hf.projective_le heightSpec.toCenterSpec π (fun i => raw_reg e (s i))
  refine ⟨A + B,?_⟩
  intro F _ _ y x hy hn
  let p : X.pt F := ⟨y⟩
  have he : values (coord e) s y = (fun j => p.eval (raw e (s j))) :=
    funext fun j => value_eq e (s j) p trivial
  rw [he] at hn ⊢
  have h₁ := hb p hn
  rw [projectiveHeight_eq (Set.finite_range _)] at h₁
  have h₂ : |h x - f (supp x.val)| ≤ A := ha (points x)
  have h₃ : p.support = supp x.val := hy
  rw [h₃] at h₁
  rw [ht, NumberField.totalWeight_eq_finrank]
  linarith only [h₁, (abs_le.mp h₂).1]

/-- For a generating family the estimate holds in both directions. -/
theorem section_abs (hM : IsLine M) (hh : Weil M h) (b : StalkCoordinates M)
    (s : α → Γ(M, ⊤)) (hs : ∀ z : X, ∃ j, Generates M (s j) z trivial) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (y : sp F ⟶ X)
      (x : AlgPt π), supp y = supp x.val →
      |h x - ht (values b s y)| ≤ C := by
  obtain ⟨L,e,rfl⟩ := present_coords hM b
  have hr : Represents L M := ⟨e⟩
  obtain ⟨f,hf,A,ha⟩ := (hr.weil.mp hh).near
  have gen : L.Generates (fun i => raw e (s i)) := by
    refine ⟨fun i => raw_reg e (s i),fun z => ?_⟩
    obtain ⟨i,hi⟩ := hs z
    exact ⟨i,(raw_generates e (s i) z trivial).mp hi⟩
  obtain ⟨B,hb⟩ := hf.projective heightSpec.toCenterSpec π gen
  refine ⟨A + B,?_⟩
  intro F _ _ y x hy
  let p : X.pt F := ⟨y⟩
  have he : values (coord e) s y = (fun j => p.eval (raw e (s j))) :=
    funext fun j => value_eq e (s j) p trivial
  have h₁ := hb p
  have h₂ : |h x - f (supp x.val)| ≤ A := ha (points x)
  have h₃ : p.support = supp x.val := hy
  rw [h₃,projectiveHeight_eq (Set.finite_range _)] at h₁
  rw [he, ht, NumberField.totalWeight_eq_finrank]
  exact (abs_sub_le _ _ _).trans (add_le_add h₂ h₁)

omit [IsIntegral X] [IsProper π] in
/-- The model used to define a Weil height already displays its
underlying sheaf as a line bundle. -/
theorem line (hh : Weil M h) : IsLine M := by
  obtain ⟨m,_⟩ := hh
  obtain ⟨L,hL⟩ := isLine_iff_exists_representation.mp m.line
  exact ((hL.pull m.j).trans m.ident).line

theorem tensor_weil (hh : Weil M h) (hg : Weil N g) :
    Weil (tensor M N) (fun x => h x + g x) := by
  obtain ⟨L,hL⟩ := isLine_iff_exists_representation.mp (line hh)
  obtain ⟨T,hT⟩ := isLine_iff_exists_representation.mp (line hg)
  exact (hL.mul hT).weil.mpr ((weilTheorem π).tensor (hL.weil.mp hh) (hT.weil.mp hg))

theorem pow_weil (hh : Weil M h) (n : ℕ) :
    Weil (tensorPow M n) (fun x => n * h x) := by
  obtain ⟨L,hL⟩ := isLine_iff_exists_representation.mp (line hh)
  obtain ⟨f,hf,A,ha⟩ := (hL.weil.mp hh).near
  apply (hL.pow n).weil.mpr
  apply (WeilProof.lift (heightSpec.pow hf n)).mpr
  refine ⟨n * A,fun x => ?_⟩
  dsimp only [Function.comp_apply]
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (ha x) (Nat.cast_nonneg n)

omit [IsIntegral X] [IsProper π] in
def image {Y : Scheme.{0}} (f : Y ⟶ X) (y : AlgPt (f ≫ π)) : AlgPt π :=
  ⟨y.val ≫ f,(Category.assoc _ _ _).trans y.property⟩

theorem pull_weil (hh : Weil M h) {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X)
    [IsProper (f ≫ π)] : Weil (pb f M) (fun y => h (image f y)) := by
  obtain ⟨L,hL⟩ := isLine_iff_exists_representation.mp (line hh)
  exact (hL.pull f).weil.mpr ((weilTheorem π).pull f (hL.weil.mp hh))

theorem effective_lower (hh : Weil M h) (s : Γ(M, ⊤)) :
    ∃ C : ℝ, ∀ x : AlgPt π, Generates M s (supp x.val) trivial → C ≤ h x := by
  obtain ⟨L,⟨e⟩⟩ := isLine_iff_exists_representation.mp (line hh)
  have hr : Represents L M := ⟨e⟩
  obtain ⟨f,hf,A,ha⟩ := (hr.weil.mp hh).near
  obtain ⟨B,hb⟩ := heightSpec.lower π hf (raw_reg e s)
  refine ⟨B - A,fun x hx => ?_⟩
  let P := field x
  have he : supp P.desc.val = supp x.val := (arithmetic π).supp_desc x P
  have h₁ : B ≤ f (supp P.desc.val) := by
    let _ := P.num
    apply hb (schemePoint P.desc)
    change IsUnit (raw e s (supp P.desc.val))
    rw [he]
    exact (raw_generates e s _ trivial).mp hx
  rw [he] at h₁
  have h₂ : |h x - f (supp x.val)| ≤ A := ha (points x)
  linarith only [h₁, (abs_le.mp h₂).1]

theorem iso_abs (hh : Weil M h) (hg : Weil N g) (e : M ≅ N) :
    ∃ C : ℝ, ∀ x, |h x - g x| ≤ C :=
  ((arithmetic π).weil M (line hh)).bounded _ _ hh
    (((arithmetic π).weil N (line hg)).iso _ e.symm _ hg)

theorem effective_le (hh : Weil M h) (hg : Weil N g)
    {D : X.Modules} (hD : IsLine D) (e : tensor M D ≅ N) (s : Γ(D, ⊤)) :
    ∃ C : ℝ, ∀ x : AlgPt π, Generates D s (supp x.val) trivial → h x ≤ g x + C := by
  obtain ⟨f,hf⟩ := ((arithmetic π).weil D hD).height
  obtain ⟨A,hA⟩ := effective_lower hf s
  obtain ⟨B,hB⟩ := iso_abs (tensor_weil hh hf) hg e
  refine ⟨B - A,fun x hx => ?_⟩
  linarith only [hA x hx, (abs_le.mp (hB x)).2]

/-- Fold tensor products in the given order, starting with the base factor. -/
def appendLines : {n : ℕ} → X.Modules → (Fin n → X.Modules) → X.Modules
  | 0, H, _ => H
  | n+1, H, L => appendLines (tensor H (L 0)) (fun i : Fin n => L i.succ)

theorem append_weil {n : ℕ} {L : Fin n → X.Modules} {f : Fin n → AlgPt π → ℝ}
    (hh : Weil M h) (hf : ∀ i, Weil (L i) (f i)) :
    Weil (appendLines M L) (fun x => h x + ∑ i, f i x) := by
  induction n generalizing M h with
  | zero => simpa [appendLines] using hh
  | succ n ih =>
    have he := ih (tensor_weil hh (hf 0)) (L := fun i => L i.succ)
      (f := fun i => f i.succ) (fun i => hf i.succ)
    simpa only [appendLines, Fin.sum_univ_succ, add_assoc] using he

/-- A fixed linear system on the variety in stalk coordinates. -/
structure System (X : Scheme.{0}) (α : Type) where
  L : X.Modules
  line : IsLine L
  b : StalkCoordinates L
  s : α → Γ(L, ⊤)

def System.Generated (S : System X α) : Prop := ∀ z : X, ∃ j, Generates S.L (S.s j) z trivial

def System.Realizes (S : System X α) {F : Type} [Field F] (y : sp F ⟶ X) (v : α → F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ values S.b S.s y = c • v

theorem System.lower_cost (S : System X α) (hh : Weil S.L h) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (y : sp F ⟶ X)
      (x : AlgPt π) (v : α → F), supp y = supp x.val → S.Realizes y v → v ≠ 0 →
      ht v ≤ h x + C := by
  obtain ⟨C,hC⟩ := section_le S.line hh S.b S.s
  refine ⟨C,?_⟩
  rintro F _ _ y x v hy ⟨c,hc,he⟩ hv
  have hn : values S.b S.s y ≠ 0 := he.symm ▸ smul_ne_zero hc hv
  simpa only [he,ht_rescale v hc] using hC y x hy hn

theorem System.upper_cost (S : System X α) (hh : Weil S.L h) (hs : S.Generated) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (y : sp F ⟶ X)
      (x : AlgPt π) (v : α → F), supp y = supp x.val → S.Realizes y v →
      h x ≤ ht v + C := by
  obtain ⟨C,hC⟩ := section_abs S.line hh S.b S.s hs
  refine ⟨C,?_⟩
  rintro F _ _ y x v hy ⟨c,hc,he⟩
  have h₁ := (abs_le.mp (hC y x hy)).2
  rw [he,ht_rescale v hc] at h₁
  exact sub_le_iff_le_add'.mp h₁

end
end MSPN.SectionHeight

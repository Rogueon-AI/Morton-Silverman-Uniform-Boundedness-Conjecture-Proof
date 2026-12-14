import MSPN.ChooseCuts
import MSPN.FlatCuts
import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Constructing a flag from flatness over the distinguished point

At the chosen point independent jets give a regular local quotient.
When fewer than b equations have been used it has positive embedding
dimension. A surviving parameter acts regularly also after a flat
pullback. Thus no associated point of the intersection lies over y.
-/
namespace MSPN.SheafCuts
open AlgebraicGeometry CategoryTheory IsLocalRing Module
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence
open scoped Classical
noncomputable section

section
variable {R : Type} [CommRing R]

theorem direction_image [IsLocalRing R] (I : Ideal R) : directions I = I.cotangentImage := rfl

theorem prime_of_jets [IsRegularLocalRing R] {k : ℕ} (x : Fin k → maximalIdeal R)
    (I : Ideal R) (he : I = Ideal.span (Set.range fun i => (x i).val))
    (hk : k < finrank (ResidueField R) (CotangentSpace R))
    (hd : directions I = ⊤ ∨ k ≤ finrank (ResidueField R) (directions I)) :
    I.IsPrime ∧ ∃ a ∈ maximalIdeal R, a ∉ I := by
  have h : directions I =
      Submodule.span (ResidueField R) (Set.range fun i => jet R (x i)) := by
    rw [direction_image,he,Ideal.cotangentImage_span_range]
  have hle : finrank (ResidueField R) (directions I) ≤ k := by
    rw [h]
    simpa [Set.finrank] using (finrank_range_le_card (R := ResidueField R) (fun i => jet R (x i)))
  have hn : directions I ≠ ⊤ := by
    intro heq
    rw [heq,finrank_top] at hle
    exact hk.not_ge hle
  have hi : LinearIndependent (ResidueField R) (fun i => jet R (x i)) := by
    rw [linearIndependent_iff_card_le_finrank_span,Set.finrank,← h,Fintype.card_fin]
    exact hd.resolve_left hn
  refine ⟨?_,?_⟩
  · rw [he]
    have := IsRegularLocalRing.quotient_span x hi
    exact (Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.isDomain _)
  · by_contra! hall
    apply hn
    apply CotangentSpace.span_image_eq_top_iff.mpr
    exact top_unique fun z _ => Submodule.subset_span (hall z.val z.property)
end

variable {X B : Scheme.{0}} {D : B.Line} {y : B} {b : ℕ}

theorem cutIdeal_span (s : ℕ → B.Raw) (k : ℕ) (y : B) :
    cutIdeal (X := B) s k y = Ideal.span (Set.range fun i : Fin k => (s i.val y : O y)) := by
  induction k with
  | zero => simp [cutIdeal]; rfl
  | succ k ih =>
    have h : Set.range (fun i : Fin (k+1) => (s i.val y : O y)) =
        Set.range (fun i : Fin k => (s i.val y : O y)) ∪ {s k y} := by
      ext a
      constructor
      · rintro ⟨i,rfl⟩
        by_cases hi : i.val = k
        · right
          exact congrArg (fun n => s n y) hi
        · exact Or.inl ⟨⟨i.val,by omega⟩,rfl⟩
      · rintro (⟨i,rfl⟩|rfl)
        · exact ⟨i.castSucc,rfl⟩
        · exact ⟨Fin.last k,rfl⟩
    rw [h,Ideal.span_union,← ih]
    rfl

namespace Through
variable (L : Through D y) (p : X ⟶ B)
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian B]
  [IsRegularLocalRing (O y)]

def flatOver (p : X ⟶ B) (y : B) : Prop :=
  ∀ x : X, ∀ h : p x = y, (p.mapOs' x y h).Flat

omit [AlgebraicGeometry.IsNoetherian B] in
theorem clear_of_flat (flat : flatOver p y)
    (dim : b ≤ finrank (ResidueField (O y)) (CotangentSpace (O y))) : L.Clear p b := by
  intro k hk w _ hd U x hx hy
  let v : Fin k → maximalIdeal (O y) := fun i => ⟨L.s (w i) y,L.zero (w i)⟩
  obtain ⟨hp,a,hm,ha⟩ := prime_of_jets v (L.downstairs w k)
    (cutIdeal_span (L.s ∘ w) k y) (hk.trans_le dim) hd
  let f := p.mapOs' x y hy
  have hr := flat_prime_regular f (flat x hy) _ hp a ha
  have hmem : f a ∈ maximalIdeal (X.Os x) := fun h => hm (isUnit_of_map_unit f _ h)
  apply not_assocOn (L.schemeIdeal p w k) U x (f a) hmem _ hx
  unfold schemeIdeal
  rw [Scheme.IdealSheafData.stalk_comap' _ _ x y hy]
  have hid : (intersection (s := L.s ∘ w) (fun i => L.reg (w i)) k).stalk y =
      L.downstairs w k := intersection_stalk _ k y
  rw [hid]
  exact hr

include L in
/-- The full construction. No assumptions about any of the partial
intersections, their associated primes, or their dimensions remain. -/
theorem of_flat [Infinite (ResidueField (O y))] (closed : IsClosed ({y} : Set B))
    (flat : flatOver p y)
    (dim : finrank (ResidueField (O y)) (CotangentSpace (O y)) = b) :
    Nonempty (BaseCut X (p.lineMap D) b) :=
  L.construct p (L.clear_of_flat p flat dim.ge) closed dim.le

end Through
end
end MSPN.SheafCuts

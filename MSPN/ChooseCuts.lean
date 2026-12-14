import MSPN.ThroughPoint

/-!
# Constructing the cuts by simultaneous avoidance

The input on the morphism is that no associated point of a regular
partial intersection of length less than b lies over y. In particular,
the geometric dimension and depth argument is separated from selection.
-/
namespace MSPN.SheafCuts
open CategoryTheory AlgebraicGeometry IsLocalRing Module
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence
open scoped Classical
noncomputable section

variable {X B : Scheme.{0}} {D : B.Line} {y : B} {b : ℕ}

theorem cut_congr {s t : ℕ → X.Raw} {k : ℕ} (h : ∀ j < k, s j = t j) :
    cutIdeal (X := X) s k = cutIdeal (X := X) t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg₂ (LocalQuotient.enlarge (X := X))
      (ih (fun j hj => h j (by omega))) (h k (by omega))

namespace Through
variable (L : Through D y) (p : X ⟶ B)

def upstairs (w : ℕ → L.V) : ℕ → X.Raw := fun i => p.rawMap (L.s (w i))

def downstairs (w : ℕ → L.V) (k : ℕ) : Ideal (O y) := cutIdeal (X := B) (L.s ∘ w) k y

def schemeIdeal (w : ℕ → L.V) (k : ℕ) : X.IdealSheafData :=
  (intersection (s := L.s ∘ w) (fun i => L.reg (w i)) k).comap p

theorem schemeIdeal_at (w : ℕ → L.V) (k : ℕ) (x : X) :
    (L.schemeIdeal p w k).stalk x = cutIdeal (X := X) (L.upstairs p w) k x :=
  congrFun (intersection_pull p (s := L.s ∘ w) (fun i => L.reg (w i)) k) x

def Clear (b : ℕ) : Prop :=
  ∀ k < b, ∀ w : ℕ → L.V, RegularCuts (X := X) (L.upstairs p w) k →
    (directions (L.downstairs w k) = ⊤ ∨
      k ≤ finrank (ResidueField (O y)) (directions (L.downstairs w k))) →
    Away (L.schemeIdeal p w k) p y

theorem contained (w : ℕ → L.V) (k : ℕ) : L.downstairs w k ≤ maximalIdeal (O y) := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    exact sup_le ih (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (L.zero (w k))))

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian B]
  [Infinite (ResidueField (O y))]

theorem until_full (clear : L.Clear p b) (k : ℕ) (hk : k ≤ b) :
    ∃ w : ℕ → L.V, RegularCuts (X := X) (L.upstairs p w) k ∧
      (directions (L.downstairs w k) = ⊤ ∨
       k ≤ finrank (ResidueField (O y)) (directions (L.downstairs w k))) := by
  induction k with
  | zero => exact ⟨fun _ => 0,fun _ h => by omega,Or.inr (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨w,hr,hd⟩ := ih (by omega)
    obtain ⟨T,hT,hy,hreg⟩ := finite_test _ p y (clear k hk w hr hd)
    obtain ⟨v,hu,hv⟩ := L.choose_step p (directions (L.downstairs w k)) hT hy
    let w' := Function.update w k v
    have hw : w' k = v := Function.update_self _ _ _
    have hsame (i : ℕ) (hi : i < k) : w' i = w i := Function.update_of_ne hi.ne _ _
    have stay (i : ℕ) (hi : i ≤ k) :
        cutIdeal (X := X) (L.upstairs p w') i = cutIdeal (X := X) (L.upstairs p w) i :=
      cut_congr (fun l hl => congrArg (fun z => p.rawMap (L.s z)) (hsame l (by omega)))
    have hdown : L.downstairs w' (k+1) =
        L.downstairs w k ⊔ Ideal.span {L.s v y} := by
      have h := cut_congr (X := B) (s := L.s ∘ w') (t := L.s ∘ w) (k := k)
        (fun i hi => congrArg L.s (hsame i hi))
      change cutIdeal (X := B) (L.s ∘ w') k y ⊔ Ideal.span {L.s (w' k) y} = _
      exact congrArg₂ (fun (J : Ideal (O y)) (t : L.V) => J ⊔ Ideal.span {L.s t y})
        (congrFun h y) hw
    refine ⟨w',?_,?_⟩
    · intro i hi x
      rw [stay i (by omega)]
      rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl | h
      · have hh := hreg (p.lineMap D) _ ((L.reg v).pull p) hu x
        rw [schemeIdeal_at] at hh
        unfold upstairs
        rw [hw]
        exact hh
      · have e : L.upstairs p w' i = L.upstairs p w i :=
          congrArg (fun z => p.rawMap (L.s z)) (hsame i h)
        rw [e]
        exact hr i h x
    · have hle : directions (L.downstairs w k) ≤ directions (L.downstairs w' (k+1)) :=
        directions_mono (by rw [hdown]; exact le_sup_left)
      by_cases h : directions (L.downstairs w k) = ⊤
      · exact Or.inl (top_unique (h ▸ hle))
      have hmem : L.jet v ∈ directions (L.downstairs w' (k+1)) := by
        rw [L.jet_eq]
        refine Submodule.subset_span ⟨_,?_,rfl⟩
        change (L.s v y : O y) ∈ L.downstairs w' (k+1)
        rw [hdown]
        exact (show Ideal.span {L.s v y} ≤ L.downstairs w k ⊔ Ideal.span {L.s v y}
          from le_sup_right) (Ideal.mem_span_singleton_self _)
      have hlt := lt_of_le_not_ge hle (fun he => hv h (he hmem))
      exact Or.inr (Nat.succ_le_of_lt ((hd.resolve_left h).trans_lt
        (Submodule.finrank_lt_finrank_of_lt hlt)))

theorem construct (clear : L.Clear p b) (closed : IsClosed ({y} : Set B))
    (dim : finrank (ResidueField (O y)) (CotangentSpace (O y)) ≤ b) :
    Nonempty (BaseCut X (p.lineMap D) b) := by
  obtain ⟨w,h,h'⟩ := L.until_full p clear b le_rfl
  have top : directions (L.downstairs w b) = ⊤ := h'.elim id fun r =>
    Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (dim.trans r))
  exact ⟨⟨B,p,D,rfl,L.s ∘ w,fun i => L.reg _,y,closed,
    directions_full (L.contained w b) top,h⟩⟩

end Through
end
end MSPN.SheafCuts

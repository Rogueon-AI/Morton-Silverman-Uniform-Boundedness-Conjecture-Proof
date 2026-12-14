import MSPN.FactorProduct
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Marked powers of a scheme over a field

The universal property produces the marked tuples and all coordinate
slices. Density is proved in the scheme topology, using openness of
projections after base change over a field.
-/

namespace MSPN
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped Classical
noncomputable section

variable {X Z W : Scheme.{0}} {T K : Type} [Field K] {S : LinearSystem T K} {n : ℕ}

/-- The universal property of the n-th fiber power over Spec K. -/
structure GeoPower (π : X ⟶ Sp K) (q : Z ⟶ Sp K) (n : ℕ) where
  p : Fin n → (Z ⟶ X)
  over : ∀ i, p i ≫ π = q
  lift : ∀ {W : Scheme.{0}} (r : W ⟶ Sp K) (a : Fin n → (W ⟶ X)),
    (∀ i, a i ≫ π = r) → (W ⟶ Z)
  lift_base : ∀ {W : Scheme.{0}} (r : W ⟶ Sp K) (a : Fin n → (W ⟶ X)) h,
    lift r a h ≫ q = r
  lift_p : ∀ {W : Scheme.{0}} (r : W ⟶ Sp K) (a : Fin n → (W ⟶ X)) h i,
    lift r a h ≫ p i = a i
  ext : ∀ {W : Scheme.{0}} (f g : W ⟶ Z),
    f ≫ q = g ≫ q → (∀ i, f ≫ p i = g ≫ p i) → f = g

namespace GeoPower
variable {π : X ⟶ Sp K} {q : Z ⟶ Sp K} (P : GeoPower π q n)
  {m : T → X.pt K} (hr : ∀ t, (m t).hom ≫ π = 𝟙 (Sp K))

def mark (z : Fin n → T) : Z.pt K :=
  ⟨P.lift (𝟙 _) (fun i => (m (z i)).hom) (fun i => hr (z i))⟩

theorem mark_base (z : Fin n → T) : (P.mark hr z).hom ≫ q = 𝟙 (Sp K) :=
  P.lift_base ..

theorem mark_p (z : Fin n → T) (i : Fin n) :
    (P.mark hr z).hom ≫ P.p i = (m (z i)).hom :=
  P.lift_p ..

theorem rational (z : Fin n → T) :
    (q.pt (P.mark hr z)).toRingHom = RingHom.id K := by
  rw [Scheme.pt.toRingHom,Scheme.pt.hom_pt,P.mark_base,← Sp.map_id,Sp.pre_map]

def vary (z : Fin n → T) (i : Fin n) : X ⟶ Z :=
  P.lift π (fun j => if j = i then 𝟙 X else π ≫ (m (z j)).hom) (fun j => by
    split <;> simp [hr])

theorem vary_p (z : Fin n → T) (i j : Fin n) :
    P.vary hr z i ≫ P.p j = if j = i then 𝟙 X else π ≫ (m (z j)).hom :=
  P.lift_p ..

theorem vary_update (z : Fin n → T) (i : Fin n) (t : T) :
    (P.vary hr z i).pt (m t) = P.mark hr (Function.update z i t) := by
  apply Scheme.pt.ext
  apply P.ext
  · rw [Scheme.pt.hom_pt,Category.assoc, vary,P.lift_base,hr,P.mark_base]
  · intro j
    rw [Scheme.pt.hom_pt,Category.assoc,P.vary_p,P.mark_p]
    by_cases e : j = i
    · simp [e]
    · rw [ite_eq_right e,← Category.assoc,hr,Category.id_comp,Function.update_of_ne e]

def product {F : Factor S} {π : F.X ⟶ Sp K} (A : GeoPower π q n)
    (h : ∀ t, (F.m t).hom ≫ π = 𝟙 (Sp K)) : FactorProduct F Z n where
  p := A.p
  w := A.mark h
  hit z i := Scheme.pt.ext (A.mark_p h z i)
  d := A.vary h
  right z i := by rw [A.vary_p,ite_eq_left rfl]
  fixed z i j e x := by
    rw [← Scheme.Hom.comp_apply,A.vary_p,ite_eq_right e,Scheme.Hom.comp_apply]
    exact congrArg (F.m (z j)).hom (Subsingleton.elim _ _)
  update := A.vary_update h

/-- A morphism through a rational support specializes there via the
canonical map from the residue field, including for nonclosed source points. -/
theorem hit {a : X.pt K} (ha : a.hom ≫ π = 𝟙 (Sp K)) (f : W ⟶ X)
    (w : W) (e : f w = a.support) :
    (W.ptRes w).hom ≫ f = ((W.ptRes w).hom ≫ f ≫ π) ≫ a.hom := by
  have he : π.pt a = Sp.pt (RingHom.id K) := Scheme.pt.ext (ha.trans Sp.map_id.symm)
  have hs := (Scheme.pt.surjective_eval_pt_iff π a).mp
    (by rw [he]; exact Scheme.pt.surjective_eval_id)
  let b : X.pt (W.residueField w) := ⟨((W.ptRes w).hom ≫ f ≫ π) ≫ a.hom⟩
  have et : f.pt (W.ptRes w) = b := by
    apply Scheme.pt.ext_of_surjective_mapRes π hs.2
    · rw [Scheme.pt.support_pt, Scheme.pt.support_ptRes, e]
    · exact congrArg a.hom (Subsingleton.elim _ _)
    · apply Scheme.pt.ext
      change ((W.ptRes w).hom ≫ f) ≫ π = (((W.ptRes w).hom ≫ f ≫ π) ≫ a.hom) ≫ π
      rw [Category.assoc,Category.assoc,ha,Category.comp_id]
  exact congrArg Scheme.pt.hom et

/-- Replace a coordinate by a variable point after base change. -/
def swap (i : Fin n) : pullback π q ⟶ Z :=
  P.lift (pullback.snd π q ≫ q)
    (fun j => if j = i then pullback.fst π q else pullback.snd π q ≫ P.p j)
    (fun j => by split
                 · exact pullback.condition
                 · rw [Category.assoc,P.over])

theorem swap_p (i j : Fin n) : P.swap i ≫ P.p j =
    if j = i then pullback.fst π q else pullback.snd π q ≫ P.p j :=
  P.lift_p ..

theorem swap_diag (i : Fin n) :
    pullback.lift (P.p i) (𝟙 Z) ((P.over i).trans (Category.id_comp _).symm) ≫
      P.swap i = 𝟙 Z := by
  apply P.ext
  · rw [Category.assoc, swap,P.lift_base,pullback.lift_snd_assoc]
  · intro j
    rw [Category.assoc,P.swap_p]
    split
    · subst j
      rw [pullback.lift_fst,Category.id_comp]
    · rw [pullback.lift_snd_assoc]

def freeze (i : Fin n) (t : T) : Z ⟶ Z :=
  pullback.lift (q ≫ (m t).hom) (𝟙 Z)
    (by rw [Category.assoc, hr, Category.comp_id,Category.id_comp]) ≫ P.swap i

theorem freeze_p (i j : Fin n) (t : T) :
    P.freeze hr i t ≫ P.p j = if j = i then q ≫ (m t).hom else P.p j := by
  rw [freeze,Category.assoc,P.swap_p]
  split
  · rw [pullback.lift_fst]
  · rw [pullback.lift_snd_assoc,Category.id_comp]

theorem freeze_eq (i : Fin n) (t : T) (w : ↥(pullback π q : Scheme.{0}))
    (e : pullback.fst π q w = (m t).support) :
    P.freeze hr i t (pullback.snd π q w) = P.swap i w := by
  let a := (pullback π q).ptRes w
  let g := pullback.lift (q ≫ (m t).hom) (𝟙 Z)
    (by rw [Category.assoc, hr, Category.comp_id,Category.id_comp])
  have hh : a.hom ≫ pullback.snd π q ≫ g = a.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,show g ≫ pullback.fst π q = q ≫ (m t).hom
          from pullback.lift_fst ..,← Category.assoc (pullback.snd π q) q,
        ← pullback.condition, ← Category.assoc]
      exact (hit (hr t) (pullback.fst π q) w e).symm
    · rw [Category.assoc,Category.assoc,show g ≫ pullback.snd π q = 𝟙 Z
          from pullback.lift_snd ..,Category.comp_id]
  have hs : (pullback.snd π q ≫ g) w = w := by
    have h : (pullback.snd π q ≫ g).pt a = a := Scheme.pt.ext hh
    have he := congrArg Scheme.pt.support h
    rw [Scheme.pt.support_pt,show a.support = w from Scheme.pt.support_ptRes w] at he
    exact he
  change P.swap i ((pullback.snd π q ≫ g) w) = _
  rw [hs]

include hr in
theorem freeze_hits (hd : DenseRange fun t => (m t).support) (i : Fin n)
    {U : Set Z} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ t, (P.freeze hr i t ⁻¹' U).Nonempty := by
  let V := P.swap i ⁻¹' U
  have vo : IsOpen V := ho.preimage (P.swap i).continuous
  have vn : V.Nonempty := by
    obtain ⟨z,hz⟩ := hn
    refine ⟨pullback.lift (P.p i) (𝟙 Z)
      ((P.over i).trans (Category.id_comp _).symm) z,?_⟩
    rw [Set.mem_preimage,← Scheme.Hom.comp_apply,P.swap_diag]
    exact hz
  obtain ⟨t,w,hw,he⟩ := hd.exists_mem_open ((pullback.fst π q).isOpenMap V vo)
    (vn.image (pullback.fst π q))
  refine ⟨t,pullback.snd π q w,?_⟩
  rw [Set.mem_preimage,P.freeze_eq hr i t w he]
  exact hw

include hr in
theorem meet (hd : DenseRange fun t => (m t).support) (I : Finset (Fin n))
    {U : Set Z} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ z ∈ U, ∀ i ∈ I, ∃ t, P.p i z = (m t).support := by
  induction I using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨z,hz⟩ := hn
    exact ⟨z,hz,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨t,ht⟩ := P.freeze_hits hr hd i ho hn
    obtain ⟨z,hz,h⟩ := ih (ho.preimage (P.freeze hr i t).continuous) ht
    refine ⟨P.freeze hr i t z,hz,fun j hj => ?_⟩
    rw [← Scheme.Hom.comp_apply,P.freeze_p]
    split
    · exact ⟨t,congrArg (m t).hom (Subsingleton.elim _ _)⟩
    · next e => exact h j ((Finset.mem_insert.mp hj).resolve_left e)

theorem eq_mark (z : Z) (a : Fin n → T) (h : ∀ i, P.p i z = (m (a i)).support) :
    z = (P.mark hr a).support := by
  have e : (Z.ptRes z).hom = ((Z.ptRes z).hom ≫ q) ≫ (P.mark hr a).hom := by
    apply P.ext
    · rw [Category.assoc, P.mark_base,Category.comp_id]
    · intro i
      rw [Category.assoc, P.mark_p]
      have hi := hit (hr (a i)) (P.p i) z (h i)
      rw [P.over] at hi
      exact hi
  have hs := Scheme.pt.support_ptRes z
  refine hs.symm.trans ?_
  change (Z.ptRes z).hom (IsLocalRing.closedPoint _) = _
  rw [e]
  exact congrArg (P.mark hr a).hom (Subsingleton.elim
    (((Z.ptRes z).hom ≫ q) (IsLocalRing.closedPoint _)) (IsLocalRing.closedPoint K))

/-- One-factor density suffices for all powers, including the empty power. -/
theorem dense (hd : DenseRange fun t => (m t).support) :
    DenseRange fun z => (P.mark hr z).support := by
  apply dense_iff_inter_open.mpr
  intro U ho hn
  obtain ⟨z,hz,h⟩ := P.meet hr hd Finset.univ ho hn
  choose a ha using fun i => h i (Finset.mem_univ i)
  exact ⟨z,hz,a,(P.eq_mark hr z a ha).symm⟩

theorem product_dense {F : Factor S} {π : F.X ⟶ Sp K} (A : GeoPower π q n)
    (h : ∀ t, (F.m t).hom ≫ π = 𝟙 (Sp K)) (hd : DenseRange fun t => (F.m t).support) :
    DenseRange fun z => ((A.product (F := F) h).w z).support :=
  A.dense h hd

end GeoPower
end
end MSPN

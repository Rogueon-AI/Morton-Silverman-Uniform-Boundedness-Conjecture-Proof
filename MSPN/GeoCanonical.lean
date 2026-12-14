import MSPN.GeoPowerScheme
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials

/-!
# Canonical lines of smooth powers

The relative dimension is computed at every point by induction on the
number of factors. No connectedness of a product is needed.
-/
namespace MSPN.GeoPower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Classical
noncomputable section

variable {X Z : Scheme.{0}} {K : Type} [Field K] {n d : ℕ}
  {π : X ⟶ Sp K} {q : Z ⟶ Sp K} [Smooth π]

theorem exists_canonical (hπ : ∀ x, π.rdim x = d) (n : ℕ) :
    ∃ (W : Scheme.{0}) (r : W ⟶ Sp K) (R : GeoPower π r n),
      Smooth r ∧ (∀ w, r.rdim w = n * d) ∧
      (canonical r).Isomorphic (∏ i, (R.p i).lineMap (canonical π)) := by
  induction n with
  | zero =>
    refine ⟨_,_,zero π,inferInstance,?_,?_⟩
    · intro z
      rw [Scheme.Hom.rdim_of_etale,zero_mul]
    · rw [Finset.prod_of_isEmpty]
      exact canonical_etale _
  | succ n ih =>
    obtain ⟨W,r,R,hs,hr,hi⟩ := ih
    have bc := IsPullback.of_hasPullback π r
    have hd : ConstRdim π := ⟨d,hπ⟩
    have he : ConstRdim r := ⟨n*d,hr⟩
    refine ⟨_,_,R.succ,inferInstance,?_,?_⟩
    · intro z
      rw [Scheme.Hom.rdim_comp,Scheme.Hom.rdim_baseChange bc,hπ,hr,Nat.succ_mul,add_comm]
    · have h := (canonical_comp (hd.baseChange bc) he).trans
        ((canonical_baseChange bc hd).mul (hi.pull (pullback.snd π r)))
      rw [map_prod] at h
      rw [Fin.prod_univ_succ]
      change (canonical (pullback.snd π r ≫ r)).Isomorphic
        ((pullback.fst π r).lineMap (canonical π) *
        ∏ i : Fin n, (pullback.snd π r ≫ R.p i).lineMap (canonical π))
      simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
      exact h

/-- Transfer both the dimension and the canonical line to an arbitrary
model of the categorical power. -/
theorem canonical_data (P : GeoPower π q n) (hπ : ∀ x, π.rdim x = d) :
    Smooth q ∧ (∀ z, q.rdim z = n * d) ∧
    (canonical q).Isomorphic (∏ i, (P.p i).lineMap (canonical π)) := by
  obtain ⟨W,r,R,hs,hr,hi⟩ := exists_canonical hπ n
  let f := (P.iso R).hom
  have hb : f ≫ r = q := P.compare_base R
  have hp (i : Fin n) : f ≫ R.p i = P.p i := P.compare_p R i
  have he : ConstRdim r := ⟨n*d,hr⟩
  refine ⟨?_,?_,?_⟩
  · rw [← hb]
    infer_instance
  · intro z
    rw [← hb,Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,hr,zero_add]
  · have h := (canonical_precomp f he).trans (hi.pull f)
    rw [hb,map_prod] at h
    have hf (i : Fin n) : f.lineMap ((R.p i).lineMap (canonical π)) =
        (P.p i).lineMap (canonical π) := by
      rw [← hp i,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
    simp only [hf] at h
    exact h

theorem smooth_const (P : GeoPower π q n) (hπ : ConstRdim π) :
    Smooth q ∧ ConstRdim q := by
  obtain ⟨d,hd⟩ := hπ
  obtain ⟨hs,hr,_⟩ := P.canonical_data hd
  exact ⟨hs,n*d,hr⟩

theorem canonical_product [IsIntegral X] (P : GeoPower π q n) :
    (canonical q).Isomorphic (∏ i, (P.p i).lineMap (canonical π)) := by
  obtain ⟨_,h⟩ := constRdim π
  exact (P.canonical_data h).2.2

end
end MSPN.GeoPower

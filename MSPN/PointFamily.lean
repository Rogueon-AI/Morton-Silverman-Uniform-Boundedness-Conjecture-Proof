import MSPN.PointImage

/-! # Coordinates on dense families of rational points -/
namespace MSPN.PointClosure
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Projectivization MvPolynomial
open scoped Classical
noncomputable section
attribute [local instance] projectiveZariski
variable {K : Type} [Field K] {q n : ℕ} {Y : Scheme.{0}}

variable (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace (Fin (q+1)))

theorem cont_imagePoints {I : Type} [TopologicalSpace I] (p : I → Y.pt K)
    (h : ∀ i, rational π (p i)) (hc : Continuous fun i => (p i).support) :
    Continuous fun i => point (φ.pt (p i)) := by
  apply inducing_support.continuous_iff.mpr
  exact ((prod.lift π φ).continuous.comp hc).congr
    fun i => congrArg Scheme.pt.support (lift_point π φ _ (h i))

variable [IsClosedImmersion (prod.lift π φ)]

theorem dense_imagePoints {I : Type} (p : I → Y.pt K)
    (h : ∀ i, rational π (p i)) (hd : DenseRange fun i => (p i).support) :
    closure (Set.range fun i => point (φ.pt (p i))) = imagePoints π φ := by
  refine le_antisymm (closure_minimal (Set.range_subset_iff.mpr
    (fun i => mem_imagePoints π φ _ (h i))) (isClosed_imagePoints π φ)) ?_
  rw [inducing_support.closure_eq_preimage_closure_image,← Set.range_comp]
  rintro x ⟨y,hy⟩
  change (prod.lift π φ) y = (pt x).support at hy
  rw [Set.mem_preimage,← hy]
  apply closure_minimal _ (isClosed_closure.preimage (prod.lift π φ).continuous) (hd y)
  rintro _ ⟨i,rfl⟩
  exact subset_closure ⟨i,(congrArg Scheme.pt.support (lift_point π φ _ (h i))).symm⟩

theorem irreducible_imagePoints [IsIntegral Y] {I : Type} (p : I → Y.pt K)
    (h : ∀ i, rational π (p i)) (hd : DenseRange fun i => (p i).support) :
    IsIrreducible (imagePoints π φ) := by
  obtain ⟨i,_⟩ := hd.exists_mem_open isOpen_univ Set.univ_nonempty
  refine ⟨⟨_,mem_imagePoints π φ (p i) (h i)⟩,?_⟩
  intro U V hU hV hu hv
  obtain ⟨U,hoU,rfl⟩ := inducing_support.isOpen_iff.mp hU
  obtain ⟨V,hoV,rfl⟩ := inducing_support.isOpen_iff.mp hV
  obtain ⟨x,⟨u,eu⟩,hx⟩ := hu
  obtain ⟨y,⟨v,ev⟩,hy⟩ := hv
  have a := hoU.preimage (prod.lift π φ).continuous
  have b := hoV.preimage (prod.lift π φ).continuous
  obtain ⟨j,hj⟩ := hd.exists_mem_open (a.inter b) (nonempty_preirreducible_inter a b
    ⟨u,by rw [Set.mem_preimage,eu]; exact hx⟩ ⟨v,by rw [Set.mem_preimage,ev]; exact hy⟩)
  refine ⟨_,mem_imagePoints π φ _ (h j),?_⟩
  change (pt (point (φ.pt (p j)))).support ∈ U ∩ V
  rw [← lift_point π φ _ (h j)]
  exact hj

theorem point_inj {u v : Y.pt K} (hu : rational π u) (hv : rational π v)
    (he : point (φ.pt u) = point (φ.pt v)) : u = v := by
  have h : (prod.lift π φ).pt u = (prod.lift π φ).pt v := by
    rw [lift_point π φ _ hu,lift_point π φ _ hv,he]
  apply Scheme.pt.ext
  rw [← cancel_mono (prod.lift π φ)]
  exact congrArg Scheme.pt.hom h

def induced (f : Y.pt K → Pt K n) (x : Pt K q) : Pt K n :=
  if h : x ∈ imagePoints π φ then f (lift_exists π φ h).choose
  else Projectivization.mk K (fun _ => 1) (Function.ne_iff.mpr ⟨0,one_ne_zero⟩)

theorem induced_eq (f : Y.pt K → Pt K n) (y : Y.pt K) (hy : rational π y) :
    induced π φ f (point (φ.pt y)) = f y := by
  have h := mem_imagePoints π φ y hy
  rw [induced,dite_eq_left h]
  apply congrArg f
  apply point_inj π φ (lift_exists π φ h).choose_spec.1 hy
  rw [(lift_exists π φ h).choose_spec.2,proj_point]

theorem all_image {x : Pt K q} (hx : x ∈ imagePoints π φ) :
    ∃ y : Y.pt K, rational π y ∧ point (φ.pt y) = x := by
  obtain ⟨y,hy,he⟩ := lift_exists π φ hx
  exact ⟨y,hy,by rw [he,point_proj]⟩

end
end MSPN.PointClosure

import MSPN.Multiplication
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.Comparison.Archimedean

/-!
# Extending multipliers by gluing on an integral scheme

The first linear system generates on the entire scheme, even though
its values are observed only on a dense family of field-valued points.
The wedge equations on that family imply equations of global sections.
Choosing a generator in each stalk then produces a regular multiplier
everywhere. No normality or properness hypothesis is needed.
-/
namespace MSPN.SectionGluing
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison OAI.NumberTheory.Transcendence
open scoped Classical
noncomputable section

variable {K I J : Type} [Field K] {X : Scheme.{0}} {M L : X.Line}
    (p : I → X.pt K)

def restrict (s : X.Raw) : I → K := fun i => (p i).eval s

/-- Dense rational points test equality even when the values are
taken in an arbitrary stalkwise framing. -/
theorem ext [IsIntegral X] (dense : DenseRange fun i => (p i).support)
    {s t : X.Raw} (hs : L.Reg s) (ht : L.Reg t)
    (h : restrict p s = restrict p t) : s = t := by
  apply hs.eq_of_atGen_eq ht
  by_contra hn
  have hu : IsUnit (X.atGen (s - t)) := by
    rw [map_sub]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)
  have hne : (X.unitOpen (s - t) : Set X).Nonempty :=
    ⟨genericPoint X,(hs.sub ht).mem_unitOpen.mpr hu⟩
  obtain ⟨_,ho,i,rfl⟩ := dense_iff_inter_open.mp dense _ (X.unitOpen (s-t)).isOpen hne
  have hi := (((hs.sub ht).mem_unitOpen.mp ho).map (p i).evalOs).ne_zero
  apply hi
  change (p i).eval (s - t) = 0
  rw [map_sub,sub_eq_zero]
  exact congrFun h i

/-- An algebraic gluing argument in the stalks. The overlap identity is
used even at points where the second generator vanishes. -/
theorem glue {u w : J → X.Raw} (hu : M.Generates u) (hw : ∀ j, (M * L).Reg (w j))
    (cross : ∀ j k, w j * u k = w k * u j) :
    ∃ f : X.Raw, L.Reg f ∧ ∀ j, u j * f = w j := by
  choose a ha using hu.exists_isUnit
  choose b hb using fun x => (ha x).exists_right_inv
  let f : X.Raw := fun x => w (a x) x * b x
  have eq (j : J) : u j * f = w j := by
    funext x
    have h : w (a x) x * u j x = w j x * u (a x) x := congrFun (cross (a x) j) x
    change u j x * (w (a x) x * b x) = w j x
    rw [← mul_assoc,mul_comm (u j x),h,mul_assoc,hb,mul_one]
  refine ⟨f,fun x => ?_,eq⟩
  have h : (M * L).RegAt x (u (a x) * f) := by rw [eq]; exact hw _ x
  exact h.of_mul (hu.reg (a x) x) (ha x)

/-- Only the multiplications by any generating family need to extend
to sections of the product bundle. -/
theorem extend [IsIntegral X] (dense : DenseRange fun i => (p i).support)
    {u : J → X.Raw} (hu : M.Generates u) {r : I → K}
    (h : ∀ j, ∃ w : X.Raw, (M * L).Reg w ∧ restrict p w = r * restrict p (u j)) :
    ∃ f : X.Raw, L.Reg f ∧ restrict p f = r := by
  choose w hw he using h
  have ev (j : J) (i : I) : (p i).eval (w j) = r i * (p i).eval (u j) := congrFun (he j) i
  have cross (j k : J) : w j * u k = w k * u j := by
    apply ext p dense ((hw j).mul (hu.reg k)) ((hw k).mul (hu.reg j))
    funext i
    simp only [restrict,map_mul,ev,mul_right_comm (r i)]
  obtain ⟨f,hf,eq⟩ := glue hu hw cross
  refine ⟨f,hf,?_⟩
  funext i
  obtain ⟨j,hj⟩ := hu.exists_isUnit (p i).support
  have hn : (p i).eval (u j) ≠ 0 := (hj.map (p i).evalOs).ne_zero
  apply mul_right_cancel₀ hn
  change (p i).eval f * (p i).eval (u j) = _
  rw [mul_comm,← map_mul,eq,ev]

theorem generates {u : J → X.Raw} (hu : M.Generates u) {U : Submodule K (I → K)}
    (mem : ∀ j, restrict p (u j) ∈ U) : GeneratesAtPoints U := by
  intro i
  obtain ⟨j,hj⟩ := hu.exists_isUnit (p i).support
  exact ⟨⟨_,mem j⟩,(hj.map (p i).evalOs).ne_zero⟩

/-- The complete space of sections restricted to the given K-points. -/
def restriction (π : X ⟶ Sp K) (over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id K)
    (L : X.Line) : Submodule K (I → K) where
  carrier := {r | ∃ s : X.Raw, L.Reg s ∧ restrict p s = r}
  zero_mem' := ⟨0,L.reg_zero,funext fun _ => map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨s+t,hs.add ht,funext fun _ => map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨s,hs,rfl⟩
    refine ⟨π.spCoord c * s, hs.left_mul' (π.regAt_spCoord c), ?_⟩
    funext i
    simp only [restrict,map_mul,Scheme.Hom.eval_spCoord,over,RingHom.id_apply,
      Pi.smul_apply,smul_eq_mul]

variable (π : X ⟶ Sp K) (over : ∀ i, (π.pt (p i)).toRingHom = RingHom.id K)

/-- The observed spaces U and W can both be proper subsystems. U must
contain the evaluations of a family generating on the entire scheme,
and W must contain the products. Only V is required to be complete. -/
theorem multiplier_subsystems [IsIntegral X] (dense : DenseRange fun i => (p i).support)
    {U W : Submodule K (I → K)} {u : J → X.Raw} (hu : M.Generates u)
    (mem : ∀ j, restrict p (u j) ∈ U)
    (hw : W ≤ restriction p π over (M * L))
    (prod : ∀ v ∈ restriction p π over L, ∀ s : U, v * s.val ∈ W) :
    MultiplierExtension U W (restriction p π over L) := by
  intro r
  refine ⟨prod r,fun h => extend p dense hu (fun j => ?_)⟩
  exact hw (h ⟨_,mem j⟩)

/-- For the complete product system the product condition follows from
regularity of the factors. -/
theorem multiplier [IsIntegral X] (dense : DenseRange fun i => (p i).support)
    {U : Submodule K (I → K)} {u : J → X.Raw} (hu : M.Generates u)
    (mem : ∀ j, restrict p (u j) ∈ U) (sub : U ≤ restriction p π over M)
    (L : X.Line) :
    MultiplierExtension U (restriction p π over (M * L)) (restriction p π over L) := by
  apply multiplier_subsystems p π over dense hu mem le_rfl
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht⟩
  obtain ⟨w,hw,rfl⟩ := sub ht
  refine ⟨w*s,hw.mul hs,?_⟩
  funext i
  exact (map_mul (p i).eval _ _).trans (mul_comm _ _)

def subsystem (u : J → X.Raw) : Submodule K (I → K) :=
  Submodule.span K (Set.range fun j => restrict p (u j))

theorem multiplier_generated [IsIntegral X] (dense : DenseRange fun i => (p i).support)
    {u : J → X.Raw} (hu : M.Generates u) (L : X.Line) :
    GeneratesAtPoints (subsystem p u) ∧
      MultiplierExtension (subsystem p u) (restriction p π over (M * L)) (restriction p π over L) := by
  have mem (j) : restrict p (u j) ∈ subsystem p u :=
    Submodule.subset_span (Set.mem_range_self _)
  refine ⟨generates p hu mem, multiplier p π over dense hu mem ?_ L⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨u j,hu.reg j,rfl⟩

section Sheaves
variable {A B : X.Modules}

def sectionValue (b : StalkCoordinates A) (s : Γ(A, ⊤)) : I → K :=
  fun i => value b s (p i).hom trivial

def sectionSpace (b : StalkCoordinates A) : Submodule K (I → K) :=
  Submodule.span K (Set.range (sectionValue p b))

def sectionSpan (b : StalkCoordinates A) (s : J → Γ(A, ⊤)) : Submodule K (I → K) :=
  Submodule.span K (Set.range fun j => sectionValue p b (s j))

theorem sectionSpace_eq (e : A ≅ Geometry.Bridge.sheaf M) :
    sectionSpace p (coord e) = restriction p π over M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact ⟨raw e s, raw_reg e s, funext fun i => (value_eq e s (p i) trivial).symm⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨s,rfl⟩ := lift_global e hw
    exact Submodule.subset_span ⟨s,funext fun i => value_eq e s (p i) trivial⟩

include over in
/-- The sheaf-level statement in any chosen stalk coordinates. The
coordinates of the product are induced by the two given presentations.
The space V contains all global sections of the second line bundle. -/
theorem sheaf_multiplier [IsIntegral X] (dense : DenseRange fun i => (p i).support)
    (hA : IsLine A) (hB : IsLine B) (a : StalkCoordinates A) (b : StalkCoordinates B)
    (s : J → Γ(A, ⊤)) (hs : ∀ x : X, ∃ j, Generates A (s j) x trivial) :
    ∃ d : StalkCoordinates (tensor A B), GeneratesAtPoints (sectionSpan p a s) ∧
      MultiplierExtension (sectionSpan p a s) (sectionSpace p d) (sectionSpace p b) := by
  obtain ⟨M,e,rfl⟩ := present_coords hA a
  obtain ⟨L,f,rfl⟩ := present_coords hB b
  have ha : Represents M A := ⟨e⟩
  have hb : Represents L B := ⟨f⟩
  obtain ⟨g⟩ := ha.mul hb
  have hu : M.Generates (fun j => raw e (s j)) := by
    refine ⟨fun j => raw_reg e (s j),fun x => ?_⟩
    obtain ⟨j,hj⟩ := hs x
    exact ⟨j,(raw_generates e (s j) x trivial).mp hj⟩
  have he : sectionSpan p (coord e) s = subsystem p (fun j => raw e (s j)) := by
    unfold sectionSpan subsystem
    exact congrArg (fun t => Submodule.span K (Set.range t))
      (funext fun j => funext fun i => value_eq e (s j) (p i) trivial)
  refine ⟨coord g,?_⟩
  rw [he,sectionSpace_eq p π over g,sectionSpace_eq p π over f]
  exact multiplier_generated p π over dense hu L

end Sheaves

end
end MSPN.SectionGluing

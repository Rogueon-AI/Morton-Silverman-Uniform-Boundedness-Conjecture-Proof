import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Pi
import MSPN.Avoidance

/-!
# Recovering multiplication from two adjacent section spaces

The linear algebra of §12, equations (8) and (9). After choosing local
trivializations at the marked points X, sections are represented by functions.
The identification of all regular multipliers with the complete section
space L is an explicit geometric input to the last part.
-/

namespace MSPN

variable {K X : Type*} [Field K] (U W L : Submodule K (X → K))

/-- Some section is nonvanishing at each point. -/
def GeneratesAtPoints (U : Submodule K (X → K)) : Prop :=
  ∀ x : X, ∃ s : U, s.val x ≠ 0

/-- All the two-by-two minors in (8), linear in the unknown map T. -/
def wedgeRows : (U →ₗ[K] W) →ₗ[K] X → U → U → K where
  toFun T x s t := (T s).val x * t.val x - (T t).val x * s.val x
  map_add' A B := by
    funext x s t
    change ((A s).val x + (B s).val x) * t.val x - ((A t).val x + (B t).val x) * s.val x =
      ((A s).val x * t.val x - (A t).val x * s.val x) +
        ((B s).val x * t.val x - (B t).val x * s.val x)
    rw [add_mul, add_mul, add_sub_add_comm]
  map_smul' c T := by
    funext x s t
    change c * (T s).val x * t.val x - c * (T t).val x * s.val x =
      c * ((T s).val x * t.val x - (T t).val x * s.val x)
    rw [mul_sub, mul_assoc, mul_assoc]

theorem mem_wedge_kernel (T : U →ₗ[K] W) :
    T ∈ LinearMap.ker (wedgeRows U W) ↔
      ∀ (x : X) (s t : U), (T s).val x * t.val x = (T t).val x * s.val x := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x s t
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun h x) s) t)
  · intro h
    funext x s t
    exact sub_eq_zero.mpr (h x s t)

/-- On a base-point-free system the wedge equations characterize
multiplication by a unique scalar function. The output is allowed to vanish. -/
theorem wedge_iff_unique_multiplier (hU : GeneratesAtPoints U) (T : U →ₗ[K] W) :
    T ∈ LinearMap.ker (wedgeRows U W) ↔
      ∃! r : X → K, ∀ (s : U) (x : X), (T s).val x = r x * s.val x := by
  rw [mem_wedge_kernel]
  constructor
  · intro h
    choose v hv using hU
    let r := fun x => (T (v x)).val x / (v x).val x
    have hr (s : U) (x : X) : (T s).val x = r x * s.val x := by
      unfold r
      rw [div_mul_eq_mul_div, h x (v x) s, mul_div_cancel_right₀ _ (hv x)]
    refine ⟨r, hr, ?_⟩
    intro q hq
    funext x
    exact mul_right_cancel₀ (hv x) ((hq (v x) x).symm.trans (hr (v x) x))
  · rintro ⟨r, hr, _⟩ x s t
    rw [hr, hr, mul_assoc, mul_assoc, mul_comm (s.val x)]

/-- The geometric input, after restricting sections to the marked locus.
It includes the extension of regular multipliers to global sections. -/
def MultiplierExtension : Prop :=
  ∀ r : X → K, r ∈ L ↔ ∀ s : U, r * s.val ∈ W

variable {U W L}

/-- Multiplying sections of U by a section of L gives a linear map into W. -/
def sectionProduct (hL : MultiplierExtension U W L) (r : L) : U →ₗ[K] W where
  toFun s := ⟨r.val * s.val, (hL r.val).mp r.property s⟩
  map_add' s t := by
    apply Subtype.ext
    exact mul_add r.val s.val t.val
  map_smul' c s := by
    apply Subtype.ext
    funext x
    exact mul_left_comm (r.val x) c (s.val x)

/-- Multiplication is a linear family of solutions of (8). -/
def sectionToKernel (hL : MultiplierExtension U W L) :
    L →ₗ[K] LinearMap.ker (wedgeRows U W) where
  toFun r := ⟨sectionProduct hL r, (mem_wedge_kernel _ _ _).mpr (by
    intro x s t
    change r.val x * s.val x * t.val x = r.val x * t.val x * s.val x
    rw [mul_assoc, mul_assoc, mul_comm (s.val x)])⟩
  map_add' r q := by
    apply Subtype.ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact add_mul r.val q.val s.val
  map_smul' c r := by
    apply Subtype.ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    exact mul_assoc c (r.val x) (s.val x)

/-- The multiplication lemma of §12, with the extension input explicit. -/
noncomputable def multiplicationEquiv (hU : GeneratesAtPoints U)
    (hL : MultiplierExtension U W L) : L ≃ₗ[K] LinearMap.ker (wedgeRows U W) :=
  LinearEquiv.ofBijective (sectionToKernel hL) (by
    constructor
    · intro r q h
      apply Subtype.ext
      funext x
      obtain ⟨s, hs⟩ := hU x
      exact mul_right_cancel₀ hs
        (congrArg (fun T : LinearMap.ker (wedgeRows U W) => (T.val s).val x) h)
    · intro T
      obtain ⟨r, hr, _⟩ := (wedge_iff_unique_multiplier U W hU T.val).mp T.property
      have hmem : r ∈ L := by
        apply (hL r).mpr
        intro s
        have he : (T.val s).val = r * s.val := funext (hr s)
        rw [← he]
        exact (T.val s).property
      refine ⟨⟨r, hmem⟩, ?_⟩
      apply Subtype.ext
      apply LinearMap.ext
      intro s
      exact Subtype.ext (funext fun x => (hr s x).symm))

theorem recovered_section_eval (hU : GeneratesAtPoints U) (hL : MultiplierExtension U W L)
    (T : LinearMap.ker (wedgeRows U W)) (s : U) (x : X) :
    (T.val s).val x = ((multiplicationEquiv hU hL).symm T).val x * s.val x := by
  exact congrArg (fun A : LinearMap.ker (wedgeRows U W) => (A.val s).val x)
    ((multiplicationEquiv hU hL).apply_symm_apply T).symm

/-- When the wedge equations have closed zero sets, finitely many marked
points suffice for the exact kernel. Its dimension is the dimension of L. -/
theorem finite_marked_wedge_kernel [TopologicalSpace X] {M : Set X}
    [FiniteDimensional K (U →ₗ[K] W)] (hM : Dense M)
    (hclosed : ∀ T : U →ₗ[K] W, IsClosed {x | wedgeRows U W T x = 0})
    (hU : GeneratesAtPoints U) (hL : MultiplierExtension U W L) :
    ∃ S : Finset M,
      let V := ⨅ x ∈ S, LinearMap.ker ((LinearMap.proj x.val).comp (wedgeRows U W))
      V = LinearMap.ker (wedgeRows U W) ∧ Module.finrank K V = Module.finrank K L := by
  let rows (x : X) : (U →ₗ[K] W) →ₗ[K] U → U → K :=
    (LinearMap.proj x).comp (wedgeRows U W)
  obtain ⟨S, hS⟩ := exists_finite_marked_kernel (K := K) (E := U →ₗ[K] W)
    (F := U → U → K) hM rows hclosed
  have hall : (⨅ x : X, LinearMap.ker (rows x)) = LinearMap.ker (wedgeRows U W) := by
    ext T
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun h => funext h, fun h x => congrFun h x⟩
  refine ⟨S, hS.trans hall, ?_⟩
  change Module.finrank K ↥(⨅ x ∈ S, LinearMap.ker (rows x.val)) = _
  rw [hS, hall]
  exact (multiplicationEquiv hU hL).finrank_eq.symm

/-- Equation (9). Any basis of the kernel recovers a single basis of L.
At a given point the chosen nonzero section value and the lift scale c
give one common nonzero factor for every coordinate. -/
theorem recovered_basis_coordinates {ι : Type*} (hU : GeneratesAtPoints U)
    (hL : MultiplierExtension U W L) (hgen : GeneratesAtPoints L)
    (b : Module.Basis ι K (LinearMap.ker (wedgeRows U W))) :
    ∃ e : Module.Basis ι K L, ∀ (x : X) (s : U), s.val x ≠ 0 → ∀ c : K, c ≠ 0 →
      (fun i => (e i).val x) ≠ 0 ∧ c * s.val x ≠ 0 ∧
        (fun i => c * ((b i).val s).val x) = (c * s.val x) • (fun i => (e i).val x) := by
  let e := b.map (multiplicationEquiv hU hL).symm
  refine ⟨e, ?_⟩
  intro x s hs c hc
  refine ⟨?_, mul_ne_zero hc hs, ?_⟩
  · intro h
    obtain ⟨r, hr⟩ := hgen x
    let ev : L →ₗ[K] K := (LinearMap.proj x).comp L.subtype
    have he : ev = 0 := e.ext fun i => congrFun h i
    exact hr (LinearMap.congr_fun he r)
  · funext i
    change c * ((b i).val s).val x = c * s.val x * (e i).val x
    rw [recovered_section_eval hU hL, mul_assoc, mul_comm (s.val x)]
    rfl

end MSPN

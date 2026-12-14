-- Modified from openai/math for Lean 4.36.0 and the pinned Mathlib revision.
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-! # Support of elements in a free abelian group and maps -/

@[expose] public section
noncomputable section

namespace FreeAddCommGroup
variable {X Y : Type*}

lemma sum_support (a : FreeAddCommGroup X) :
    ∑ x ∈ a.support, coeff x a • of x = a := by
  exact Finsupp.toFreeAddCommGroup_toFinsupp a

lemma coeff_ext {a b : FreeAddCommGroup X} (h : ∀ x, coeff x a = coeff x b) : a = b :=
  (equivFinsupp X).injective (Finsupp.ext h)

lemma coeff_map_of_injective {f : X → Y} (hf : Function.Injective f)
    (a : FreeAddCommGroup X) (x : X) :
    coeff (f x) (map f a) = coeff x a := by
  classical
  induction a using FreeAddCommGroup.induction_on <;> simp [*, coeff_of, map_of_apply, hf.eq_iff]

lemma map_injective {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro a b e
  refine coeff_ext (fun x ↦ ?_)
  rw [← coeff_map_of_injective hf, ← coeff_map_of_injective hf b, e]

lemma of_mem_support_map (f : X → Y) (a : FreeAddCommGroup X) (y : Y)
    (hy : y ∈ (map f a).support) : ∃ x ∈ a.support, f x = y := by
  classical
  by_contra! hn
  apply (mem_support_iff ..).mp hy
  rw [← sum_support a, map_sum, map_sum]
  exact Finset.sum_eq_zero (fun x hx ↦ by simp [map_of_apply, coeff_of, Ne.symm (hn x hx)])

lemma mem_range_map (f : X → Y) (b : FreeAddCommGroup Y) :
    (∃ a, map f a = b) ↔ ∀ y ∈ b.support, ∃ x, f x = y := by
  constructor
  · rintro ⟨a,rfl⟩ y hy
    obtain ⟨x,_,e⟩ := of_mem_support_map f a y hy
    exact ⟨x,e⟩
  · intro h
    choose g hg using h
    refine ⟨∑ y ∈ b.support.attach, coeff y.val b • of (g y.val y.prop), ?_⟩
    simp_rw [map_sum, map_zsmul, map_of_apply, hg]
    exact (b.support.sum_attach (fun y ↦ coeff y b • of y)).trans (sum_support b)

end FreeAddCommGroup

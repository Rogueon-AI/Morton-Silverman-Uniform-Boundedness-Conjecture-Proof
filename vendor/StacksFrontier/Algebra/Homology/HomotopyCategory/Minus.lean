module

public import Mathlib.Algebra.Homology.CochainComplexMinus
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import StacksCore.Tactic.StacksAttribute
public import StacksCore.Tactic.EgaSgaAttribute

/-!
# Bounded above cochain complexes

Let `C` be a category with zero morphisms. A `ℤ`-indexed cochain complex `K` over `C`
is *bounded above* when `Kⁿ = 0` for all `n ≫ 0`, that is, when there is an integer `n`
with `K.IsStrictlyLE n`. Mathlib provides this property of objects, `CochainComplex.minus`,
as the mirror image of `CochainComplex.plus` (bounded below), together with the full
subcategory `CochainComplex.Minus C` (`Mathlib.Algebra.Homology.CochainComplexMinus`).
This file records the Stacks, EGA and SGA references on those declarations.

Writing `Comp(C) = CochainComplex C ℤ` for the category of cochain complexes and
`K(C) = HomotopyCategory C (ComplexShape.up ℤ)` for the category with the same objects and
homotopy classes of maps of complexes as morphisms, the bounded variants are expressed as follows:

* `Comp⁺(C)`, `Comp⁻(C)` and `Compᵇ(C)` are the full subcategories of `Comp(C)` cut out
  by `CochainComplex.plus C`, `CochainComplex.minus C` and `CochainComplex.bounded C`
  (the last in `StacksFrontier.Algebra.Homology.HomotopyCategory.Triangulated`); they are
  `CochainComplex.Plus C`, `CochainComplex.Minus C` and `CochainComplex.Bounded C`.
* `K⁺(C)`, `K⁻(C)` and `Kᵇ(C)` are the full subcategories of `K(C)` cut out by the strict
  images of those three properties along `HomotopyCategory.quotient C (ComplexShape.up ℤ)`;
  these are `HomotopyCategory.plus C`, `HomotopyCategory.minus C` and
  `HomotopyCategory.bounded C`, with full subcategories `HomotopyCategory.Plus C`,
  `HomotopyCategory.Minus C` and `HomotopyCategory.Bounded C`.

## References

* [Stacks, Tag 013H]
-/

@[expose] public section

add_to_stacks 013H "(3) bounded above complexes" CochainComplex.minus
add_to_ega "0 11.2.1" "bounded above" CochainComplex.minus
add_to_sga "4½ Etat_0 1.2.3" "bounded-above complexes" CochainComplex.minus
add_to_stacks 013H "(5) Comp⁻(A), the full subcategory of bounded above complexes"
  CochainComplex.Minus
add_to_ega "0 11.2.1" "bounded above" CochainComplex.Minus

end

module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# The differential and the inclusion of a stupid truncation

Let `e : c.Embedding c'` be an embedding of complex shapes and `K` a homological complex of
shape `c'`. The stupid truncation `K.stupidTrunc e` agrees with `K` in the degrees in the image
of `e` and vanishes elsewhere. Mathlib provides the inclusion `HomologicalComplex.ιStupidTrunc`
(when `e` is `IsTruncGE`) and the projection `HomologicalComplex.πStupidTrunc` (when `e` is
`IsTruncLE`); this file reads the differential, the inclusion and the projection through
`stupidTruncXIso`.

## Main results

* `HomologicalComplex.stupidTrunc_d_eq`: the differential of `K.stupidTrunc e` between two
  degrees in the image of `e` is that of `K`, read through `stupidTruncXIso`.
* `HomologicalComplex.ιStupidTrunc_f_eq`: in a degree in the image of `e`, the inclusion
  `K.stupidTrunc e ⟶ K` is `stupidTruncXIso`.
* `HomologicalComplex.πStupidTrunc_f_eq`: in a degree in the image of `e`, the projection
  `K ⟶ K.stupidTrunc e` is the inverse of `stupidTruncXIso`.
-/

@[expose] public section

open CategoryTheory Category Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c') (e : c.Embedding c')

/-- The differential of a stupid truncation, read through `stupidTruncXIso`. -/
lemma stupidTrunc_d_eq [e.IsRelIff] {i j : ι} {i' j' : ι'} (hi : e.f i = i')
    (hj : e.f j = j') :
    (K.stupidTrunc e).d i' j' = (K.stupidTruncXIso e hi).hom ≫ K.d i' j' ≫
      (K.stupidTruncXIso e hj).inv := by
  subst hi hj
  rw [stupidTruncXIso_rfl, stupidTruncXIso_rfl]
  exact (K.restriction e).extend_d_eq e rfl rfl

/-- In a degree `i' = e.f i`, the inclusion of the stupid truncation is `stupidTruncXIso`. -/
lemma ιStupidTrunc_f_eq [e.IsTruncGE] {i : ι} {i' : ι'} (hi' : e.f i = i') :
    (K.ιStupidTrunc e).f i' = (K.stupidTruncXIso e hi').hom := by
  subst hi'
  rw [ιStupidTrunc_f, ιStupidTruncf_eq, stupidTruncXIso_rfl]

/-- In a degree `i' = e.f i`, the projection onto the stupid truncation is the inverse of
`stupidTruncXIso`. -/
lemma πStupidTrunc_f_eq [e.IsTruncLE] {i : ι} {i' : ι'} (hi' : e.f i = i') :
    (K.πStupidTrunc e).f i' = (K.stupidTruncXIso e hi').inv := by
  subst hi'
  rw [πStupidTrunc_f, πStupidTruncf_eq, stupidTruncXIso_rfl]

end HomologicalComplex

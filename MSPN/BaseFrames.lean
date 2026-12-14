import MSPN.BaseChart

/-!
# Local frames and the adjunction of restriction

The section of a line in its trivialization represents evaluation into
sheaves supported on that open. This characterization is preserved by
the left adjoint defining pullback of a module.
-/
namespace MSPN.BaseSections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OAI.NumberTheory.Vojta TopologicalSpace SheafOfModules
open scoped Classical
noncomputable section

variable {X Y : Scheme.{0}} {M : X.Modules} {U : X.Opens}

abbrev On (U : X.Opens) := SheafOfModules.{0} (X.ringCatSheaf.over U)

abbrev pt (U : X.Opens) : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))

abbrev atPt (P : On U) := (P.val.obj (pt U) : Type)

abbrev toObj (W : (Over U)ᵒᵖ) : pt U ⟶ W :=
  (Over.homMk W.unop.hom (by simp)).op

theorem evalSections (P : On U) :
    Function.Bijective (fun x : P.sections => (x.val (pt U) : atPt P)) := by
  constructor
  · intro x y h
    apply PresheafOfModules.sections_ext
    intro W
    rw [← x.property (toObj W),← y.property (toObj W)]
    exact congrArg _ h
  · intro t
    let z : P.sections := PresheafOfModules.sectionsMk
      (fun W => P.val.map (toObj W) t) (by
        intro V W f
        change P.val.presheaf.map f (P.val.presheaf.map _ t) = P.val.presheaf.map _ t
        rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
        congr 2)
    refine ⟨z,?_⟩
    change P.val.presheaf.map (toObj (pt U)) t = t
    have he : toObj (pt U) = 𝟙 _ := by apply Quiver.Hom.unop_inj; ext; rfl
    rw [he]
    exact ConcreteCategory.congr_hom (P.val.presheaf.map_id _) t

theorem evalUnit (P : On U) :
    Function.Bijective (fun φ : unit (X.ringCatSheaf.over U) ⟶ P =>
      (φ.val.app (pt U) (1 : Γ(X,U)) : atPt P)) :=
  (evalSections P).comp (P.unitHomEquiv.bijective)

theorem evalFrame (e : unit (X.ringCatSheaf.over U) ≅ over M U) (P : On U) :
    Function.Bijective (fun φ : over M U ⟶ P =>
      (φ.val.app (pt U) (e.hom.val.app (pt U) (1 : Γ(X,U))) : atPt P)) :=
  (evalUnit P).comp (Iso.homCongr e.symm (Iso.refl P)).bijective

abbrev frameElt (e : unit (X.ringCatSheaf.over U) ≅ over M U) : Γ(M,U) :=
  e.hom.val.app (pt U) (1 : Γ(X,U))

theorem bijective_coord (e : unit (X.ringCatSheaf.over U) ≅ over M U) :
    Function.Bijective (fun r : Γ(X,U) =>
      r • frameElt e) := by
  have h : Function.Bijective (fun r : Γ(X,U) => (e.hom.val.app (pt U) r : Γ(M,U))) := by
    have hf : Function.LeftInverse
        (fun s : Γ(M,U) => (e.inv.val.app (pt U) s : Γ(X,U)))
        (fun r : Γ(X,U) => (e.hom.val.app (pt U) r : Γ(M,U))) :=
      fun r => congrArg (fun f => f.val.app (pt U) r) e.hom_inv_id
    have hg : Function.RightInverse
        (fun s : Γ(M,U) => (e.inv.val.app (pt U) s : Γ(X,U)))
        (fun r : Γ(X,U) => (e.hom.val.app (pt U) r : Γ(M,U))) :=
      fun s => congrArg (fun f => f.val.app (pt U) s) e.inv_hom_id
    exact ⟨hf.injective,hg.surjective⟩
  convert! h using 1
  funext r
  have hr := (e.hom.val.app (pt U)).hom.map_smul (r : (X.ringCatSheaf.over U).obj.obj (pt U))
    (1 : Γ(X,U))
  exact (hr.symm.trans (congrArg (fun x : Γ(X,U) => e.hom.val.app (pt U) x) (mul_one r)))

abbrev adjOver (U : X.Opens) :
    overFunctor.{0} X.ringCatSheaf U ⊣ pushforward.{0} (pushforwardOver (R := X.ringCatSheaf) U) :=
  overPushforwardOverAdj _

abbrev extend (P : On U) : X.Modules :=
  (pushforward (pushforwardOver (R := X.ringCatSheaf) U)).obj P

theorem over_bijective (P : X.Modules) (hP : IsIso ((adjOver U).unit.app P)) :
    Function.Bijective (fun φ : M ⟶ P => φ.over U) := by
  let δ : P ⟶ extend (over P U) := (adjOver U).unit.app P
  have : IsIso δ := hP
  have h : Function.Bijective (fun φ : M ⟶ P => φ ≫ δ) :=
    ⟨fun _ _ he => (cancel_mono _).mp he, fun ψ =>
      ⟨ψ ≫ inv δ, by simp⟩⟩
  refine (((adjOver U).homEquiv M (over P U)).bijective.of_comp_iff' _).mp ?_
  convert! h using 1
  funext φ
  exact ((adjOver U).unit.naturality φ).symm

private theorem star_iso (g : Y ⟶ X) (U W : X.Opens) :
    IsIso ((Over.star (g ⁻¹ᵁ U)).map
      ((Opens.map g.base).map (Limits.prod.snd : U ⨯ W ⟶ W))) := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (Over.forget _) ?_ inferInstance
  have h : ((g ⁻¹ᵁ U) ⨯ (g ⁻¹ᵁ W)) ≤ g ⁻¹ᵁ (U ⨯ W) := by
    intro y hy
    have hl : g y ∈ U := (Limits.prod.fst : (g ⁻¹ᵁ U) ⨯ (g ⁻¹ᵁ W) ⟶ g ⁻¹ᵁ U).le hy
    have hr : g y ∈ W := (Limits.prod.snd : (g ⁻¹ᵁ U) ⨯ (g ⁻¹ᵁ W) ⟶ g ⁻¹ᵁ W).le hy
    exact (Limits.prod.lift (homOfLE (inf_le_left : U ⊓ W ≤ U))
      (homOfLE (inf_le_right : U ⊓ W ≤ W))).le ⟨hl,hr⟩
  exact ⟨Limits.prod.lift Limits.prod.fst (homOfLE h),
    Subsingleton.elim _ _,Subsingleton.elim _ _⟩

theorem supported_push (g : Y ⟶ X) (P : On (g ⁻¹ᵁ U)) :
    IsIso ((adjOver U).unit.app ((Scheme.Modules.pushforward g).obj (extend P))) := by
  let J := (Scheme.Modules.pushforward g).obj (extend P)
  let δ : J ⟶ extend (over J U) := (adjOver U).unit.app J
  change IsIso δ
  refine @isIso_of_reflects_iso _ _ _ _ _ _ δ (Scheme.Modules.toPresheaf X) ?_ inferInstance
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro W
  let j := (Over.star (g ⁻¹ᵁ U)).map
    ((Opens.map g.base).map (Limits.prod.snd : U ⨯ W.unop ⟶ W.unop))
  have : IsIso j := star_iso _ _ _
  exact inferInstanceAs (IsIso (P.val.presheaf.map j.op))

theorem counit_eval (P : On U) :
    Function.Bijective (fun t : Γ(extend P,U) =>
      (((adjOver U).counit.app P).val.app (pt U) t : atPt P)) := by
  let j := (Over.forgetAdjStar U).unit.app (pt U).unop
  have : IsIso j := by
    refine @isIso_of_reflects_iso _ _ _ _ _ _ j (Over.forget U) ?_ inferInstance
    exact ⟨Limits.prod.snd,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  exact ConcreteCategory.bijective_of_isIso (P.val.presheaf.map j.op)

theorem evalSupported (e : unit (X.ringCatSheaf.over U) ≅ over M U)
    (P : X.Modules) (hP : IsIso ((adjOver U).unit.app P)) :
    Function.Bijective (fun φ : M ⟶ P => φ.app U (frameElt e)) :=
  (evalFrame e (over P U)).comp (over_bijective P hP)

abbrev pullArrow (g : Y ⟶ X) (M : X.Modules) :
    M ⟶ (Scheme.Modules.pushforward g).obj ((Scheme.Modules.pullback g).obj M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M

theorem pullEval (g : Y ⟶ X) (e : unit (X.ringCatSheaf.over U) ≅ over M U)
    (P : On (g ⁻¹ᵁ U)) :
    Function.Bijective (fun φ : over ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U) ⟶ P =>
      (φ.val.app (pt (g ⁻¹ᵁ U)) (app (pullArrow g M) U (frameElt e)) : atPt P)) := by
  let V := g ⁻¹ᵁ U
  let N := (Scheme.Modules.pullback g).obj M
  let J := extend P
  let F := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M J
  let E := (adjOver V).homEquiv N P
  have h := (counit_eval P).comp ((evalSupported e _ (supported_push g P)).comp
    (F.bijective.comp E.bijective))
  change Function.Bijective (fun φ : over N V ⟶ P =>
    ((E.symm (E φ)).val.app (pt V) (app (pullArrow g M) U (frameElt e)) : atPt P)) at h
  simpa only [Equiv.symm_apply_apply] using h

theorem pullFrame (g : Y ⟶ X) (e : unit (X.ringCatSheaf.over U) ≅ over M U) :
    Frame (pullArrow g M) U := by
  let V := g ⁻¹ᵁ U
  let N := (Scheme.Modules.pullback g).obj M
  let t : Γ(N,V) := app (pullArrow g M) U (frameElt e)
  obtain ⟨π,hπ⟩ := (evalUnit (over N V)).2 t
  have h : IsIso π := by
    apply (isIso_iff_coyoneda_map_bijective π).mpr
    intro P
    refine ((evalUnit P).of_comp_iff' _).mp ?_
    change Function.Bijective (fun φ : over N V ⟶ P =>
      (φ.val.app (pt V) (π.val.app (pt V) (1 : Γ(Y,V))) : atPt P))
    change π.val.app (pt V) (1 : Γ(Y,V)) = t at hπ
    rw [hπ]
    exact pullEval g e P
  refine ⟨frameElt e,bijective_coord e,?_⟩
  change Function.Bijective (fun r : Γ(Y,V) => r • t)
  have ht : frameElt (asIso π) = t := hπ
  rw [← ht]
  exact bijective_coord _

theorem smaller (e : unit (X.ringCatSheaf.over U) ≅ over M U)
    {V : X.Opens} (i : V ⟶ U) :
    Nonempty (unit (X.ringCatSheaf.over V) ≅ over M V) :=
  ⟨(overMapUnitIso (R := X.ringCatSheaf) i).symm ≪≫
    (overMap X.ringCatSheaf i).mapIso e ≪≫ (overFunctorMap (R := X.ringCatSheaf) i).symm.app M⟩

end
end MSPN.BaseSections

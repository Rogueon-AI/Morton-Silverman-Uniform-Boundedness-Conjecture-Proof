import MS.Interpolation
import MS.Sample
import MS.Northcott

/-! Projective points, the action of changes of coordinates, and the
attained minimum of the absolute coefficient height in the rational orbit. -/
namespace Morton
open MortBasis Interpolation Height NumberField
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {d : ℕ}

/-- Finite points are represented by (x,1), infinity by (1,0). -/
def lift : Option K → K × K
  | none => (1,0)
  | some x => (x,1)

def project (v : K × K) : Option K := if v.2 = 0 then none else some (v.1/v.2)

lemma lift_ne (x : Option K) : lift x ≠ (0,0) := by cases x <;> simp [lift]

lemma lift_distinct (S : Finset (Option K)) : Distinct S lift := by
  refine ⟨fun i _ => lift_ne i, ?_⟩
  intro i _ j _ hij
  cases i <;> cases j <;> simp_all [lift,wedge,sub_eq_zero]

lemma project_lift (x : Option K) : project (lift x) = x := by
  cases x <;> simp [lift,project]

lemma wedge_project (v : K × K) : wedge (lift (project v)) v = 0 := by
  unfold project
  split
  · simp_all [lift,wedge]
  · simp_all [lift,wedge]

lemma project_scale {u v : K × K} {c : K} (hc : c ≠ 0)
    (h : u.1 = c*v.1) (h' : u.2 = c*v.2) : project u = project v := by
  simp [project,h,h',hc,mul_div_mul_left]

lemma project_comp {n : ℕ} {F : K × K → K × K}
    (hf : Form n (fun P => (F P).1)) (hg : Form n (fun P => (F P).2))
    {v : K × K} (hv : v ≠ (0,0)) :
    project (F (lift (project v))) = project (F v) := by
  obtain ⟨c,h₁,h₂⟩ := proportional hv (wedge_project v)
  have hc : c ≠ 0 := by
    intro h
    exact lift_ne (project v) (Prod.ext (h₁.trans (by rw [h,zero_mul]))
      (h₂.trans (by rw [h,zero_mul])))
  exact project_scale (pow_ne_zero n hc)
    (form_homogeneous hf c _ _ h₁ h₂) (form_homogeneous hg c _ _ h₁ h₂)

def Presentation.action (F : Presentation K d) (x : Option K) := project (F.F (lift x))

lemma act_ne (M : Change K) {v : K × K} (hv : v ≠ (0,0)) : M.act v ≠ (0,0) := by
  intro h
  apply hv
  rw [← M.back_act v,h]
  simp [Change.back]

lemma back_ne (M : Change K) {v : K × K} (hv : v ≠ (0,0)) : M.back v ≠ (0,0) := by
  intro h
  apply hv
  rw [← M.act_back v,h]
  simp [Change.act]

def coordinate (M : Change K) : Option K ≃ Option K where
  toFun p := project (M.act (lift p))
  invFun p := project (M.back (lift p))
  left_inv p := by
    dsimp only
    rw [project_comp (F := M.back) (Form.linear _ _) (Form.linear _ _)
      (act_ne M (lift_ne p)), M.back_act, project_lift]
  right_inv p := by
    dsimp only
    rw [project_comp (F := M.act) (Form.linear _ _) (Form.linear _ _)
      (back_ne M (lift_ne p)), M.act_back, project_lift]

lemma conjugation (F : Presentation K d) (M : Change K) (x : Option K) :
    coordinate M (F.action x) = project (M.conjugate F.F (lift (coordinate M x))) := by
  change project (M.act (lift (project (F.F (lift x))))) =
    project (M.conjugate F.F (lift (project (M.act (lift x)))))
  have hf := M.conjugate_forms (F := F.F) F.fst F.snd
  rw [project_comp (F := M.act) (Form.linear _ _) (Form.linear _ _)
    (F.sylvester.nonzero (lift_ne x)), project_comp hf.1 hf.2 (act_ne M (lift_ne x))]
  simp [Change.conjugate, M.back_act]

variable [NumberField K]

lemma projective_values {ι : Type} [Fintype ι] (B : ℝ) :
    {r : ℝ | ∃ x : ι → K, logHeight x = r ∧ r ≤ B}.Finite := by
  let U := {x : K | logHeight₁ x ≤ B}
  have hu : U.Finite := NumberField.finite_setOfPred_logHeight₁_le K B
  let _ := hu.fintype
  let val := fun f : ι → U => logHeight (fun j => (f j).val)
  apply (Set.finite_range val |>.insert (logHeight (0 : ι → K))).subset
  rintro r ⟨x,rfl,hx⟩
  by_cases hz : x = 0
  · exact Or.inl (by rw [hz])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  change x i ≠ 0 at hi
  have h (j : ι) : x j / x i ∈ U := by
    change logHeight₁ _ ≤ B
    rw [logHeight₁_div_eq_logHeight]
    have he : ![x j,x i] = x ∘ ![j,i] := by ext k; fin_cases k <;> rfl
    rw [he]
    exact (logHeight_comp_le _ _).trans hx
  refine Or.inr ⟨fun j => ⟨_, h j⟩, ?_⟩
  change logHeight (fun j => x j / x i) = logHeight x
  simpa only [Pi.smul_def, smul_eq_mul,div_eq_mul_inv,mul_comm] using
    logHeight_smul_eq_logHeight x (inv_ne_zero hi)

abbrev CoeffIndex (d : ℕ) := Bool × Fin (d+1)
def coeffVector (d : ℕ) (a b : ℕ → K) (k : CoeffIndex d) :=
  if k.1 then b k.2 else a k.2

def coefficientHeight (d : ℕ) (a b : ℕ → K) :=
  logHeight (coeffVector d a b) / (Module.finrank ℚ K : ℝ)

structure Minimizer (F : Presentation K d) where
  M : Change K
  a : ℕ → K
  b : ℕ → K
  rep : pair d a b = M.conjugate F.F
  minimal : ∀ (N : Change K) (a' b' : ℕ → K), pair d a' b' = N.conjugate F.F →
    coefficientHeight d a b ≤ coefficientHeight d a' b'

theorem minimizer (F : Presentation K d) : Nonempty (Minimizer F) := by
  let I : Change K := ⟨1,0,0,1,by simp⟩
  obtain ⟨u,v,hv⟩ := I.conjugate_coefficients (F := F.F) F.fst F.snd
  let B := logHeight (coeffVector d u v)
  let V := {r : ℝ | (∃ (N : Change K) (a b : ℕ → K), pair d a b = N.conjugate F.F ∧
    logHeight (coeffVector d a b) = r) ∧ r ≤ B}
  have hV : V.Finite := by
    apply (projective_values (K := K) (ι := CoeffIndex d) B).subset
    rintro r ⟨⟨_,a,b,_,he⟩,hb⟩
    exact ⟨_,he,hb⟩
  have hn : V.Nonempty := ⟨B,⟨I,u,v,hv,rfl⟩,le_rfl⟩
  obtain ⟨r,⟨⟨M,a,b,hr,he⟩,hb⟩,hm⟩ := Set.exists_min_image V id hV hn
  refine ⟨M,a,b,hr,?_⟩
  intro N x y hy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [he]
  rcases le_total (logHeight (coeffVector d x y)) B with h | h
  · exact hm _ ⟨⟨N,x,y,hy,rfl⟩,h⟩
  · exact hb.trans h

def Minimizer.height {F : Presentation K d} (M : Minimizer F) :=
  1 + coefficientHeight d M.a M.b

theorem Minimizer.one_le {F : Presentation K d} (M : Minimizer F) : 1 ≤ M.height :=
  le_add_of_nonneg_right (div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))

end
end Morton

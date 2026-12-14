import MS.Concrete
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-! Descent through a subfield. The coefficients may have been multiplied
by an element of the larger field. -/
namespace Morton.Transfer
open MortBasis MortAbsolute NumberField Finset Interpolation Local.Vandermonde
noncomputable section
open scoped Classical
variable {E K : Type} [Field E] [Field K] [Algebra E K] {d n : ℕ}

def up (K : Type) [Field K] [Algebra E K] (Y : E × E) : K × K :=
  (algebraMap E K Y.1, algebraMap E K Y.2)

def times (c : K) (Y : K × K) : K × K := (c * Y.1, c * Y.2)

lemma up_ne (K : Type) [Field K] [Algebra E K] {Y : E × E} (h : Y ≠ (0,0)) :
    up K Y ≠ (0,0) := by
  simp [up, Prod.ext_iff] at h ⊢
  exact h

lemma up_wedge (K : Type) [Field K] [Algebra E K] (Y Z : E × E) :
    wedge (up K Y) (up K Z) = algebraMap E K (wedge Y Z) := by simp [up,wedge]

lemma up_pair (K : Type) [Field K] [Algebra E K] (d : ℕ) (a b : ℕ → E) (Y : E × E) :
    up K (pair d a b Y) = pair d (algebraMap E K ∘ a) (algebraMap E K ∘ b) (up K Y) := by
  simp [up, pair, comb, mono, map_sum]

lemma form_up (K : Type) [Field K] [Algebra E K] {g : E × E → E} (hg : Form n g) :
    ∃ G : K × K → K, Form n G ∧ ∀ Y, G (up K Y) = algebraMap E K (g Y) := by
  induction n generalizing g with
  | zero =>
    obtain ⟨c,hc⟩ := hg
    exact ⟨fun _ => algebraMap E K c,⟨_,fun _ => rfl⟩,fun y => by rw [hc]⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,he⟩ := hg
    obtain ⟨A,hA,u⟩ := ih ha
    obtain ⟨B,hB,v⟩ := ih hb
    refine ⟨fun p => p.1*A p + p.2*B p,⟨A,B,hA,hB,fun _ => rfl⟩,?_⟩
    intro y
    dsimp only
    rw [he,u,v,map_add,map_mul,map_mul]
    rfl

lemma form_down (π : K →ₗ[E] E) {G : K × K → K} (hG : Form n G) :
    Form n (fun Y : E × E => π (G (up K Y))) := by
  induction n generalizing G with
  | zero =>
    obtain ⟨c,hc⟩ := hG
    exact ⟨π c,fun _ => by simp only [hc]⟩
  | succ n ih =>
    obtain ⟨A,B,hA,hB,he⟩ := hG
    refine ⟨_,_,ih hA,ih hB,?_⟩
    intro y
    dsimp only
    rw [he,map_add]
    simp only [up,← Algebra.smul_def,map_smul,smul_eq_mul]

/-- Project the large-field Bezout identity using an E-linear retraction. -/
theorem sylvester_down {F : E × E → E × E} {G : K × K → K × K}
    (hs : Sylvester n G) {c : K} (hc : c ≠ 0)
    (he : ∀ Y, up K (F Y) = times c (G (up K Y))) : Sylvester n F := by
  let j := Algebra.linearMap E K
  obtain ⟨π,hπ⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E K).injective)
  have ret (y : E) : π (algebraMap E K y) = y := LinearMap.congr_fun hπ y
  intro f hf
  obtain ⟨g,hg,hg'⟩ := form_up K hf
  obtain ⟨a,b,ha,hb,h⟩ := hs g hg
  refine ⟨_,_,form_down π (ha.scale c⁻¹),form_down π (hb.scale c⁻¹),?_⟩
  intro y
  have h₁ : algebraMap E K (F y).1 = c * (G (up K y)).1 := congrArg Prod.fst (he y)
  have h₂ : algebraMap E K (F y).2 = c * (G (up K y)).2 := congrArg Prod.snd (he y)
  have eqn : algebraMap E K (f y) =
      (F y).1 • (c⁻¹ * a (up K y)) + (F y).2 • (c⁻¹ * b (up K y)) := by
    rw [← hg',h, Algebra.smul_def,Algebra.smul_def,h₁,h₂,
      mul_mul_mul_comm c _ c⁻¹ _,mul_inv_cancel₀ hc,one_mul,
      mul_mul_mul_comm c _ c⁻¹ _,mul_inv_cancel₀ hc,one_mul]
  have eq := congrArg π eqn
  rw [ret,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
  exact eq

lemma extend_zero [CharZero K] {g : K × K → K} (hg : Form n g)
    (h : ∀ Y : E × E, g (up K Y) = 0) : ∀ y, g y = 0 := by
  apply roots (nodes_distinct (n+1)) hg (by simp)
  intro i _
  simpa [up,nodes] using h (i,1)

lemma nonconstant_down [CharZero K] {F : E × E → E × E} {G : K × K → K × K}
    (hf : Form d (fun Y => (G Y).1)) (hg : Form d (fun Y => (G Y).2))
    (hn : ∀ w, w ≠ (0,0) → ∃ Y, wedge w (G Y) ≠ 0)
    {c : K} (hc : c ≠ 0) (he : ∀ Y, up K (F Y) = times c (G (up K Y))) :
    ∀ w, w ≠ (0,0) → ∃ Y, wedge w (F Y) ≠ 0 := by
  intro w hw
  obtain ⟨Y,hY⟩ := hn _ (up_ne K hw)
  by_contra! h
  apply hY
  have hh : Form d (fun y => wedge (up K w) (G y)) :=
    (hg.scale (up K w).1).sub (hf.scale (up K w).2)
  apply extend_zero (E := E) hh _ Y
  intro y
  have h0 := up_wedge K w (F y)
  rw [h,map_zero,he] at h0
  apply (mul_eq_zero.mp (show c * wedge (up K w) (G (up K y)) = 0 by
    rw [← h0]; unfold wedge times; ring)).resolve_left hc

def comp (M N : Change K) : Change K where
  a := M.a*N.a+M.b*N.c
  b := M.a*N.b+M.b*N.e
  c := M.c*N.a+M.e*N.c
  e := M.c*N.b+M.e*N.e
  nz := by
    convert mul_ne_zero M.nz N.nz using 1
    ring

lemma comp_act (M N : Change K) (y : K × K) :
    (comp M N).act y = M.act (N.act y) := by
  ext <;> simp only [comp, Change.act] <;> ring

lemma comp_back (M N : Change K) (y : K × K) :
    (comp M N).back y = N.back (M.back y) := by
  have h : (comp M N).act (N.back (M.back y)) = y := by
    rw [comp_act, N.act_back, M.act_back]
  exact (congrArg (comp M N).back h).symm.trans ((comp M N).back_act _)

lemma comp_eq (M N : Change K) (F : K × K → K × K) :
    (comp M N).conjugate F = M.conjugate (N.conjugate F) := by
  funext y
  simp only [Change.conjugate,comp_act,comp_back]

def changeUp (K : Type) [Field K] [Algebra E K] (M : Change E) : Change K where
  a := algebraMap E K M.a
  b := algebraMap E K M.b
  c := algebraMap E K M.c
  e := algebraMap E K M.e
  nz := by
    rw [← map_mul, ← map_mul, ← map_sub]
    intro he
    exact M.nz ((algebraMap E K).injective (he.trans (map_zero _).symm))

lemma up_change (K : Type) [Field K] [Algebra E K] (M : Change E) (y : E × E) :
    up K (M.act y) = (changeUp K M).act (up K y) := by
  simp [up,changeUp,Change.act]

lemma up_back (K : Type) [Field K] [Algebra E K] (M : Change E) (y : E × E) :
    up K (M.back y) = (changeUp K M).back (up K y) := by
  have e := up_change K M (M.back y)
  rw [M.act_back] at e
  exact ((congrArg (changeUp K M).back e).trans ((changeUp K M).back_act _)).symm

lemma act_times (M : Change K) (c : K) (y : K × K) :
    M.act (times c y) = times c (M.act y) := by
  ext <;> simp only [Change.act,times] <;> ring

def conjugated (F : Presentation K d) (M : Change K) : Presentation K d where
  F := M.conjugate F.F
  fst := (M.conjugate_forms (F := F.F) F.fst F.snd).1
  snd := (M.conjugate_forms (F := F.F) F.fst F.snd).2
  sylvester := M.sylvester F.sylvester
  nonconstant := by
    intro w hw
    obtain ⟨y,hy⟩ := F.nonconstant _ (back_ne M hw)
    refine ⟨M.act y,?_⟩
    rw [Change.conjugate,M.back_act]
    have hdet (v u : K × K) : wedge (M.act v) (M.act u) = M.det * wedge v u := by
      simp only [Change.act,Change.det,wedge]; ring
    have he := hdet (M.back w) (F.F y)
    rw [M.act_back] at he
    rw [he]
    exact mul_ne_zero M.nz hy

variable [NumberField K] [NumberField E]
open OAI.NumberTheory.Transcendence.Arith

lemma pair_up (K : Type) [Field K] [NumberField K] [Algebra E K] (Y : E × E) :
    pairH (up K Y) = pairH Y := by
  have h := OAI.NumberTheory.Transcendence.Arith.Place.normalized_logHeight_comp
    (algebraMap E K) (Set.finite_range ![Y.1,Y.2])
  have he : algebraMap E K ∘ ![Y.1,Y.2] = ![(up K Y).1,(up K Y).2] := by
    ext i; fin_cases i <;> rfl
  rw [he] at h
  exact h

def inflate (a : ℕ → E) (c : K) (i : ℕ) : K := c⁻¹ * algebraMap E K (a i)

omit [NumberField K] [NumberField E] in
lemma inflate_eval (a b : ℕ → E) (c : K) (Y : E × E) :
    pair d (inflate a c) (inflate b c) (up K Y) = times c⁻¹ (up K (pair d a b Y)) := by
  rw [up_pair]
  simp only [pair,comb,inflate,times,mul_sum,Function.comp_apply,mul_assoc]

lemma inflate_height (a b : ℕ → E) {c : K} (hc : c ≠ 0) :
    coefficientHeight d (inflate a c) (inflate b c) = coefficientHeight d a b := by
  have h := OAI.NumberTheory.Transcendence.Arith.Place.normalized_logHeight_comp
    (algebraMap E K) (Set.finite_range (coeffVector d a b))
  have h' : coeffVector d (inflate a c) (inflate b c) =
      c⁻¹ • (algebraMap E K ∘ coeffVector d a b) := by
    funext i
    simp only [coeffVector,inflate,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    split <;> rfl
  unfold coefficientHeight
  rw [h',Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hc)]
  exact h

omit [NumberField E] in
lemma inflate_eq {a b : ℕ → E} {G : K × K → K × K}
    (hf : Form d (fun Y => (G Y).1)) (hg : Form d (fun Y => (G Y).2))
    {c : K} (hc : c ≠ 0) (he : ∀ Y, up K (pair d a b Y) = times c (G (up K Y))) :
    pair d (inflate a c) (inflate b c) = G := by
  have eq (y : E × E) : pair d (inflate a c) (inflate b c) (up K y) = G (up K y) := by
    rw [inflate_eval,he]
    simp [times,inv_mul_cancel_left₀ hc]
  funext y
  apply Prod.ext
  · apply sub_eq_zero.mp
    exact extend_zero (E := E) ((comb_form d (inflate a c)).sub hf)
      (fun p => sub_eq_zero.mpr (congrArg Prod.fst (eq p))) y
  · apply sub_eq_zero.mp
    exact extend_zero (E := E) ((comb_form d (inflate b c)).sub hg)
      (fun p => sub_eq_zero.mpr (congrArg Prod.snd (eq p))) y

lemma lower {F : Presentation K d} (M : Minimizer F) (G : Presentation E d)
    {c : K} (hc : c ≠ 0)
    (he : ∀ y, up K (G.F y) = times c (M.M.conjugate F.F (up K y)))
    (N : Change E) (a b : ℕ → E) (hab : pair d a b = N.conjugate G.F) :
    M.height - 1 ≤ coefficientHeight d a b := by
  let J := comp (changeUp K N) M.M
  have h := J.conjugate_forms (F := F.F) F.fst F.snd
  have hp : pair d (inflate a c) (inflate b c) = J.conjugate F.F := by
    apply inflate_eq h.1 h.2 hc
    intro y
    dsimp only [J]
    rw [hab,comp_eq,Change.conjugate,up_change,he,up_back,act_times]
    rfl
  rw [Minimizer.height,add_comm,add_sub_cancel_right,← inflate_height a b hc]
  exact M.minimal J _ _ hp

/-- Multiplying all coordinates by the same element of the larger field
preserves the absolute height of the coefficient vector. -/
lemma rep_height {a b : ℕ → E} {u v : ℕ → K} {c : K} (hc : c ≠ 0)
    (he : ∀ j : CoeffIndex d, algebraMap E K (coeffVector d a b j) = c * coeffVector d u v j) :
    coefficientHeight d a b = coefficientHeight d u v := by
  have hh := OAI.NumberTheory.Transcendence.Arith.Place.normalized_logHeight_comp
    (algebraMap E K) (Set.finite_range (coeffVector d a b))
  have hh' : algebraMap E K ∘ coeffVector d a b = c • coeffVector d u v := funext he
  rw [hh',Height.logHeight_smul_eq_logHeight _ hc] at hh
  exact hh.symm

omit [NumberField K] [NumberField E] in
lemma rep_up {a b : ℕ → E} {u v : ℕ → K} {c : K}
    (he : ∀ j : CoeffIndex d, algebraMap E K (coeffVector d a b j) = c * coeffVector d u v j)
    (y : E × E) :
    up K (pair d a b y) = times c (pair d u v (up K y)) := by
  rw [up_pair]
  apply Prod.ext <;> simp only [times,pair,comb,Function.comp_apply,mul_sum] <;> apply sum_congr rfl
  · intro i hi
    have hh : algebraMap E K (a i) = c*u i := he (false,⟨i,mem_range.mp hi⟩)
    rw [hh,mul_assoc]
  · intro i hi
    have hh : algebraMap E K (b i) = c*v i := he (true,⟨i,mem_range.mp hi⟩)
    rw [hh,mul_assoc]

def asPresentation {a b : ℕ → E} (G : Presentation K d) {c : K} (hc : c ≠ 0)
    (he : ∀ y, up K (pair d a b y) = times c (G.F (up K y))) : Presentation E d where
  F := pair d a b
  fst := comb_form d a
  snd := comb_form d b
  sylvester := sylvester_down G.sylvester hc he
  nonconstant := nonconstant_down (G := G.F) G.fst G.snd G.nonconstant hc he

variable {D : ℕ}
theorem descend (i : System d D) (S T : Finset i.Points) (hs : S ⊆ T)
    (hf : ∀ p ∈ S, i.f p ∈ T) (L : IntermediateField ℚ i.K) [NumberField L]
    (hD : Module.finrank ℚ L ≤ D) {A B η : ℝ}
    (ham : OAI.NumberTheory.Vojta.Unbounded.charge ℚ L ≤ A * i.H)
    (hiter : ∀ p ∈ T, ∀ n : ℕ, i.g (i.f^[n] p) ≤ B * i.H + (d:ℝ)^n * d * η * i.H)
    (X : i.Points → L × L) (hx : ∀ p ∈ T, up i.K (X p) = lift p)
    {c : i.K} (hc : c ≠ 0) (a b : ℕ → L)
    (he : ∀ j : CoeffIndex d, algebraMap L i.K (coeffVector d a b j) =
      c * coeffVector d i.best.a i.best.b j) :
    Nonempty (Descent S T i.f d D A B i.H η) := by
  let G := conjugated i.F i.best.M
  have hg (y : L × L) : up i.K (pair d a b y) = times c (G.F (up i.K y)) := by
    rw [rep_up he, i.best.rep]
    rfl
  let F := asPresentation G hc hg
  have H (y : L × L) : up i.K (F.F y) = times c (G.F (up i.K y)) := hg y
  have dx : Distinct T X := by
    constructor
    · intro p hp h0
      have hy := hx p hp
      rw [h0] at hy
      exact lift_ne p (hy.symm.trans (by simp [up]))
    · intro p hp q hq hn h0
      have hw := up_wedge i.K (X p) (X q)
      rw [hx p hp,hx q hq,h0,map_zero] at hw
      exact (lift_distinct T).2 p hp q hq hn hw
  have step (y : L × L) (hy : y ≠ (0,0)) :
      project (up i.K (F.F y)) = i.f (project (up i.K y)) := by
    rw [H,i.action]
    change project _ = project (G.F (lift _))
    rw [project_comp (F := G.F) G.fst G.snd (up_ne i.K hy)]
    exact project_scale hc rfl rfl
  have act (p) (hp : p ∈ T) (n : ℕ) :
      project (up i.K (F.F^[n] (X p))) = i.f^[n] p := by
    induction n with
    | zero => rw [Function.iterate_zero_apply, hx p hp, project_lift]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', step _ (iterate_ne F (dx.1 p hp) n), ih,
        Function.iterate_succ_apply']
  refine ⟨L,hD,ham,X,dx,F,?_,lower i.best F hc H,⟨a,b,rfl,?_⟩,?_⟩
  · intro p hp
    have heq := step (X p) (dx.1 p (hs hp))
    rw [hx p (hs hp),project_lift] at heq
    apply (algebraMap L i.K).injective
    rw [← up_wedge, hx _ (hf p hp),map_zero,← heq]
    exact wedge_project _
  · rw [rep_height hc he]
    unfold System.H Minimizer.height
    ring
  · intro p hp n
    rw [← pair_up i.K,pairH_project,act p hp n]
    exact hiter p hp n

end
end Morton.Transfer

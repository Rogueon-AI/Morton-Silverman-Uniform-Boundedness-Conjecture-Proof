import MSPN.Valuative

namespace MSPN.Valuative
open Filter Function Module OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith ArithmeticJacobian
open scoped Classical
noncomputable section
variable {I K U W T : Type} [Field K] [CharZero K]
  {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter I} {e : K → ∀ i, F i}

def evalHom (h : IsEval u e) : K →+* Ultrafield u F where
  toFun a := Ultrafield.mk (e a)
  map_one' := by rw [← map_one (Ultrafield.mk (u := u) (F := F))]; exact Ultrafield.mk_eq_mk.mpr h.one
  map_zero' := by rw [← map_zero (Ultrafield.mk (u := u) (F := F))]; exact Ultrafield.mk_eq_mk.mpr h.zero
  map_mul' x y := by rw [← map_mul]; exact Ultrafield.mk_eq_mk.mpr (h.mul x y)
  map_add' x y := by rw [← map_add]; exact Ultrafield.mk_eq_mk.mpr (h.add x y)

omit [CharZero K] [∀ i, NumberField (F i)] in
theorem eventual_ne (h : IsEval u e) {x : K} (hx : x ≠ 0) :
    ∀ᶠ i in u, e x i ≠ 0 :=
  Ultrafield.mk_ne_zero.mp ((map_ne_zero_iff (evalHom h) (evalHom h).injective).mpr hx)

theorem rat (v : ∀ i, Place (F i)) (h : IsEval u e) (q : ℚ) :
    algebraMap ℚ K q ∈ (centerRing u v).comap (evalHom h) := by
  change evalHom h (algebraMap ℚ K q) ∈ centerRing u v
  have he : evalHom h (algebraMap ℚ K q) =
      Ultrafield.mk (fun i => algebraMap ℚ (F i) q) :=
    DFunLike.congr_fun (Subsingleton.elim ((evalHom h).comp (algebraMap ℚ K))
      ((Ultrafield.mk (u := u) (F := F)).comp (RingHom.pi (fun i => algebraMap ℚ (F i))))) q
  rw [he,mk_mem_centerRing]
  obtain ⟨C,hC⟩ := exists_abv_placeBound q
  exact ⟨C,Eventually.of_forall fun i => by simpa using hC ((v i).comap (algebraMap ℚ (F i)))⟩

omit [CharZero K] in
theorem unit_penalty {f : T → K} [Finite T] (v : ∀ i, Place (F i)) (h : IsEval u e)
    (hf : ∀ j, f j ≠ 0)
    (ho : ∀ j, f j ∈ (centerRing u v).comap (evalHom h) ∧
      (f j)⁻¹ ∈ (centerRing u v).comap (evalHom h)) :
    ∃ P : PlaceBound, ∀ᶠ i in u, penalty (v i) (fun j => e (f j) i) ≤ P (v i).base := by
  rcases u.map (fun i => (v i).base) |>.le_cofinite_or_eq_pure with hm|⟨b,hb⟩
  · have hm' : Tendsto (fun i => (v i).base) u cofinite := hm
    have hu (j : T) : ∀ᶠ i in u, (v i).abv (e (f j) i) = 1 := by
      obtain ⟨C,hC⟩ := (mk_mem_centerRing u v (e (f j))).mp (ho j).1
      have hinv : (evalHom h (f j))⁻¹ ∈ centerRing u v := by rw [← map_inv₀]; exact (ho j).2
      rw [show evalHom h (f j) = Ultrafield.mk (u := u) (e (f j)) from rfl, ← Ultrafield.mk_inv] at hinv
      obtain ⟨B,hB⟩ := (mk_mem_centerRing u v (e (f j))⁻¹).mp hinv
      have hz (D : PlaceBound) : ∀ᶠ i in u, D (v i).base = 0 := hm'.eventually D.hasFiniteSupport
      filter_upwards [hC,hB,hz C,hz B,eventual_ne h (hf j)] with i hc hb hc0 hb0 hi
      rw [hc0,Real.exp_zero] at hc
      rw [hb0,Real.exp_zero,Pi.inv_apply,map_inv₀] at hb
      exact hc.antisymm ((inv_le_one₀ ((v i).abv.pos hi)).mp hb)
    refine ⟨0,?_⟩
    filter_upwards [eventually_all.mpr hu] with i hi
    rw [penalty,ite_eq_left hi]
    exact le_rfl
  · have ev : ∀ᶠ i in u, (v i).base = b := by
      change ∀ᶠ z in u.map (fun i => (v i).base), z = b
      rw [hb]
      simp
    let cost : Option Nat.Primes → ℝ := fun b => b.elim 0 (fun p => Real.log (p.val : ℝ))
    refine ⟨Finsupp.single b (cost b),?_⟩
    filter_upwards [ev] with i hi
    apply (penalty_le _ _).trans
    rw [hi,Finsupp.single_eq_same,← hi]
    cases v i with
    | inf _ => exact le_rfl
    | fin w =>
      exact div_le_self (Real.log_nonneg (by exact_mod_cast w.resPrime.prop.one_lt.le))
        (by exact_mod_cast w.e_pos)

end
end MSPN.Valuative

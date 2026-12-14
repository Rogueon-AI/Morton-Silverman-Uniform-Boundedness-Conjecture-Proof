import MSPN.OpenPolarization

/-! # Bigness of the iterated image from the open polarization -/
namespace MSPN
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {X B : Scheme.{0}} [IsIntegral X] [IsIntegral B]
  [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace B] [QuasiSeparatedSpace B]
  {p : X ⟶ B} [IsDominant p] {H Δ : B.Line} {O I : X.Line} {Q : ℕ}

theorem OpenPolarization.image_big (A : OpenPolarization p Δ O I Q)
    (hb : Big H) (h : Big (p.lineMap H * O)) (ho : Eff O) (hi : Eff I) (hq : 0 < Q) :
    Big (I * p.lineMap H) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨v,hv⟩ := unit_from_open A.polarization
  obtain ⟨l,w,hw,_,he⟩ := ((A.reg.pull p).eventually_extend hv).exists
  rw [Scheme.unitOpen_coe_unit,inf_top_eq] at he
  have heff : Eff (p.lineMap Δ ^ l * (I / O ^ (q+1))) := by
    refine ⟨w,hw,genericPoint X,hw.mem_unitOpen.mp ?_⟩
    rw [he,(A.reg.pull p).mem_unitOpen,p.isUnit_rawMap,p.genericPoint_map]
    exact A.reg.isUnit_gen A.nonzero
  have hbig : Big (p.lineMap H * O^(q+1)) := by
    rw [pow_succ',← mul_assoc]
    exact h.mul_eff (ho.pow _)
  have hbig' := hbig.mul_eff heff
  rw [mul_mul_mul_comm,← mul_div_assoc,mul_div_cancel_left] at hbig'

  obtain ⟨k,hk,he'⟩ := hb.exists_eff_div (H * Δ^l)
  have he'' := he'.pull p
  rw [map_div,map_mul,map_pow,map_pow] at he''
  have hb' := hbig'.mul_eff he''
  rw [mul_comm _ I,mul_assoc,← mul_div_assoc,mul_div_cancel_left] at hb'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply Big.of_pow _ hk
  rw [mul_pow,pow_succ' I,mul_right_comm]
  exact hb'.mul_eff (hi.pow k)

end
end MSPN

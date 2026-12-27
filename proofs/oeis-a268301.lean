import OMAStatements.S_oeis_a268301
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

open PowerSeries

namespace OMA.P_oeis_a268301

open OMA.S_oeis_a268301

lemma zmod4_ps_four : (4 : PowerSeries (ZMod 4)) = 0 := by
  rw [← map_ofNat (C (R := ZMod 4)),show (4:ZMod 4)=0 by decide,map_zero]

lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if n % 2 = 0 then coeff (n / 2) f else 0 := by
  have h : expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply,
      expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← h, coeff_expand]
  simp only [Nat.dvd_iff_mod_eq_zero]

end OMA.P_oeis_a268301

open OMA.P_oeis_a268301 OMA.S_oeis_a268301 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268301.main := by
  intro B hB0 hEq
  have hBu : IsUnit B := isUnit_iff_constantCoeff.mpr (by rw [hB0]; exact isUnit_one)
  have hBinv : B * Ring.inverse B = 1 := Ring.mul_inverse_cancel B hBu
  let φ4 : PowerSeries ℤ →+* PowerSeries (ZMod 4) := map (Int.castRingHom (ZMod 4))
  have hXφ4 : φ4 X = X := map_X _
  -- After reducing modulo four, only the first factor contributes.
  have hps4 : (2 : PowerSeries (ZMod 4)) * (1-φ4 (Ring.inverse B)-X*φ4 B) = 0 := by
    ext r
    have h := congrArg (Int.castRingHom (ZMod 4)) (hEq r)
    rw [← coeff_map,map_prod,Finset.prod_eq_single 1] at h
    · simp only [show 2*1-1=1 by rfl,Nat.sub_self,pow_zero,pow_one,map_mul,map_sub,
        map_one,map_ofNat,map_X,zmod4_ps_four,zero_mul,sub_zero,one_mul,mul_one] at h
      have e : (1-2*X*φ4 B)*(1-2*φ4 (Ring.inverse B))+1 =
          2*(1-φ4 (Ring.inverse B)-X*φ4 B) := by
        linear_combination X*φ4 B*φ4 (Ring.inverse B)*zmod4_ps_four
      rw [← e,map_add,← h,coeff_one,map_zero]
      split <;> simp
    · intro n hn hne
      have := (Finset.mem_Icc.mp hn).1
      have h2 : (2 : PowerSeries (ZMod 4))^(2*n-1)=0 := by
        rw [show 2*n-1=2+(2*n-3) by omega,pow_add,show (2 : PowerSeries (ZMod 4))^2=4 by norm_num,
          zmod4_ps_four,zero_mul]
      simp [map_ofNat,zmod4_ps_four,zero_pow (show n≠0 by omega),h2]
    · simp
  let φ2 := map (Int.castRingHom (ZMod 2))
  let b := φ2 B
  have hb : b = 1+X*b^2 := by
    have z : φ4 (2*(B-(1+X*B^2))) = 0 := by
      have e : φ4 (Ring.inverse B)*φ4 B=1 := by rw [← map_mul,mul_comm,hBinv,map_one]
      simp only [map_mul,map_sub,map_ofNat,map_add,map_one,map_pow,hXφ4]
      linear_combination φ4 B*hps4+2*e
    have v : φ2 (B-(1+X*B^2)) = 0 := by
      ext r
      rw [map_zero]
      have h := congrArg (coeff r) z
      rw [coeff_map,map_zero] at h
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h
      rw [← map_ofNat (C (R := ℤ)), coeff_C_mul] at hh
      rw [coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    simpa [φ2,b,sub_eq_zero] using v
  intro n
  rw [← ZMod.intCast_eq_one_iff_odd,show ((coeff n B : ℤ) : ZMod 2)=coeff n b by simp [b,φ2]]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp only [b,φ2,coeff_map,coeff_zero_eq_constantCoeff,hB0,map_one]
      exact iff_of_true trivial ⟨0,rfl⟩
    | succ m =>
      rw [hb,map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,coeff_sq_zmod2]
      have p (k : ℕ) : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
      constructor
      · split
        · intro h
          obtain ⟨k,hk⟩ := (ih (m/2) (by omega)).mp h
          have := p k
          exact ⟨k+1,by rw [pow_succ]; omega⟩
        · simp
      · rintro ⟨_|k,hk⟩
        · simp at hk
        · rw [pow_succ] at hk
          rw [if_pos (by omega)]
          exact (ih (m/2) (by omega)).mpr ⟨k,by omega⟩

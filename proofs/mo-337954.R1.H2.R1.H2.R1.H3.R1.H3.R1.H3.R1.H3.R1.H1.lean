import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
-- Credit: @istamenkovic

-- Credit: @xterLeVrai
-- Original proof: @istamenkovic; normalization: @bigdegenenergy

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro u v' w r hn q v d A B b s R t C F
  have hd : d = 36*(r : ℤ)+1 := by
    dsimp only [d,q]
    push_cast
    ring
  have hcop : IsCoprime (1679616 : ℤ) d :=
    (show IsCoprime (6 : ℤ) d from ⟨-6*r, 1, by rw [hd]; ring⟩).pow_left (m := 8)
  have hb : B = 3*b := by dsimp only [B,b,v]; ring
  -- Clear both triangular denominators before expanding coefficients.
  have tri (n : ℕ) : 2 * ((n * (n+1) / 2 : ℕ) : ℤ) = (n : ℤ) * (n+1) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)
  have ht : t = 18*(r : ℤ)^2 + 15*r := by
    have h := tri (6*r)
    dsimp only [t,q]
    push_cast at h ⊢
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination h
  have hC : 2*C = 10206*(r : ℤ)^3 + 8208*(r : ℤ)^2 +
      297*((r : ℤ)*(r+1)) + 2 := by
    have h := tri r
    dsimp only [C]
    push_cast at h ⊢
    linear_combination 297 * h
  have hcof : d*(u^3-9*w^3) = A^3-3*B^3 := by
    push_cast at hn
    rw [hd, hn]
    dsimp only [A,B,v]
    ring
  have hshift : A+d*s = 12*R := by
    dsimp only [s,R,q]
    rw [hb, hd]
    push_cast
    ring
  have hsc : 12+d^3+243*d+1944*d*t = 256*C := by
    rw [hd, ht]
    linear_combination -128*hC
  have he : d*F = 6912*(R^3-b^3*C) := by
    calc
      d*F = 4*(A+d*s)^3 - (12+d^3+243*d+1944*d*t)*B^3 := by
        dsimp only [F]
        linear_combination 4*hcof
      _ = _ := by rw [hshift,hsc,hb]; ring
  have hm : (243 : ℤ) ∣ R^3-b^3*C := by
    suffices (243 : ℤ) ∣ 2 * (R^3-b^3*C) by omega
    dsimp only [R]
    rw [hd, mul_sub, mul_left_comm (2 : ℤ) (b^3) C, hC]
    ring_nf
    omega
  have hf : (1679616 : ℤ) ∣ F := by
    apply hcop.dvd_of_dvd_mul_left
    rw [he]
    omega
  refine ⟨hf, ?_⟩
  have hq := Int.mul_ediv_cancel' hf
  apply mul_left_cancel₀ (by norm_num : (6912 : ℤ) ≠ 0)
  linear_combination he + d*hq

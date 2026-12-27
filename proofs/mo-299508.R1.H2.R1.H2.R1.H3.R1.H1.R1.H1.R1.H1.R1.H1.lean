import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h p d a e x hd hdEven hp hp2 hx ha heq
  have hp0 : 0 < p := by omega
  have hpa : p ≤ a := by omega
  have ha0 : 0 < a := hp0.trans_le hpa
  have hxa : x ≤ a * d ^ 2 := by
    exact (hx.trans (hp.le.trans hpa)).trans (Nat.le_mul_of_pos_right _ (pow_pos hd 2))
  have hshift : (e * p) * p + x = (2 * a * d) * p + a * d ^ 2 := by
    nlinarith only [heq]
  have hlinear : 2 * a * d ≤ e * p :=
    Nat.le_of_mul_le_mul_right (by omega) hp0
  refine ⟨hlinear, ?_⟩
  by_cases hdp : p ≤ d
  · have hpd2 : p ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hdp 2
    have hpow : p ^ 2 ≤ a * d ^ 3 := by
      calc
        _ ≤ d ^ 2 := hpd2
        _ ≤ d ^ 2 * (a * d) := Nat.le_mul_of_pos_right _ (Nat.mul_pos ha0 hd)
        _ = _ := by ring
    have hae : a ≤ e := by
      apply Nat.le_of_mul_le_mul_right (c := p) _ hp0
      calc
        _ ≤ a * d := Nat.mul_le_mul_left _ hdp
        _ ≤ 2 * (a * d) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 * a * d := by ring
        _ ≤ _ := hlinear
    have had : a ≤ d * e := hae.trans (Nat.le_mul_of_pos_left _ hd)
    refine ⟨hpow, ?_⟩
    calc
      _ ≤ (a * a ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)) 2
      _ = a ^ 6 := by ring
      _ ≤ a ^ 9 := Nat.pow_le_pow_right ha0 (by decide)
      _ ≤ _ := Nat.pow_le_pow_left had 9
  have hdp' : d < p := by omega
  -- The even prime gap gives integer coefficients for the cubic difference.
  obtain ⟨c, hc⟩ := hdEven
  have hdc : d = 2 * c := by omega
  have hc0 : 0 < c := by omega
  let B := p - c
  let A := p + 3 * c
  have hB : B + c = p := by dsimp [B]; omega
  have hpoly : A * p ^ 2 = B * (p + d) ^ 2 + c * d ^ 2 := by
    have hB' := congrArg (fun t : ℕ => t * (p + d) ^ 2) hB
    dsimp [A]
    rw [hdc] at hB' ⊢
    nlinarith only [hB']
  have hb := calc
    (A * a) * p ^ 2 = a * (A * p ^ 2) := by ring
    _ = a * (B * (p + d) ^ 2 + c * d ^ 2) := by rw [hpoly]
    _ = B * (a * (p + d) ^ 2) + a * c * d ^ 2 := by ring
    _ = B * ((a + e) * p ^ 2 + x) + a * c * d ^ 2 := by rw [heq]
    _ = (B * (a + e)) * p ^ 2 + (a * c * d ^ 2 + B * x) := by ring
  have hpositive : 0 < a * c * d ^ 2 := by positivity
  have hcoeff : B * (a + e) < A * a :=
    Nat.lt_of_mul_lt_mul_right (by omega : (B * (a + e)) * p ^ 2 < (A * a) * p ^ 2)
  have hnext := Nat.mul_le_mul_right (p ^ 2) (show B * (a + e) + 1 ≤ A * a by omega)
  rw [Nat.add_mul, one_mul, hb] at hnext
  have hxB : 2 * (B * x) ≤ p ^ 2 := by
    calc
      _ ≤ 2 * (p * h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hx)
      _ = (2 * h) * p := by ring
      _ ≤ p * p := Nat.mul_le_mul_right _ hp2
      _ = _ := by ring
  have hdouble : 2 * (a * c * d ^ 2) = a * d ^ 3 := by rw [hdc]; ring
  have hcubic : p ^ 2 ≤ a * d ^ 3 := by omega
  refine ⟨hcubic, ?_⟩
  have hcross : (8 * a * p) * p ^ 3 ≤ (d * e) ^ 3 * p ^ 3 := by
    calc
      _ = (8 * a) * (p ^ 2) ^ 2 := by ring
      _ ≤ (8 * a) * (a * d ^ 3) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcubic 2)
      _ = (2 * a * d) ^ 3 * d ^ 3 := by ring
      _ ≤ (e * p) ^ 3 * d ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlinear 3)
      _ = _ := by ring
  have hcube := Nat.le_of_mul_le_mul_right hcross (pow_pos hp0 3)
  have hp' : p + d ≤ 2 * p := by omega
  calc
    _ ≤ (a * (2 * p) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp' 2)) 2
    _ = (16 * a ^ 2 * p ^ 3) * p := by ring
    _ ≤ (16 * a ^ 2 * p ^ 3) * a := Nat.mul_le_mul_left _ hpa
    _ ≤ (512 * a ^ 2 * p ^ 3) * a := by
      gcongr
      norm_num
    _ = (8 * a * p) ^ 3 := by ring
    _ ≤ ((d * e) ^ 3) ^ 3 := Nat.pow_le_pow_left hcube 3
    _ = _ := by ring


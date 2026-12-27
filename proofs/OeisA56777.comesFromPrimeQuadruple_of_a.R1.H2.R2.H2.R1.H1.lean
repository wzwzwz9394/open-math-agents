import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1

/-!
# Proof of OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R2.H2.R1.H1

With `7 ≤ r`, `11 ≤ s`, `1 ≤ j`, and `d % 4 = 1` (so `1 ≤ d`), we have
`r ^ (2 * j) * s ^ d ≥ 7 ^ 2 * 11 ^ 1 = 539 > 312 ≥ u + 12`, contradicting
`u + 12 = r ^ (2 * j) * s ^ d` for `u ≤ 300`.
-/

namespace OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H1

private theorem main_proof :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1.H1 := by
  intro u r s j d hu300 _hodd _h3 _hr _hs _hne hr7 hs11 _hr4 _hs8 hj1 hd4 heq _htot _hsig _hcard _hbd
  have hd1 : 1 ≤ d := by omega
  have hr2 : 49 ≤ r ^ (2 * j) := by
    calc
      49 = 7 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hr7 2
      _ ≤ r ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)
  have hs1 : 11 ≤ s ^ d := by
    calc
      11 = 11 ^ 1 := by norm_num
      _ ≤ s ^ 1 := Nat.pow_le_pow_left hs11 1
      _ ≤ s ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hprod : 539 ≤ r ^ (2 * j) * s ^ d := by
    calc
      539 = 49 * 11 := by norm_num
      _ ≤ r ^ (2 * j) * s ^ d := Nat.mul_le_mul hr2 hs1
  omega

end OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H1

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1.H1 :=
  OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H1.main_proof

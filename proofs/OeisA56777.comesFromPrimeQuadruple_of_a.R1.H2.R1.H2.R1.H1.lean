import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1

/-!
# Proof of OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H2.R1.H1

For distinct primes `r, s` with `r % 4 = 3`, `s % 8 = 3`, `1 ≤ j`, and `d % 4 = 1`, the bound
`r ^ (2 * j) * s ^ d ≤ 306` restricts `r ^ (2 * j) * s ^ d` to `{99, 147, 171}`, giving
`u ∈ {93, 141, 165}`. None of these three values satisfies `φ(u + 6) = φ(u) + 12`.
-/

namespace OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H1

private lemma prod_mem_three {r s j d : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) (hr4 : r % 4 = 3) (hs8 : s % 8 = 3)
    (hj : 1 ≤ j) (hd4 : d % 4 = 1) (hle : r ^ (2 * j) * s ^ d ≤ 312) :
    r ^ (2 * j) * s ^ d = 99 ∨ r ^ (2 * j) * s ^ d = 147 ∨ r ^ (2 * j) * s ^ d = 171 := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hs3 : 3 ≤ s := by have := hs.two_le; omega
  have hd1 : 1 ≤ d := by omega
  have hr2_le : r ^ 2 ≤ r ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)
  have hs1_le : s ≤ s ^ d := by
    calc
      s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hprod_le : r ^ 2 * s ≤ 312 := le_trans (Nat.mul_le_mul hr2_le hs1_le) hle
  have hr_le10 : r ≤ 10 := by
    by_contra h
    have : 11 ≤ r := by omega
    nlinarith
  have hr_cases : r = 3 ∨ r = 7 := by omega
  rcases hr_cases with rfl | rfl
  · have hs_le34 : s ≤ 34 := by nlinarith
    have hs_cases : s = 11 ∨ s = 19 ∨ s = 27 := by omega
    rcases hs_cases with rfl | rfl | rfl
    · have hj1 : j = 1 := by
        by_contra h
        have h2 : 2 ≤ j := by omega
        have h34 : 3 ^ 4 ≤ 3 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
        have hprod : 3 ^ 4 * 11 ≤ 3 ^ (2 * j) * 11 ^ d := Nat.mul_le_mul h34 hs1_le
        omega
      have hd_eq : d = 1 := by
        by_contra h
        have h5 : 5 ≤ d := by omega
        have h11 : 11 ^ 5 ≤ 11 ^ d := Nat.pow_le_pow_right (by decide) h5
        have hprod : 3 ^ 2 * 11 ^ 5 ≤ 3 ^ (2 * j) * 11 ^ d := Nat.mul_le_mul hr2_le h11
        omega
      subst hj1; subst hd_eq; left; decide
    · have hj1 : j = 1 := by
        by_contra h
        have h2 : 2 ≤ j := by omega
        have h34 : 3 ^ 4 ≤ 3 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
        have hprod : 3 ^ 4 * 19 ≤ 3 ^ (2 * j) * 19 ^ d := Nat.mul_le_mul h34 hs1_le
        omega
      have hd_eq : d = 1 := by
        by_contra h
        have h5 : 5 ≤ d := by omega
        have h19 : 19 ^ 5 ≤ 19 ^ d := Nat.pow_le_pow_right (by decide) h5
        have hprod : 3 ^ 2 * 19 ^ 5 ≤ 3 ^ (2 * j) * 19 ^ d := Nat.mul_le_mul hr2_le h19
        omega
      subst hj1; subst hd_eq; right; right; decide
    · exact absurd hs (by decide)
  · have hs_le6 : s ≤ 6 := by nlinarith
    have hs_eq : s = 3 := by omega
    subst hs_eq
    have hj1 : j = 1 := by
      by_contra h
      have h2 : 2 ≤ j := by omega
      have h74 : 7 ^ 4 ≤ 7 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
      have hprod : 7 ^ 4 * 3 ≤ 7 ^ (2 * j) * 3 ^ d := Nat.mul_le_mul h74 hs1_le
      omega
    have hd_eq : d = 1 := by
      by_contra h
      have h5 : 5 ≤ d := by omega
      have h35 : 3 ^ 5 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) h5
      have hprod : 7 ^ 2 * 3 ^ 5 ≤ 7 ^ (2 * j) * 3 ^ d := Nat.mul_le_mul hr2_le h35
      omega
    subst hj1; subst hd_eq; right; left; decide

private theorem main_proof :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1.H1 := by
  intro u r s j d hu300 _hodd _hu1 hr hs hne hr4 hs8 hj hd4 heq htot _hsig _hcard
  have hmem := prod_mem_three hr hs hne hr4 hs8 hj hd4 (by omega)
  have hu_cases : u = 93 ∨ u = 141 ∨ u = 165 := by omega
  rcases hu_cases with rfl | rfl | rfl
  · exact absurd htot (by decide)
  · exact absurd htot (by decide)
  · exact absurd htot (by decide)

end OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1.H1 :=
  OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H1.main_proof

import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

private def modPower {n : ℕ} (a : ZMod n) : ℕ → ℕ → ZMod n
  | 0, _ => 1
  | fuel + 1, e =>
    let b := modPower a fuel (e / 2)
    if e % 2 = 0 then b * b else b * b * a

private theorem modPower_eq {n : ℕ} (a : ZMod n) (fuel e : ℕ) (h : e < 2 ^ fuel) :
    modPower a fuel e = a ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, modPower]
  | succ k ih =>
    rw [modPower, ih _ (by rw [pow_succ] at h; omega), ← pow_add]
    split
    · congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

private lemma witness_373065 :
    373065 + 54 ≤ 4 * Nat.totient 373065 ∧
    ∃ s : ℕ, s.Prime ∧ 8 * 373065 < s ∧ s ≤ 2 ^ 52 ∧
      orderOf (2 : ZMod s) = 8 * 373065 := by
  have hp2 : Nat.Prime 2 := by norm_num1
  have hp3 : Nat.Prime 3 := by norm_num1
  have hp5 : Nat.Prime 5 := by norm_num1
  have hp7 : Nat.Prime 7 := by norm_num1
  have hp11 : Nat.Prime 11 := by norm_num1
  have hp13 : Nat.Prime 13 := by norm_num1
  have hp17 : Nat.Prime 17 := by norm_num1
  have hp19 : Nat.Prime 19 := by norm_num1
  have hp23 : Nat.Prime 23 := by norm_num1
  have hp41 : Nat.Prime 41 := by norm_num1
  have hp67 : Nat.Prime 67 := by norm_num1
  have hp193 : Nat.Prime 193 := by norm_num1
  refine ⟨?_, 1892437919692321, ?_, by decide, by decide, ?_⟩
  · rw [show (373065 : ℕ) = 3 * (5 * (7 * (11 * (17 * (19))))) by decide,
      Nat.totient_mul (show Nat.Coprime 3 (5 * (7 * (11 * (17 * (19))))) by decide),
      Nat.totient_mul (show Nat.Coprime 5 (7 * (11 * (17 * (19)))) by decide),
      Nat.totient_mul (show Nat.Coprime 7 (11 * (17 * (19))) by decide),
      Nat.totient_mul (show Nat.Coprime 11 (17 * (19)) by decide),
      Nat.totient_mul (show Nat.Coprime 17 (19) by decide),
      Nat.totient_prime hp3, Nat.totient_prime hp5, Nat.totient_prime hp7, Nat.totient_prime hp11, Nat.totient_prime hp17, Nat.totient_prime hp19]
    decide +kernel
  · apply lucas_primality _ (29 : ZMod 1892437919692321)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (1892437919692321 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 41 * 67 * 193 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp17, Nat.dvd_prime hp19, Nat.dvd_prime hp23, Nat.dvd_prime hp41, Nat.dvd_prime hp67, Nat.dvd_prime hp193,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (8 * 373065 : ℕ) = 2 * 2 * 2 * 3 * 5 * 7 * 11 * 17 * 19 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp17, Nat.dvd_prime hp19,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel

private lemma witness_451605 :
    451605 + 54 ≤ 4 * Nat.totient 451605 ∧
    ∃ s : ℕ, s.Prime ∧ 8 * 451605 < s ∧ s ≤ 2 ^ 52 ∧
      orderOf (2 : ZMod s) = 8 * 451605 := by
  have hp2 : Nat.Prime 2 := by norm_num1
  have hp3 : Nat.Prime 3 := by norm_num1
  have hp5 : Nat.Prime 5 := by norm_num1
  have hp7 : Nat.Prime 7 := by norm_num1
  have hp11 : Nat.Prime 11 := by norm_num1
  have hp17 : Nat.Prime 17 := by norm_num1
  have hp23 : Nat.Prime 23 := by norm_num1
  have hp887 : Nat.Prime 887 := by norm_num1
  have hp1723 : Nat.Prime 1723 := by norm_num1
  refine ⟨?_, 77301097787761, ?_, by decide, by decide, ?_⟩
  · rw [show (451605 : ℕ) = 3 * (5 * (7 * (11 * (17 * (23))))) by decide,
      Nat.totient_mul (show Nat.Coprime 3 (5 * (7 * (11 * (17 * (23))))) by decide),
      Nat.totient_mul (show Nat.Coprime 5 (7 * (11 * (17 * (23)))) by decide),
      Nat.totient_mul (show Nat.Coprime 7 (11 * (17 * (23))) by decide),
      Nat.totient_mul (show Nat.Coprime 11 (17 * (23)) by decide),
      Nat.totient_mul (show Nat.Coprime 17 (23) by decide),
      Nat.totient_prime hp3, Nat.totient_prime hp5, Nat.totient_prime hp7, Nat.totient_prime hp11, Nat.totient_prime hp17, Nat.totient_prime hp23]
    decide +kernel
  · apply lucas_primality _ (19 : ZMod 77301097787761)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (77301097787761 - 1 : ℕ) = 2 * 2 * 2 * 2 * 3 * 5 * 7 * 7 * 11 * 17 * 23 * 887 * 1723 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp17, Nat.dvd_prime hp23, Nat.dvd_prime hp887, Nat.dvd_prime hp1723,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (8 * 451605 : ℕ) = 2 * 2 * 2 * 3 * 5 * 7 * 11 * 17 * 23 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp17, Nat.dvd_prime hp23,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel

private lemma witness_285285 :
    285285 + 54 ≤ 4 * Nat.totient 285285 ∧
    ∃ s : ℕ, s.Prime ∧ 8 * 285285 < s ∧ s ≤ 2 ^ 52 ∧
      orderOf (2 : ZMod s) = 8 * 285285 := by
  have hp2 : Nat.Prime 2 := by norm_num1
  have hp3 : Nat.Prime 3 := by norm_num1
  have hp5 : Nat.Prime 5 := by norm_num1
  have hp7 : Nat.Prime 7 := by norm_num1
  have hp11 : Nat.Prime 11 := by norm_num1
  have hp13 : Nat.Prime 13 := by norm_num1
  have hp19 : Nat.Prime 19 := by norm_num1
  refine ⟨?_, 22822801, ?_, by decide, by decide, ?_⟩
  · rw [show (285285 : ℕ) = 3 * (5 * (7 * (11 * (13 * (19))))) by decide,
      Nat.totient_mul (show Nat.Coprime 3 (5 * (7 * (11 * (13 * (19))))) by decide),
      Nat.totient_mul (show Nat.Coprime 5 (7 * (11 * (13 * (19)))) by decide),
      Nat.totient_mul (show Nat.Coprime 7 (11 * (13 * (19))) by decide),
      Nat.totient_mul (show Nat.Coprime 11 (13 * (19)) by decide),
      Nat.totient_mul (show Nat.Coprime 13 (19) by decide),
      Nat.totient_prime hp3, Nat.totient_prime hp5, Nat.totient_prime hp7, Nat.totient_prime hp11, Nat.totient_prime hp13, Nat.totient_prime hp19]
    decide +kernel
  · apply lucas_primality _ (37 : ZMod 22822801)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (22822801 - 1 : ℕ) = 2 * 2 * 2 * 2 * 3 * 5 * 5 * 7 * 11 * 13 * 19 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp19,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (8 * 285285 : ℕ) = 2 * 2 * 2 * 3 * 5 * 7 * 11 * 13 * 19 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp19,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel

private lemma witness_555555 :
    555555 + 54 ≤ 4 * Nat.totient 555555 ∧
    ∃ s : ℕ, s.Prime ∧ 8 * 555555 < s ∧ s ≤ 2 ^ 52 ∧
      orderOf (2 : ZMod s) = 8 * 555555 := by
  have hp2 : Nat.Prime 2 := by norm_num1
  have hp3 : Nat.Prime 3 := by norm_num1
  have hp5 : Nat.Prime 5 := by norm_num1
  have hp7 : Nat.Prime 7 := by norm_num1
  have hp11 : Nat.Prime 11 := by norm_num1
  have hp13 : Nat.Prime 13 := by norm_num1
  have hp37 : Nat.Prime 37 := by norm_num1
  have hp15559 : Nat.Prime 15559 := by norm_num1
  refine ⟨?_, 829812503521, ?_, by decide, by decide, ?_⟩
  · rw [show (555555 : ℕ) = 3 * (5 * (7 * (11 * (13 * (37))))) by decide,
      Nat.totient_mul (show Nat.Coprime 3 (5 * (7 * (11 * (13 * (37))))) by decide),
      Nat.totient_mul (show Nat.Coprime 5 (7 * (11 * (13 * (37)))) by decide),
      Nat.totient_mul (show Nat.Coprime 7 (11 * (13 * (37))) by decide),
      Nat.totient_mul (show Nat.Coprime 11 (13 * (37)) by decide),
      Nat.totient_mul (show Nat.Coprime 13 (37) by decide),
      Nat.totient_prime hp3, Nat.totient_prime hp5, Nat.totient_prime hp7, Nat.totient_prime hp11, Nat.totient_prime hp13, Nat.totient_prime hp37]
    decide +kernel
  · apply lucas_primality _ (23 : ZMod 829812503521)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (829812503521 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 * 11 * 13 * 37 * 15559 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp37, Nat.dvd_prime hp15559,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (8 * 555555 : ℕ) = 2 * 2 * 2 * 3 * 5 * 7 * 11 * 13 * 37 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp37,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel

private lemma witness_615615 :
    615615 + 54 ≤ 4 * Nat.totient 615615 ∧
    ∃ s : ℕ, s.Prime ∧ 8 * 615615 < s ∧ s ≤ 2 ^ 52 ∧
      orderOf (2 : ZMod s) = 8 * 615615 := by
  have hp2 : Nat.Prime 2 := by norm_num1
  have hp3 : Nat.Prime 3 := by norm_num1
  have hp5 : Nat.Prime 5 := by norm_num1
  have hp7 : Nat.Prime 7 := by norm_num1
  have hp11 : Nat.Prime 11 := by norm_num1
  have hp13 : Nat.Prime 13 := by norm_num1
  have hp41 : Nat.Prime 41 := by norm_num1
  refine ⟨?_, 78798721, ?_, by decide, by decide, ?_⟩
  · rw [show (615615 : ℕ) = 3 * (5 * (7 * (11 * (13 * (41))))) by decide,
      Nat.totient_mul (show Nat.Coprime 3 (5 * (7 * (11 * (13 * (41))))) by decide),
      Nat.totient_mul (show Nat.Coprime 5 (7 * (11 * (13 * (41)))) by decide),
      Nat.totient_mul (show Nat.Coprime 7 (11 * (13 * (41))) by decide),
      Nat.totient_mul (show Nat.Coprime 11 (13 * (41)) by decide),
      Nat.totient_mul (show Nat.Coprime 13 (41) by decide),
      Nat.totient_prime hp3, Nat.totient_prime hp5, Nat.totient_prime hp7, Nat.totient_prime hp11, Nat.totient_prime hp13, Nat.totient_prime hp41]
    decide +kernel
  · apply lucas_primality _ (19 : ZMod 78798721)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (78798721 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 5 * 7 * 11 * 13 * 41 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp41,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (8 * 615615 : ℕ) = 2 * 2 * 2 * 3 * 5 * 7 * 11 * 13 * 41 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp41,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel

private lemma witness_645645 :
    645645 + 54 ≤ 4 * Nat.totient 645645 ∧
    ∃ s : ℕ, s.Prime ∧ 8 * 645645 < s ∧ s ≤ 2 ^ 52 ∧
      orderOf (2 : ZMod s) = 8 * 645645 := by
  have hp2 : Nat.Prime 2 := by norm_num1
  have hp3 : Nat.Prime 3 := by norm_num1
  have hp5 : Nat.Prime 5 := by norm_num1
  have hp7 : Nat.Prime 7 := by norm_num1
  have hp11 : Nat.Prime 11 := by norm_num1
  have hp13 : Nat.Prime 13 := by norm_num1
  have hp43 : Nat.Prime 43 := by norm_num1
  refine ⟨?_, 10330321, ?_, by decide, by decide, ?_⟩
  · rw [show (645645 : ℕ) = 3 * (5 * (7 * (11 * (13 * (43))))) by decide,
      Nat.totient_mul (show Nat.Coprime 3 (5 * (7 * (11 * (13 * (43))))) by decide),
      Nat.totient_mul (show Nat.Coprime 5 (7 * (11 * (13 * (43)))) by decide),
      Nat.totient_mul (show Nat.Coprime 7 (11 * (13 * (43))) by decide),
      Nat.totient_mul (show Nat.Coprime 11 (13 * (43)) by decide),
      Nat.totient_mul (show Nat.Coprime 13 (43) by decide),
      Nat.totient_prime hp3, Nat.totient_prime hp5, Nat.totient_prime hp7, Nat.totient_prime hp11, Nat.totient_prime hp13, Nat.totient_prime hp43]
    decide +kernel
  · apply lucas_primality _ (19 : ZMod 10330321)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (10330321 - 1 : ℕ) = 2 * 2 * 2 * 2 * 3 * 5 * 7 * 11 * 13 * 43 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp43,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [← modPower_eq _ 54 _ (by decide)]
      decide +kernel
    · intro a ha hd
      have he : (8 * 645645 : ℕ) = 2 * 2 * 2 * 3 * 5 * 7 * 11 * 13 * 43 := by decide
      simp only [he, ha.dvd_mul, Nat.dvd_prime hp2, Nat.dvd_prime hp3, Nat.dvd_prime hp5, Nat.dvd_prime hp7, Nat.dvd_prime hp11, Nat.dvd_prime hp13, Nat.dvd_prime hp43,
        ha.ne_one, false_or, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← modPower_eq _ 54 _ (by decide)] <;> decide +kernel

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

open OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro k hk
  change k ∈ ({285285, 373065, 451605, 555555, 615615, 645645} : Finset ℕ) at hk
  simp at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness_285285
  · exact witness_373065
  · exact witness_451605
  · exact witness_555555
  · exact witness_615615
  · exact witness_645645

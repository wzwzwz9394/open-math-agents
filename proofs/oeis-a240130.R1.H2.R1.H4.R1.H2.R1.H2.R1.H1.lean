import OMAReductions.R_oeis_a240130_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
A single product covers all possible divisors up to the square root
of any candidate. The certificate works for composite inputs too.
-/

/-- Product of the next 2^e positive integers after a. -/
private def block (a : ℕ) : ℕ → ℕ
  | 0 => a + 1
  | e + 1 => block a e * block (a + 2^e) e

private lemma dvd_block {d : ℕ} (e a : ℕ) (h : a < d) (u : d ≤ a + 2^e) :
    d ∣ block a e := by
  induction e generalizing a with
  | zero =>
    simp only [pow_zero] at u
    rw [block, show d = a + 1 by omega]
  | succ e ih =>
    rw [block]
    rw [pow_succ] at u
    by_cases b : d ≤ a + 2^e
    · exact dvd_mul_of_dvd_left (ih a h b) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

private def testPrime (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < (2^13+1)^2 ∧ p.gcd (block 0 13) = 1)

private lemma testPrime_ok {p : ℕ} (h : testPrime p) : p.Prime := by
  obtain ⟨hp, hb, hg⟩ := of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hs hdv
  have hh : Nat.sqrt p < 2^13+1 := Nat.sqrt_lt.mpr hb
  have h₁ : d ∣ block 0 13 := dvd_block _ _ (by omega) (by omega)
  have h₂ := Nat.dvd_gcd hdv h₁
  rw [hg, Nat.dvd_one] at h₂
  omega

private def offsets : List ℕ :=
  [5, 14, 11, 20, 17, 6, 1, 20, 3, 2, 19, 6, 39, 8, 17,
   6, 23, 10, 3, 2, 11, 2, 11, 8, 7, 4, 1, 4, 5, 10,
   9, 4, 11, 18, 17, 50, 1, 26, 13, 30, 1, 22, 9, 2, 3,
   10, 13, 6, 17, 40, 5, 6, 19, 2, 5, 16, 9, 20, 5, 12,
   5, 4, 5, 8, 7, 20, 1, 40, 23, 22, 19, 2, 15, 8, 3,
   6, 7, 4, 15, 38, 11, 8, 5, 2, 7, 14, 3, 10, 23, 8,
   9, 16, 1, 8, 13, 4, 23, 20, 7, 2, 41, 4, 5, 10, 7,
   4, 13, 20, 15, 10, 25, 2, 19, 10, 3, 34, 1, 16, 7, 8,
   1, 52, 15, 2, 37, 4, 3, 10, 13, 20, 5, 4, 11, 10, 3,
   4, 1, 14, 3, 2, 5, 2, 25, 10, 33, 50, 19, 24, 5, 2,
   39, 26, 11, 10, 5, 30, 3, 4, 35, 30, 5, 16, 1, 40, 13,
   10, 49, 20, 7, 2, 11, 22, 25, 10, 7, 40, 7, 4, 17, 20,
   1, 2, 11, 28, 5, 14, 3, 10, 5, 8, 19, 4, 1, 38, 7,
   6, 19, 4, 17, 8, 55, 2, 1, 2, 23, 10, 9, 4, 35, 2,
   5, 8, 9, 2, 5, 6, 3, 4, 33, 8, 11, 8, 11, 2, 17,
   56, 23, 16, 3, 10, 25, 6, 35, 30, 15, 10, 31, 4, 17, 2,
   1, 8, 5, 2, 13, 4, 9, 4, 13, 8, 5, 16, 15, 2, 5,
   26, 13, 14, 5, 38, 1, 2, 31, 10, 13, 20, 11, 6, 23, 12,
   5, 4, 9, 2, 13, 20, 7, 34, 15, 28, 1, 18, 5, 58, 5,
   14, 1, 10, 5, 20, 1, 6, 11, 10, 5, 16, 1, 4, 17, 2]

private def k (n : ℕ) := offsets[n-7124]?.getD 0

set_option maxRecDepth 4000 in
private theorem checked : (List.range' 7124 300).all
    (fun n => testPrime (n^2 + k n ^ 2)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a240130_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  have hm : n ∈ List.range' 7124 300 := by rw [List.mem_range'_1]; omega
  exact ⟨k n, testPrime_ok (List.all_eq_true.mp checked n hm)⟩

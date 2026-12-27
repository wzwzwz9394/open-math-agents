import OMAReductions.R_oeis_a069160_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step: for each n with 4600 < n ≤ 4900 the next prime after n ^ 2 is n ^ 2 + off, with 1 ≤ off ≤ 92
-- (table P, indexed by n - 4601), so it lies below (n + 1) ^ 2. Each such number p is below 4902 ^ 2;
-- the kernel runs trial division (chk, stopping once q * q > p) and chk_spec with the least prime
-- factor turns a passing run into Nat.Prime. The table is checked in six chunks of fifty values.

namespace OMA.A069160Cert

def P : List ℕ := [18, 7, 10, 1, 92, 1, 30, 25, 36, 7, 16, 3, 12, 1, 16, 1, 4, 19, 12, 17, 70, 9, 4, 3, 6, 25, 4, 19, 2, 27, 16, 5, 22, 31, 8, 37, 42, 35, 40, 9, 2, 3, 4, 1, 34, 21, 4, 13, 12, 1, 16, 3, 2, 3, 4, 7, 42, 3, 32, 21, 10, 17, 18, 25, 8, 1, 18, 23, 6, 21, 26, 7, 10, 5, 24, 13, 38, 15, 10, 7, 6, 43, 8, 3, 4, 13, 18, 19, 16, 3, 18, 7, 10, 15, 2, 15, 12, 5, 12, 1, 2, 7, 18, 1, 16, 15, 14, 7, 12, 17, 10, 15, 4, 3, 16, 1, 10, 3, 28, 7, 6, 7, 58, 21, 4, 1, 12, 17, 46, 7, 2, 19, 10, 1, 16, 1, 20, 19, 6, 7, 6, 3, 4, 15, 18, 31, 4, 13, 22, 21, 28, 5, 12, 1, 8, 3, 4, 5, 66, 39, 2, 9, 10, 31, 36, 7, 22, 3, 12, 29, 6, 13, 4, 27, 4, 13, 48, 13, 2, 1, 12, 7, 4, 1, 8, 1, 12, 5, 12, 21, 28, 15, 4, 1, 18, 1, 2, 27, 6, 23, 12, 3, 8, 21, 46, 31, 12, 3, 2, 21, 70, 23, 18, 13, 16, 31, 4, 7, 6, 3, 26, 9, 12, 31, 12, 15, 22, 13, 12, 71, 36, 9, 10, 1, 18, 5, 10, 15, 8, 63, 30, 13, 12, 31, 4, 13, 24, 43, 16, 1, 20, 79, 42, 7, 4, 13, 22, 3, 28, 11, 22, 3, 2, 31, 6, 11, 12, 9, 10, 7, 12, 59, 18, 15, 8, 1, 34, 5, 18, 9, 20, 13, 30, 7, 18, 1, 10, 25, 10, 7, 18, 19, 4, 1, 6, 11, 34, 7, 2, 31]

def off (k : ℕ) : ℕ := P.getD k 0

def chk (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, q => if p < q * q then true else if p % q = 0 then false else chk p f (q + 1)

theorem chk_spec (p : ℕ) : ∀ f q, chk p f q = true → ∀ d, q ≤ d → d < q + f → d * d ≤ p →
    p % d ≠ 0 := by
  intro f
  induction f with
  | zero => intro q _ d h1 h2; omega
  | succ f ih =>
    intro q h d h1 h2 h3
    simp only [chk] at h
    split_ifs at h with ha hb
    · have := Nat.mul_le_mul h1 h1
      omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hb
      · exact ih (q + 1) h d hlt (by omega) h3

def T (k : ℕ) : Prop := chk ((4601 + k) ^ 2 + off k) 4901 2 = true ∧ 1 ≤ off k ∧ off k ≤ 92

instance (k : ℕ) : Decidable (T k) := by unfold T; infer_instance

theorem c0 : ∀ j < 50, T (50 * 0 + j) := by
  decide +kernel

theorem c1 : ∀ j < 50, T (50 * 1 + j) := by
  decide +kernel

theorem c2 : ∀ j < 50, T (50 * 2 + j) := by
  decide +kernel

theorem c3 : ∀ j < 50, T (50 * 3 + j) := by
  decide +kernel

theorem c4 : ∀ j < 50, T (50 * 4 + j) := by
  decide +kernel

theorem c5 : ∀ j < 50, T (50 * 5 + j) := by
  decide +kernel

theorem all (k : ℕ) (hk : k < 300) : T k := by
  have h := Nat.div_add_mod k 50
  have hr : k % 50 < 50 := Nat.mod_lt _ (by norm_num)
  have hq : k / 50 < 6 := by omega
  rw [← h]
  generalize k / 50 = c at hq
  interval_cases c
  · exact c0 _ hr
  · exact c1 _ hr
  · exact c2 _ hr
  · exact c3 _ hr
  · exact c4 _ hr
  · exact c5 _ hr

theorem prime_of (p : ℕ) (h2 : 2 ≤ p) (hp : p < 4902 * 4902) (hc : chk p 4901 2 = true) :
    p.Prime := by
  by_contra hnp
  have hm := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [pow_two] at hsq
  have hq2 := hm.two_le
  have hqB : p.minFac < 4902 := by
    by_contra h
    have h' : 4902 ≤ p.minFac := by omega
    have := Nat.mul_le_mul h' h'
    omega
  exact chk_spec p 4901 2 hc _ hq2 (by omega) hsq (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

end OMA.A069160Cert

open OMA.A069160Cert in
theorem OMA.solution : OMA.R_oeis_a069160_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 _
  obtain ⟨k, rfl⟩ : ∃ k, n = 4601 + k := ⟨n - 4601, by omega⟩
  obtain ⟨hok, ho1, ho92⟩ := all k (by omega)
  have hsq : (4601 + k) ^ 2 ≤ 4900 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq0 : 4601 ^ 2 ≤ (4601 + k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsucc : (4601 + k + 1) ^ 2 = (4601 + k) ^ 2 + 2 * (4601 + k) + 1 := by ring
  refine ⟨(4601 + k) ^ 2 + off k, prime_of _ (by omega) (by omega) hok, by omega, ?_⟩
  rw [hsucc]
  omega

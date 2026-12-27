import OMAReductions.R_oeis_a237657_R1
import Mathlib

-- Reduction oeis-a237657.R1.H3.R1 of step oeis-a237657.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a237657_R1_H3_R1

/-!
H3 asks, for every `n > 5`, for a prime `p` with `n < p < 2 n` whose index `pi(p)` is prime.
Route: put `k = pi(n)`.  A prime `q` with `k < q < 6 k / 5` (H1, Nagura 1952) satisfies
`q <= pi(2 n)` by H2 (`6 pi(n) <= 5 pi(2 n)`, a corollary of the Rosser-Schoenfeld bounds).
Then `p = nth prime q` has `pi(p) = q` prime, `pi(p) > pi(n)` gives `n < p`, and `pi(p) <= pi(2 n)`
gives `p <= 2 n`, hence `p < 2 n`.  Both hypotheses are needed only from `n >= 97`
(where `pi(n) >= 25`); the cases `6 <= n <= 96` are proved below with explicit primes.
-/

/-- Nagura (1952): for `x >= 25` there is a prime strictly between `x` and `6 x / 5`. -/
def H1 : Prop := ∀ x : ℕ, 25 ≤ x → ∃ q, q.Prime ∧ x < q ∧ 5 * q < 6 * x

/-- Ratio bound for the prime-counting function, from `n >= 97` on. -/
def H2 : Prop := ∀ n : ℕ, 97 ≤ n → 6 * Nat.primeCounting n ≤ 5 * Nat.primeCounting (2 * n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a235112.R1.lean (via LTS Wiki)
theorem counting_nth_prime (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime k)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq k)

theorem lt_of_primeCounting_lt {n p : ℕ} (h : Nat.primeCounting n < Nat.primeCounting p) :
    n < p := by
  by_contra hc
  have := Nat.monotone_primeCounting (not_lt.mp hc)
  omega

theorem le_of_primeCounting_le {p m : ℕ} (hp : p.Prime)
    (h : Nat.primeCounting p ≤ Nat.primeCounting m) : p ≤ m := by
  by_contra hc
  have hmp : m + 1 ≤ p := by omega
  have h1 : Nat.primeCounting p = Nat.count Nat.Prime p + 1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    change Nat.count Nat.Prime (p + 1) = _
    rw [Nat.count_succ, if_pos hp]
  have h2 : Nat.primeCounting m = Nat.count Nat.Prime (m + 1) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    rfl
  have h3 : Nat.count Nat.Prime (m + 1) ≤ Nat.count Nat.Prime p := Nat.count_monotone _ hmp
  omega

theorem witness {n p : ℕ} (hp : p.Prime) (hq : (Nat.primeCounting p).Prime) (h1 : n < p)
    (h2 : p < 2 * n) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting p).Prime :=
  ⟨p, hp, h1, h2, hq⟩

set_option maxRecDepth 100000 in
theorem small_cases (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 96) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting p).Prime := by
  have e11 : Nat.primeCounting 11 = 5 := by decide
  have e17 : Nat.primeCounting 17 = 7 := by decide
  have e31 : Nat.primeCounting 31 = 11 := by decide
  have e41 : Nat.primeCounting 41 = 13 := by decide
  have e59 : Nat.primeCounting 59 = 17 := by decide
  have e67 : Nat.primeCounting 67 = 19 := by decide
  have e83 : Nat.primeCounting 83 = 23 := by decide
  have e109 : Nat.primeCounting 109 = 29 := by decide
  rcases (show n ≤ 10 ∨ (11 ≤ n ∧ n ≤ 16) ∨ (17 ≤ n ∧ n ≤ 30) ∨ (31 ≤ n ∧ n ≤ 40) ∨
      (41 ≤ n ∧ n ≤ 58) ∨ (59 ≤ n ∧ n ≤ 66) ∨ (67 ≤ n ∧ n ≤ 82) ∨ 83 ≤ n by omega) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact witness (p := 11) (by norm_num) (by rw [e11]; norm_num) (by omega) (by omega)
  · exact witness (p := 17) (by norm_num) (by rw [e17]; norm_num) (by omega) (by omega)
  · exact witness (p := 31) (by norm_num) (by rw [e31]; norm_num) (by omega) (by omega)
  · exact witness (p := 41) (by norm_num) (by rw [e41]; norm_num) (by omega) (by omega)
  · exact witness (p := 59) (by norm_num) (by rw [e59]; norm_num) (by omega) (by omega)
  · exact witness (p := 67) (by norm_num) (by rw [e67]; norm_num) (by omega) (by omega)
  · exact witness (p := 83) (by norm_num) (by rw [e83]; norm_num) (by omega) (by omega)
  · exact witness (p := 109) (by norm_num) (by rw [e109]; norm_num) (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem large_cases (hH1 : H1) (hH2 : H2) (n : ℕ) (hn : 97 ≤ n) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting p).Prime := by
  have e97 : Nat.primeCounting 97 = 25 := by decide
  have hk : 25 ≤ Nat.primeCounting n := e97 ▸ Nat.monotone_primeCounting hn
  obtain ⟨q, hq, hkq, hq6⟩ := hH1 _ hk
  have hr := hH2 n hn
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hpi : Nat.primeCounting (Nat.nth Nat.Prime (q - 1)) = q := by
    rw [counting_nth_prime]; omega
  have hpp : (Nat.nth Nat.Prime (q - 1)).Prime := Nat.prime_nth_prime _
  refine ⟨Nat.nth Nat.Prime (q - 1), hpp, ?_, ?_, ?_⟩
  · exact lt_of_primeCounting_lt (by rw [hpi]; exact hkq)
  · have hle : Nat.nth Nat.Prime (q - 1) ≤ 2 * n :=
      le_of_primeCounting_le hpp (by rw [hpi]; omega)
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have h2 : 2 ∣ Nat.nth Nat.Prime (q - 1) := h ▸ dvd_mul_right 2 n
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2
      omega
  · rw [hpi]; exact hq

theorem main : H1 → H2 → OMA.R_oeis_a237657_R1.H3 := by
  intro hH1 hH2
  unfold OMA.R_oeis_a237657_R1.H3
  intro n hn
  by_cases hs : n ≤ 96
  · exact small_cases n (by omega) hs
  · exact large_cases hH1 hH2 n (by omega)

end OMA.R_oeis_a237657_R1_H3_R1

import OMAReductions.R_oeis_a218797_R1

/-!
# Reduction oeis-a218797.R1.H2.R2

Take the first prime to be 3 and center the other two at n-2 with offset d.
Their quadratic target is Q = 9 + 2(n-2)² + 2d². Odd primes give Q ≡ 3
modulo 8, excluding squares. Count offsets giving a prime power, then
remove the possible higher powers even without requiring prime bases
or the two linear forms to be prime in that error estimate.

The allowance is of order n^(3/4). This leaves room above the elementary
asymptotic count of powers of exponent at least three up to 4n², since
there are O(n^(2/3)) bases and O(log n) exponents and Q increases in d.
That observation gives no uniform estimate at the specified small cutoff.
Both quantitative bounds below are open.
Credit: @TheBeems
-/

namespace OMA.R_oeis_a218797_R1_H2_R2

open Classical

private theorem not_square (b : ℕ) : b ^ 2 % 8 ≠ 3 := by
  rw [pow_two, Nat.mul_mod b b 8]
  have hlt : b % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize hb : b % 8 = r at hlt ⊢
  interval_cases r <;> decide

private theorem centered (n d : ℕ) (hd : d ≤ n - 2) :
    3 ^ 2 + (n - 2 - d) ^ 2 + (n - 2 + d) ^ 2 =
      9 + 2 * (n - 2) ^ 2 + 2 * d ^ 2 := by
  let t := n - 2 - d
  have hsum : t + d = n - 2 := Nat.sub_add_cancel hd
  change 3 ^ 2 + t ^ 2 + (n - 2 + d) ^ 2 = 9 + 2 * (n - 2) ^ 2 + 2 * d ^ 2
  rw [← hsum]
  ring

/-- Lower bound on the count allowing prime powers in the quadratic. -/
def H1 : Prop := ∀ n : ℕ, 1828 < n →
  let Q := fun d : ℕ => 9 + 2 * (n - 2) ^ 2 + 2 * d ^ 2
  Nat.sqrt (n * n.sqrt) / 256 <
    ((Finset.range (n - 4)).filter (fun d =>
      (n - 2 - d).Prime ∧ (n - 2 + d).Prime ∧ Q d % 8 = 3 ∧
      ∃ b k : ℕ, b.Prime ∧ 0 < k ∧ Q d = b ^ k)).card

/-- A separate Diophantine bound with no primality constraints. -/
def H2 : Prop := ∀ n : ℕ, 1828 < n →
  let Q := fun d : ℕ => 9 + 2 * (n - 2) ^ 2 + 2 * d ^ 2
  ((Finset.range (n - 4)).filter (fun d =>
      Q d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q d = b ^ k)).card ≤
    Nat.sqrt (n * n.sqrt) / 256

theorem main : H1 → H2 → OMA.R_oeis_a218797_R1.H2 := by
  intro h₁ h₂ n _ hn
  let Q := fun d : ℕ => 9 + 2 * (n - 2) ^ 2 + 2 * d ^ 2
  let A := ((Finset.range (n - 4)).filter (fun d =>
      (n - 2 - d).Prime ∧ (n - 2 + d).Prime ∧ Q d % 8 = 3 ∧
      ∃ b k : ℕ, b.Prime ∧ 0 < k ∧ Q d = b ^ k))
  let B := ((Finset.range (n - 4)).filter (fun d =>
      Q d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q d = b ^ k))
  have hlt : B.card < A.card := lt_of_le_of_lt (h₂ n hn) (h₁ n hn)
  have hx : ∃ d ∈ A, d ∉ B := by
    by_contra! h
    exact (not_le_of_gt hlt) (Finset.card_le_card (show A ⊆ B from fun _ hd => h _ hd))
  obtain ⟨d, hd, hbad⟩ := hx
  simp only [A, Finset.mem_filter] at hd
  obtain ⟨hrange, hq, hr, hmod, b, k, hb, hk, heq⟩ := hd
  have hk1 : k = 1 := by
    by_cases h3 : 3 ≤ k
    · exfalso
      apply hbad
      simp only [B, Finset.mem_filter]
      exact ⟨hrange, hmod, b, k, hb.two_le, h3, heq⟩
    by_cases h2 : k = 2
    · rw [heq, h2] at hmod
      exact (not_square b hmod).elim
    omega
  have hp : (Q d).Prime := by
    rw [heq, hk1, pow_one]
    exact hb
  have hdlt := Finset.mem_range.mp hrange
  refine ⟨3, n - 2 - d, n - 2 + d, by omega, by omega, by omega,
    Nat.prime_three, hq, hr, ?_⟩
  rw [centered n d (by omega)]
  exact hp

end OMA.R_oeis_a218797_R1_H2_R2

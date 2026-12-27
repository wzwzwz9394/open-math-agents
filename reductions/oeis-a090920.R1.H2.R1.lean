import OMAReductions.R_oeis_a090920_R1

namespace OMA.R_oeis_a090920_R1_H2_R1

open OMA.S_oeis_a090920

/-- Units-digit coprimality sieve for `concat n k` (`n > 3000`): whenever `k % 10 ∈ {1, 3, 7, 9}`, `concat n k` is coprime to `10` (`2 ∤ concat n k` and `5 ∤ concat n k`) and is prime as soon as no prime `q` with `q ≠ 2`, `q ≠ 5`, and `q^2 ≤ concat n k` divides it. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3000 < n → 1 ≤ k → k % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q ^ 2 ≤ concat n k → ¬ q ∣ concat n k) →
    (concat n k).Prime

/-- Existence of `k < n^2` with `k % n = 1` and `k % 10 ∈ {1, 3, 7, 9}` surviving prime trial division outside `{2, 5}` up to `√(concat n k)` for `n > 3000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    ∃ k : ℕ, 1 ≤ k ∧ k % n = 1 ∧ k < n ^ 2 ∧ k % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q ^ 2 ≤ concat n k → ¬ q ∣ concat n k)

theorem main : H1 → H2 → OMA.R_oeis_a090920_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨k, hk1, hmod, hlt, h10, hsieve⟩ := h2 n hn
  exact ⟨k, hk1, hmod, hlt, h1 n k hn hk1 h10 hsieve⟩

end OMA.R_oeis_a090920_R1_H2_R1

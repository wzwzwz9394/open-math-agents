import OMAReductions.R_oeis_a088280_R1

namespace OMA.R_oeis_a088280_R1_H2_R1

/-- Eliminates the `= 1` branch and proves that every multiple of `3` (`n ≥ 2, 3 ∣ n`) produces a composite palindrome divisible by `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse ≠ 1 ∧
    (3 ∣ n →
      ¬ (n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse).Prime)

/-- Remaining finiteness of prime palindrome extensions among indices `n ≥ 2` not divisible by `3`. -/
def H2 : Prop :=
  Set.Finite {n : ℕ | 2 ≤ n ∧ ¬ 3 ∣ n ∧
    (n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse).Prime}

theorem main : H1 → H2 → OMA.R_oeis_a088280_R1.H2 := by
  intro h1 h2
  refine h2.subset ?_
  intro n hn
  rcases hn with ⟨hn2, h1_or_p⟩
  obtain ⟨hne1, hnot3⟩ := h1 n hn2
  rcases h1_or_p with heq1 | hp
  · exact absurd heq1 hne1
  · exact ⟨hn2, fun h3 => hnot3 h3 hp, hp⟩

end OMA.R_oeis_a088280_R1_H2_R1

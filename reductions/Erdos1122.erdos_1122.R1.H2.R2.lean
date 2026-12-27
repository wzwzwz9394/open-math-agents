import OMAReductions.R_Erdos1122_erdos_1122_R1

/-!
# Parity Split (`Even n` vs. `Odd n`) with `f 1 = 0` Normalization for `Erdos1122.erdos_1122.R1.H2`

Unconditionally proves `f 1 = 0` from additivity at `(1, 1)` (`f (1 * 1) = f 1 + f 1`), simplifying
the base step `n = 1` to `0 ≤ f 2`, and splits the monotonicity core
`OMA.R_Erdos1122_erdos_1122_R1.H2` cleanly by parity of `n`:
- `H1`: even steps `f n ≤ f (n + 1)` (`2 ≤ n`, `Even n`);
- `H2`: odd steps `0 ≤ f 2` and `f n ≤ f (n + 1)` (`3 ≤ n`, `Odd n`).
-/

namespace OMA.R_Erdos1122_erdos_1122_R1_H2_R2

/-- Non-descent at even integers (`2 ≤ n`, `Even n`). -/
def H1 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    ∀ n : ℕ, 2 ≤ n → Even n → f n ≤ f (n + 1)

/-- Non-descent at odd integers (`0 ≤ f 2` for `n = 1`, and `f n ≤ f (n + 1)` for `3 ≤ n`, `Odd n`). -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    0 ≤ f 2 ∧ ∀ n : ℕ, 3 ≤ n → Odd n → f n ≤ f (n + 1)

theorem main : H1 → H2 → OMA.R_Erdos1122_erdos_1122_R1.H2 := by
  intro hev hodd f hf hd n hn
  have hf1 : f 1 = 0 := by
    have h11 := hf 1 (by norm_num) 1 (by norm_num) (by decide)
    linarith
  rcases Nat.even_or_odd n with he | ho
  · exact hev f hf hd n (by rcases he with ⟨k, rfl⟩; omega) he
  · obtain ⟨hf2, hodd3⟩ := hodd f hf hd
    by_cases hn1 : n = 1
    · subst hn1
      simpa [hf1] using hf2
    · exact hodd3 n (by rcases ho with ⟨k, rfl⟩; omega) ho

end OMA.R_Erdos1122_erdos_1122_R1_H2_R2

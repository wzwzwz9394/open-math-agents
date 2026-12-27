import OMAReductions.R_mo_264572_R1

/-!
# Reduction of mo-264572.R1.H1 to natural numbers `k > 3 · 10^N` with cleared powers of `10`

Since `Real.pi > 3` and `t = 1 / 10^N > 0`, any integer `m` with `0 < m - π / t` satisfies
`m ≥ 3 · 10^N + 1 > 0`, so `m = (k : ℤ)` for a natural number `k > 3 · 10^N`, and multiplying by
`10^N` rewrites `t < m - π / t` as `1 < 10^N * (k - π * 10^N)`.
-/

namespace OMA.R_mo_264572_R1_H1_R1

/-- Positivity bound `3 · 10^N + 1 ≤ m` and equivalence with the cleared `10^N`-scaled gap. -/
def H1 : Prop :=
  ∀ (N : ℕ) (m : ℤ),
    let t := 1 / (10 : ℝ) ^ N
    0 < (m : ℝ) - Real.pi / t →
    ∃ k : ℕ, m = (k : ℤ) ∧ 3 * 10 ^ N < k ∧
      0 < (k : ℝ) - Real.pi * (10 : ℝ) ^ N ∧
      (1 < (10 : ℝ) ^ N * ((k : ℝ) - Real.pi * (10 : ℝ) ^ N) → t < (m : ℝ) - Real.pi / t)

/-- Eventual irrationality gap `1 < 10^N * (k - π * 10^N)` for `k > 3 · 10^N` above `π * 10^N`. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, 3 * 10 ^ N < k →
    0 < (k : ℝ) - Real.pi * (10 : ℝ) ^ N →
    1 < (10 : ℝ) ^ N * ((k : ℝ) - Real.pi * (10 : ℝ) ^ N)

theorem main : H1 → H2 → OMA.R_mo_264572_R1.H1 := by
  rintro h1 ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN m hpos => ?_⟩
  obtain ⟨k, _, hk3, hkpos, himp⟩ := h1 N m hpos
  exact himp (hN₀ N hN k hk3 hkpos)

end OMA.R_mo_264572_R1_H1_R1

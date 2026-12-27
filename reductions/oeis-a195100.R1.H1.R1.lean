import OMAReductions.R_oeis_a195100_R1

/-!
# Reduction of oeis-a195100.R1.H1 from continuous real `x` to pure `ℕ` integer intervals

Discretizing `x : ℝ` via `m = ⌊x⌋₊` gives `m ≤ x < m + 1` and `(Nat.log 2 m : ℝ) * log 2 ≤ log x`
for `x ≥ 3`. Hence a prime `p` in the pure integer window `m + 1 < p ≤ m + K * (Nat.log 2 m) ^ 2`
automatically lies in `(x, x + (K / (log 2)^2) * (log x)^2]`.
-/

namespace OMA.R_oeis_a195100_R1_H1_R1

/-- Continuous-to-discrete bridge via `⌊x⌋₊` and base-2 integer logarithm `Nat.log 2 ⌊x⌋₊`. -/
def H1 : Prop :=
  ∀ (K : ℕ) (x : ℝ), 1 ≤ K → (3 : ℝ) ≤ x →
    ∀ p : ℕ, ⌊x⌋₊ + 1 < p → p ≤ ⌊x⌋₊ + K * (Nat.log 2 ⌊x⌋₊) ^ 2 →
      x < (p : ℝ) ∧ (p : ℝ) ≤ x + ((K : ℝ) / (Real.log 2) ^ 2) * (Real.log x) ^ 2

/-- Pure `ℕ` short-interval prime existence `(m + 1, m + K * (Nat.log 2 m)^2]`. -/
def H2 : Prop :=
  ∃ K M : ℕ, 1 ≤ K ∧ 3 ≤ M ∧ ∀ m : ℕ, M ≤ m →
    ∃ p : ℕ, p.Prime ∧ m + 1 < p ∧ p ≤ m + K * (Nat.log 2 m) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a195100_R1.H1 := by
  intro hbridge ⟨K, M, hK1, hM3, hnat⟩
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / (Real.log 2) ^ 2, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(M : ℝ), fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (show (3 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM3).trans hx
  have hmM : M ≤ ⌊x⌋₊ := Nat.le_floor hx
  obtain ⟨p, hp, hlo, hhi⟩ := hnat ⌊x⌋₊ hmM
  obtain ⟨hxlo, hxhi⟩ := hbridge K x hK1 hx3 p hlo hhi
  exact ⟨p, hp, hxlo, hxhi⟩

end OMA.R_oeis_a195100_R1_H1_R1

import OMAReductions.R_oeis_a139772_R1

namespace OMA.R_oeis_a139772_R1_H2_R1

open OMA.S_oeis_a139772 Filter Topology Asymptotics

/-- Eliminates `sSup`, `Real.log`, and `Real.exp` from the bulk constant enclosure by proving that `(4.1691)^(m₀^2) < a(m₀)` at some `m₀ > 0` together with a uniform exponential upper base `1 < u < 4.1739` (`a(m) ≤ u^(m^2)` for all `m > 0`) implies `4.1691 < Real.exp bulk ∧ Real.exp bulk < 4.1739`. -/
def H1 : Prop :=
  let bulk : ℝ := sSup ((fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0)
  (∃ m₀ : ℕ, 0 < m₀ ∧ (4.1691 : ℝ) ^ (m₀ ^ 2) < (a m₀ : ℝ)) →
  (∃ u : ℝ, 1 < u ∧ u < 4.1739 ∧ ∀ m : ℕ, 0 < m → (a m : ℝ) ≤ u ^ (m ^ 2)) →
  4.1691 < Real.exp bulk ∧ Real.exp bulk < 4.1739

/-- Direct power bounds on `a(m)` together with the asymptotic finite-size expansion `a(n) ~ α · β^n · (Real.exp bulk)^(n^2)`. -/
def H2 : Prop :=
  let bulk : ℝ := sSup ((fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0)
  (∃ m₀ : ℕ, 0 < m₀ ∧ (4.1691 : ℝ) ^ (m₀ ^ 2) < (a m₀ : ℝ)) ∧
  (∃ u : ℝ, 1 < u ∧ u < 4.1739 ∧ ∀ m : ℕ, 0 < m → (a m : ℝ) ≤ u ^ (m ^ 2)) ∧
  ∃ α β : ℝ, 0.933 < α ∧ α < 0.979 ∧ 0.4619 < β ∧ β < 0.4696 ∧
    ((fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n => α * β ^ n * (Real.exp bulk) ^ (n ^ 2)))

theorem main : H1 → H2 → OMA.R_oeis_a139772_R1.H2 := by
  intro h1 ⟨hlo, hhi, hrest⟩
  dsimp only [OMA.R_oeis_a139772_R1.H2]
  obtain ⟨hl, hu⟩ := h1 hlo hhi
  exact ⟨hl, hu, hrest⟩

end OMA.R_oeis_a139772_R1_H2_R1

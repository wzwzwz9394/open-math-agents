import OMAReductions.R_oeis_a168568_R1

namespace OMA.R_oeis_a168568_R1_H1_R1

/-- Bounded threshold existence `B < 4373`, certified by `q = 4373` with `(4373^2 - 29) / 100 = 191231` prime. -/
def H1 : Prop :=
  ∀ B : ℕ, B < 4373 →
    ∃ q : ℕ, B < q ∧ Nat.Prime q ∧ q % 50 = 23 ∧ Nat.Prime ((q ^ 2 - 29) / 100)

/-- Remaining unbounded thresholds `4373 ≤ B`. -/
def H2 : Prop :=
  ∀ B : ℕ, 4373 ≤ B →
    ∃ q : ℕ, B < q ∧ Nat.Prime q ∧ q % 50 = 23 ∧ Nat.Prime ((q ^ 2 - 29) / 100)

theorem main : H1 → H2 → OMA.R_oeis_a168568_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a168568_R1.H1
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set B := hfin.toFinset.sup id
  have hex : ∃ q : ℕ, B < q ∧ Nat.Prime q ∧ q % 50 = 23 ∧ Nat.Prime ((q ^ 2 - 29) / 100) := by
    by_cases hlt : B < 4373
    · exact h1 B hlt
    · exact h2 B (by omega)
  obtain ⟨q, hBq, hq⟩ := hex
  have hmem : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hq
  have hle : q ≤ B := Finset.le_sup (f := id) hmem
  omega

end OMA.R_oeis_a168568_R1_H1_R1

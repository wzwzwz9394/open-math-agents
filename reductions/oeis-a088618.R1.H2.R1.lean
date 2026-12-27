import OMAReductions.R_oeis_a088618_R1

namespace OMA.R_oeis_a088618_R1_H2_R1

open OMA.S_oeis_a088618

/-- Evaluates the first four greedy choices `terms 4 = [1, 5, 13, 3]`, proving that every non-5-divisible odd `m < 7` (`m = 1, 3`) is permanently present in `terms k` for all `k ≥ 4`. -/
def H1 : Prop :=
  ∀ m : ℕ, m < 7 → Odd m → ¬ 5 ∣ m →
    ∀ K : ℕ, ∃ k ≥ K, m ∈ terms k

/-- Remaining late-stage candidate/presence property for odd non-multiples of `5` with `7 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m → Odd m → ¬ 5 ∣ m → ∀ K : ℕ, ∃ k ≥ K,
    m ∈ terms k ∨ ∀ j < (terms k).length, ¬ (catList ((terms k).drop j ++ [m])).Prime

theorem main : H1 → H2 → OMA.R_oeis_a088618_R1.H2 := by
  intro h1 h2 m hodd hnot5 K
  by_cases hlt : m < 7
  · obtain ⟨k, hk, hmem⟩ := h1 m hlt hodd hnot5 K
    exact ⟨k, hk, Or.inl hmem⟩
  · exact h2 m (by omega) hodd hnot5 K

end OMA.R_oeis_a088618_R1_H2_R1

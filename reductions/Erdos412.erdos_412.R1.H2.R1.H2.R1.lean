import OMAReductions.R_Erdos412_erdos_412_R1_H2_R1

/-!
# Unconditional `n ∈ {2, 4, 8}` Orbit Discharges and Mod-4 Split (`n ≡ 2` vs. `n ≡ 0 (mod 4)`) for `Erdos412.erdos_412.R1.H2.R1.H2`

Unconditionally proves that the initial `σ₁`-orbit of `2` visits `2 → 3 → 4 → 7 → 8`, discharging
`n = 2`, `n = 4`, and `n = 8` directly (`i = 0`, `j ∈ {0, 2, 4}`), and splits the remaining even
seeds cleanly modulo `4`:
- `H1`: singly even seeds `n ≥ 6` with `n % 4 = 2`;
- `H2`: doubly even seeds `n ≥ 12` with `n % 4 = 0`.
-/

namespace OMA.R_Erdos412_erdos_412_R1_H2_R1_H2_R1

open ArithmeticFunction.sigma

private lemma sigma_one_two : σ 1 2 = 3 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

private lemma sigma_one_three : σ 1 3 = 4 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

private lemma sigma_one_four : σ 1 4 = 7 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

private lemma sigma_one_seven : σ 1 7 = 8 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

/-- Singly even seeds (`6 ≤ n`, `n % 4 = 2`) meet the `σ₁`-orbit of `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 4 = 2 → ∃ i j : ℕ, (σ 1)^[i] n = (σ 1)^[j] 2

/-- Doubly even seeds (`12 ≤ n`, `n % 4 = 0`) meet the `σ₁`-orbit of `2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n % 4 = 0 → ∃ i j : ℕ, (σ 1)^[i] n = (σ 1)^[j] 2

theorem main : H1 → H2 → OMA.R_Erdos412_erdos_412_R1_H2_R1.H2 := by
  intro hsingly hdoubly n hn hev
  obtain ⟨k, rfl⟩ := hev
  by_cases h2 : k + k = 2
  · rw [h2]
    exact ⟨0, 0, rfl⟩
  · by_cases h4 : k + k = 4
    · rw [h4]
      exact ⟨0, 2, by simp [Function.iterate_succ_apply', sigma_one_two, sigma_one_three]⟩
    · by_cases h8 : k + k = 8
      · rw [h8]
        exact ⟨0, 4, by
          simp [Function.iterate_succ_apply', sigma_one_two, sigma_one_three,
            sigma_one_four, sigma_one_seven]⟩
      · have hmod : (k + k) % 4 = 2 ∨ (k + k) % 4 = 0 := by omega
        rcases hmod with hm2 | hm0
        · exact hsingly (k + k) (by omega) hm2
        · exact hdoubly (k + k) (by omega) hm0

end OMA.R_Erdos412_erdos_412_R1_H2_R1_H2_R1

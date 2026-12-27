import OMAStatements.S_oeis_a085068

namespace OMA.R_oeis_a085068_R4

open OMA.S_oeis_a085068

/-- The iterate can be taken to be at most the base-three logarithm
of the start whenever a divisibility witness occurs within that range. -/
def H1 : Prop :=
  ∀ n j : ℕ, j < Nat.log 3 n →
    3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.log 3 n ∧
      ∃ z : ℤ, (step^[k]) (n : ℚ) = (z : ℚ)

/-- The remaining starts have no integer visit within the base-three logarithm. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ j < Nat.log 3 n, ¬ 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ z : ℤ, (step^[k]) (n : ℚ) = (z : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085068.main := by
  intro early late n hn
  by_cases hit : ∃ j < Nat.log 3 n, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n
  · obtain ⟨j, hj, hd⟩ := hit
    obtain ⟨k, hk, _, hz⟩ := early n j hj hd
    exact ⟨k, hk, hz⟩
  · apply late n hn
    exact fun j hj hd => hit ⟨j, hj, hd⟩

end OMA.R_oeis_a085068_R4

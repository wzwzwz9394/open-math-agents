import OMAReductions.R_Erdos10_erdos_10_R1

namespace OMA.R_Erdos10_erdos_10_R1_H2_R3

/-- Binary carrying inserts one power at a cost of at most one new digit. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ), ∃ T : Finset ℕ, T.card ≤ S.card + 1 ∧
    (∑ i ∈ T, 2 ^ i : ℕ) = 2 ^ e + ∑ i ∈ S, 2 ^ i

/-- Only the progression 4m+1 needs a uniform bound. -/
def H2 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ k ∧
      4 * m + 1 = p + ∑ i ∈ S, 2 ^ i

theorem carry : H1 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro e
    by_cases he : e ∈ S
    · obtain ⟨T, ht, hsum⟩ := ih (S.erase e) (Finset.erase_ssubset he) (e + 1)
      refine ⟨T, ht.trans (Nat.add_le_add_right (Finset.card_le_card (Finset.erase_subset e S)) 1), ?_⟩
      have hs := Finset.add_sum_erase S (fun i : ℕ => (2 : ℕ) ^ i) he
      rw [hsum, pow_succ]
      omega
    · exact ⟨insert e S, by simp [he], Finset.sum_insert he⟩

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_R1.H2 := by
  rintro hcarry ⟨k, M, h⟩
  refine ⟨k + 1, 4 * M + 1, ?_⟩
  rintro n hn ⟨a, ha⟩
  obtain ⟨p, hp, S, hs, heq⟩ := h (n / 4) (by omega)
  refine ⟨p, hp, ?_⟩
  by_cases hrem : n % 4 = 1
  · exact ⟨S, by omega, by omega⟩
  · obtain ⟨T, ht, hsum⟩ := hcarry S 1
    rw [pow_one] at hsum
    exact ⟨T, by omega, by omega⟩

end OMA.R_Erdos10_erdos_10_R1_H2_R3

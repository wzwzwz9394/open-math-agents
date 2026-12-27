import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1

namespace OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R1

open Erdos1109
open scoped Pointwise

/-- Greedy Sidon extraction. For a maximal Sidon subset B, every omitted x
satisfies x + b = c + d or 2*x = c + d with b,c,d in B. The first
family also covers B, so at most two copies of B³ suffice. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, ∃ B : Finset ℕ, B ⊆ A ∧ A.card ≤ 2 * B.card ^ 3 ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → a = c ∨ a = d

/-- Only the case of distinct unordered pair sums remains, including diagonals. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → a = c ∨ a = d) →
    (∀ a ∈ B, ∀ b ∈ B, Squarefree (a + b)) → B.card ^ k ≤ C * N

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H2 := by
  intro extract bound m hm
  obtain ⟨C, N₀, hC, h⟩ := bound (3 * m) (by omega)
  refine ⟨2 ^ m * C, N₀, Nat.mul_pos (by positivity) hC, ?_⟩
  intro N hN
  let S : Set ℕ := {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ n ∈ A + A, Squarefree n) ∧ A.card = k}
  have hne : S.Nonempty := ⟨0, ∅, by simp⟩
  have hb : BddAbove S := by
    refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro k ⟨A, hA, _, rfl⟩
    exact Finset.card_le_card hA
  obtain ⟨A, hA, hs, he⟩ := Nat.sSup_mem hne hb
  change A.card = f N at he
  obtain ⟨B, hB, hsize, hsid⟩ := extract A
  have hpow := h N hN B (hB.trans hA) hsid (by
    intro a ha b hb'
    exact hs _ (Finset.mem_add.mpr ⟨a, hB ha, b, hB hb', rfl⟩))
  rw [← he]
  calc
    A.card ^ m ≤ (2 * B.card ^ 3) ^ m := Nat.pow_le_pow_left hsize m
    _ = 2 ^ m * B.card ^ (3 * m) := by rw [mul_pow, pow_mul]
    _ ≤ 2 ^ m * (C * N) := Nat.mul_le_mul_left _ hpow
    _ = _ := (mul_assoc _ _ _).symm

end OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R1

import OMAReductions.R_Lemoine_lemoine_conjecture_extension_R1
import Mathlib

private def Q (m : ℕ) : Prop :=
  ∃ B ∈ [13, 230], 1 < m ∧ m < B * B ∧ m.Coprime (min (m - 1) B).factorial

private instance (m : ℕ) : Decidable (Q m) := by
  unfold Q
  infer_instance

private lemma pq {m : ℕ} (h : Q m) : m.Prime := by
  obtain ⟨B, -, d, e, f⟩ := id h
  rw [Nat.coprime_factorial_iff (by omega)] at f
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  rcases min_lt_iff.1 f with g | g
  · omega
  nlinarith

private abbrev A (j : ℕ) : Prop :=
  ∃ q < 80, ∃ a < 14, ∃ b < 12, 2 * q ≤ 2 * j + 9 ∧ Q (2 * j + 9 - 2 * q) ∧ q ≠ 2 ∧ Q q ∧
    2 ^ a ≤ 2 + (2 * j + 9 - 2 * q) * q ∧ 2 + (2 * j + 9 - 2 * q) * q - 2 ^ a ≠ 2 ∧ Q (2 + (2 * j + 9 - 2 * q) * q - 2 ^ a) ∧
    2 ^ b ≤ 2 * (2 * j + 9 - 2 * q) + q ∧ 2 * (2 * j + 9 - 2 * q) + q - 2 ^ b ≠ 2 ∧ Q (2 * (2 * j + 9 - 2 * q) + q - 2 ^ b)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_extension_R1.H1 := by
  have : ∀ a < 5, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n hn ho h
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 9 := ⟨(n - 9) / 2, by obtain ⟨k, rfl⟩ := ho; omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨q, -, a, -, b, -, l, c, d, e, f, g, i, k, m, o⟩ := h
  exact ⟨_, q, _, _, a, b, ⟨by omega, pq c⟩, ⟨d, pq e⟩, ⟨g, pq i⟩, ⟨m, pq o⟩, by omega,
    (Nat.add_sub_cancel' f).symm, (Nat.add_sub_cancel' k).symm⟩

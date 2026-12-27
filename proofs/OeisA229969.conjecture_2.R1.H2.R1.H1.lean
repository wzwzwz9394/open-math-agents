import OMAReductions.R_OeisA229969_conjecture_2_R1_H2_R1
import Mathlib

private def Q (m : ℕ) : Prop :=
  ∃ B ∈ [13, 180, 1470], 1 < m ∧ m < B * B ∧ m.Coprime (min (m - 1) B).factorial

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
  ∃ x ∈ [3, 4, 6, 10, 15], ∃ y < 478, 0 < y ∧ x + y < j + 1007 ∧ Q (2 * y - 1) ∧ Q (2 * (j + 1007 - x - y) - 1) ∧
    Q (2 * x * y - 1) ∧ Q (2 * x * (j + 1007 - x - y) - 1) ∧ Q (2 * y * (j + 1007 - x - y) - 1)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_2_R1_H2_R1.H1 := by
  have : ∀ a < 20, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ hn h
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1007 := ⟨n - 1007, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨x, hx, y, -, a, b, c, d, e, f, g⟩ := h
  exact ⟨x, y, _, a, by omega, by omega, by simpa using hx, pq c, pq d, pq e, pq f, pq g⟩

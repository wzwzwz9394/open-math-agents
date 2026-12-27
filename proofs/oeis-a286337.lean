import OMAStatements.S_oeis_a286337
import Mathlib

open OMA.S_oeis_a286337 Filter Real

lemma T m : tm (2 * m) = tm m ∧ tm (2 * m + 1) = 1 - tm m ∧ tm m < 2 := by
  cases m <;> simp [tm, mul_add] <;> grind

def d : ℕ → ℤ
  | 0 => 0
  | n + 1 => d n + if tm n = tm (n + 1) then 2 else -1

lemma E : ∀ m, d (2 * m) = -d m ∧ d (2 * m + 1) = -1 - d m
  | 0 => by simp [d, tm]
  | m + 1 => by grind [d, T m, T (m + 1), E m]

lemma B n : d n ^ 2 ≤ 2 * n := by
  induction n using Nat.evenOddRec <;> simp [d.eq_1, E] <;> nlinarith

abbrev C := Nat.count (w · = 0)

lemma K : ∀ k, ∃ m ≤ k, let f := 3 * C k - 2 * k + d m; pos k = 4 * m ∧ f = 3 * tm m ∨ pos k = 4 * m + 1 ∧ f = 1 ∨ tm (m + 1) ≤ tm m ∧ (pos k = 4 * m + 2 ∧ f = 3 * tm m - 1 ∨ pos k = 4 * m + 3 ∧ f = 6 * tm m - 3)
  | 0 => ⟨0, by simp [pos, d, tm]⟩
  | k + 1 => by
    obtain ⟨m, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩⟩ := K k <;> rw [C, Nat.count_succ, pos, w, h] <;> refine by_contra fun g => g ⟨m + 1, ?_⟩ <;> grind [d, T m, T (m + 1), T (2 * m), T (2 * m + 1), T (2 * m + 2), T (2 * m + 3)]

theorem OMA.solution : type_of% @OMA.S_oeis_a286337.main := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun | n + 1, _ => abs_le_sqrt ?_⟩) (sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat 9).sqrt))
  have h k : (3 * C k - 2 * k : ℤ) ^ 2 ≤ 4 * k + 18 := by
    have ⟨m, _, _⟩ := K k
    have := abs_le.1 (by grind [T m] : |3 * C k - 2 * k + d m| ≤ 3)
    nlinarith [B m, sq_nonneg (3 * C k - 2 * k + 2 * d m)]
  obtain ⟨q, c, e⟩ : ∃ q, C q = n + 1 ∧ a (n + 1) = q := ⟨_, Nat.count_nth_succ fun f => by
    have := h (2 * n + 9)
    have := Nat.count_le_card f (2 * n + 9)
    by_contra!
    zify [C] at *
    nlinarith, rfl⟩
  have := h q
  rify [c] at this
  simp [e]
  field_simp
  nlinarith

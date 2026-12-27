import OMAStatements.S_oeis_a285970
import Mathlib

open OMA.S_oeis_a285970 Filter Real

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

lemma F n : tm n < 2 ∧ (tm n = tm (n + 1) → n % 2 = 1) := by
  grind [T (n / 2)]

abbrev C := Nat.count (w · = 0)

lemma K : ∀ k, 6 * C k - 4 * k = d (pos k) + 3 * tm (pos k) ∧ pos k ≤ 4 * k ∧ tm (pos k) + tm (pos k + 1) < 2
  | 0 => by simp [pos, d, tm]
  | k + 1 => by
    rw [C, Nat.count_succ, pos]
    grind [d, w, F, K k]

theorem OMA.solution : type_of% @OMA.S_oeis_a285970.main := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun | n + 1, _ => abs_le_sqrt ?_⟩) (sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat 9).sqrt))
  have h k : (3 * C k - 2 * k : ℤ) ^ 2 ≤ 4 * k + 5 := by
    nlinarith [K k, B (pos k), sq_nonneg (d (pos k) - 3)]
  obtain ⟨q, c, e⟩ : ∃ q, C q = n + 1 ∧ a (n + 1) = q := ⟨_, Nat.count_nth_succ fun f => by
    have := h (2 * n + 2)
    have := Nat.count_le_card f (2 * n + 2)
    by_contra!
    zify [C] at *
    nlinarith, rfl⟩
  have := h q
  rify [c] at this
  simp [e]
  field_simp
  nlinarith

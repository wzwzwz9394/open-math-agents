import OMAStatements.S_oeis_a197879
import Mathlib

open OMA.S_oeis_a197879 in
theorem OMA.solution : type_of% @OMA.S_oeis_a197879.main := by
  have h8 : √8 = 2 * √2 := by
    rw [show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs := Real.mul_self_sqrt zero_le_two
  have h0 := Real.sqrt_nonneg 2
  have hl : 1.41 < √2 := by nlinarith
  have hu : √2 < 1.415 := by nlinarith
  refine ⟨fun n hn => ?_, fun n hn ⟨h1, h2⟩ => ?_⟩
  · simp only [a, h8]
    have ht : 0 ≤ √2 * n := by positivity
    have hk := Nat.floor_le ht
    have hk' := Nat.lt_floor_add_one (√2 * n)
    have hne : √2 * n ≠ ⌊√2 * n⌋₊ + 1/2 := fun h =>
      irrational_sqrt_two.mul_natCast (m := n) (by omega) ⟨(2 * ⌊√2 * n⌋₊ + 1) / 2, by push_cast; linarith⟩
    rw [Int.fract, ← Int.natCast_floor_eq_floor ht]
    push_cast
    split_ifs with h
    · have : ⌊n * (2 * √2)⌋₊ = 2 * ⌊√2 * n⌋₊ + 1 :=
        (Nat.floor_eq_iff (by positivity)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      omega
    · have : ⌊n * (2 * √2)⌋₊ = 2 * ⌊√2 * n⌋₊ :=
        (Nat.floor_eq_iff (by positivity)).2 ⟨by push_cast; linarith, by
          push_cast; linarith [lt_of_le_of_ne (not_lt.1 h) (by intro e; apply hne; linarith)]⟩
      omega
  · have k : ∀ m : ℕ, ((⌊(m:ℝ) * (2 * √2)⌋₊ : ℕ) : ℝ) ≤ m * (2 * √2) ∧
        m * (2 * √2) < ⌊(m:ℝ) * (2 * √2)⌋₊ + 1 := fun m =>
      ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
    have := k n
    have := k (n + 1)
    have := k (n + 2)
    simp only [a, h8, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
    generalize ⌊(n:ℝ) * _⌋₊ = x at *
    generalize ⌊((n:ℝ) + 1) * _⌋₊ = y at *
    generalize ⌊((n:ℝ) + 2) * _⌋₊ = z at *
    have : (x:ℝ) + 1 < y ∧ (y:ℝ) < x + 4 ∧ (z:ℝ) < y + 4 ∧ (x:ℝ) + 4 < z := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    norm_cast at this
    omega

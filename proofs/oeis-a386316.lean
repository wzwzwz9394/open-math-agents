import OMAStatements.S_oeis_a386316
import Mathlib

open OMA.S_oeis_a386316 Nat

theorem p {L d u n x w : ℕ} (D : L ^ 2 + 4 * L < 4 * d) (H : ∀ c ≤ (2 * d + 1) ^ 2, 0 < c → c ^ 2 ∣ u + d) (q : 4 * d ^ 2 + 3 * d < u)
    (l : u * (u + 2 * d) ≤ n + L) (g : n ≤ x * (x + w)) : (u + 2) * (u + 2 * d + 2) ≤ (x + 2) * (x + w + 2) := by
  by_contra! e
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 * (u + d) ≤ 2 * x + w by
    by_contra! f
    nlinarith [Nat.mul_le_mul f f])
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (show x * (x + w) < u * (u + 2 * d) by nlinarith)
  have : 2 * j ≤ r := by nlinarith
  have : r < L := by nlinarith
  have := Nat.pow_le_pow_left (show j ≤ L by omega) 2
  obtain ⟨c, _⟩ : ∃ c, c = 4 * d ^ 2 + 4 * (r + 1) + j ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, _⟩ := H c (by nlinarith) (by omega)
  obtain ⟨v, rfl⟩ := exists_eq_pow_of_mul_eq_pow (by simp [_root_.gcd_eq_nat_gcd]) (show c * (c * (4 * q * j) + 1) = w ^ 2 by grind)
  have : 2 * d < v := by nlinarith
  have : v < 2 * d + 1 := by nlinarith
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a386316.main := by
  intro L
  obtain ⟨d, D⟩ : ∃ d, L ^ 2 + 4 * L < 4 * d := ⟨L ^ 2 + 4 * L + 1, by omega⟩
  have H c (h : c ≤ (2 * d + 1) ^ 2) (i : 0 < c) := pow_dvd_pow_of_dvd (dvd_factorial i h) 2
  have := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_of_dvd (by positivity) (H _ le_rfl (by simp)))
  obtain ⟨u, k⟩ := Nat.exists_eq_add_of_le' (show d ≤ ((2 * d + 1) ^ 2)! ^ 2 by nlinarith)
  rw [k] at H this
  have q : 4 * d ^ 2 + 3 * d < u := by nlinarith
  have s n (l : u * (u + 2 * d) ≤ n + L) (h : n ≤ u * (u + 2 * d)) : a n = (u + 2) * (u + 2 * d + 2) := by
    refine IsLeast.csInf_eq ⟨⟨_, _, h, rfl⟩, ?_⟩
    rintro _ ⟨x, y, g, rfl⟩
    obtain t | t := le_total x y <;> obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le t
    · exact p D H q l g
    · linarith [p D H q l (g.trans_eq (mul_comm ..))]
  refine ⟨u * (u + 2 * d) - L, fun i h => ?_⟩
  have : L ≤ u * (u + 2 * d) := by nlinarith
  rw [s, s] <;> omega

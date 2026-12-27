import OMAStatements.S_oeis_a289927
import Mathlib

open OMA.S_oeis_a289927 PowerSeries
-- Original proof by @jleguina.

theorem OMA.solution : type_of% @OMA.S_oeis_a289927.main := by
  obtain ⟨x, e, i, l⟩ : ∃ x, x = (1 + √5) / 2 ∧ x ^ 2 = x + 1 ∧ 1 < x := ⟨_, rfl, Real.goldenRatio_sq, Real.one_lt_goldenRatio⟩
  let F k := x ^ k + (1 - x) ^ k - (1 + (-1) ^ k) / 2
  have q : ∀ k, ∃ z e : ℤ, z = F k ∧ 2 * e - 1 = (-1 : ℝ) ^ k := Nat.twoStepInduction ⟨1, 1, by grind⟩ ⟨1, 0, by grind⟩ fun k ⟨u, e, _⟩ ⟨v, _⟩ => ⟨u + v + 1 - e, e, by grind⟩
  have c k (j : k ≠ 0) : ⌊x ^ k⌋ = F k := by
    obtain ⟨z, -, q, -⟩ := q k
    have p := one_lt_pow₀ l j
    have r : (-1) ^ k = x ^ k * (1 - x) ^ k := by rw [← mul_pow]; congr; grind
    rw [← q, Int.floor_eq_iff.2 (by obtain h | h := neg_one_pow_eq_or ℝ k <;> simp only [F, h] at q r <;> constructor <;> nlinarith)]
  let B : ℚ⟦X⟧ := 1 - X - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 4
  have s : S * B = X + X ^ 2 - X ^ 4 := by
    ext (_ | _ | _ | _ | _ | n) <;> simp [S, B, ← e, (by simpa [F] using c 1 : ⌊x⌋ = 1), mul_add, mul_sub, coeff_mul_X_pow', coeff_X_pow, coeff_X] <;> rify <;> simp [c, F] <;> grind
  refine (and_iff_left_of_imp fun | g, n + 8, _ => ?_).2 ?_
  · apply mul_left_cancel₀ X_ne_zero
    let p := 1 - S - S ^ 2
    linear_combination (norm := (simp only [B, p]; ring)) B ^ 2 * (p * (by ext (_ | n) <;> simp [a, p, S] : X * mk a = p⁻¹ - 1) + p.mul_inv_cancel (by simp [p, S])) + (X * mk a + 1) * (B * s + congr($s ^ 2))
  have := congr(coeff (n + 8) $g)
  simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C] at this
  grind

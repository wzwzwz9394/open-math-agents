import OMAStatements.S_oeis_a278692
import Mathlib

open OMA.S_oeis_a278692 PowerSeries
def b : ℕ → ℤ
  | 0 => 4
  | 1 => 14
  | 2 => 49
  | 3 => 171
  | n + 4 => 4 * b (n + 3) - 2 * b (n + 2) + b (n + 1) - b n
def d n := b (n + 1) ^ 2 - b n * b (n + 2)

theorem OMA.solution : type_of% @OMA.S_oeis_a278692.main := by
  have r n : d (n + 8) + d n = 9 * d (n + 3) + 20 * d (n + 4) + 9 * d (n + 5) := by
    simp [d, b]
    ring
  have k : ∀ n, 0 < b n ∧ 3 * b n ≤ b (n + 1) ∧ 0 ≤ d n ∧ d n ≤ d (n + 3) ∧ d n < b n := Nat.strongRec (by
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | n) _
    iterate 8 decide
    grind [b])
  have e : ∀ n, (a n : ℤ) = b n := Nat.twoStepInduction rfl rfl fun n p q => by
    simp [a, p, q, Int.ediv_eq_iff_of_pos (k n).1]
    grind [d]
  constructor <;> [rintro (_ | _ | _ | _ | n) _; ext (_ | _ | _ | _ | n)] <;> simp [add_mul, sub_mul, pow_succ', mul_assoc, coeff_X, e, b, ← map_ofNat C, -eq_intCast] at * <;> grind

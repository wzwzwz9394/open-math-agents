import OMAStatements.S_oeis_a106521
import Mathlib

open OMA.S_oeis_a106521 PowerSeries Nat

def s : ℕ → ℕ × ℕ
  | 0 => (18, 7)
  | 1 => (38, 13)
  | n + 2 => (10 * (s n).1 + 33 * (s n).2 + 45, 3 * (s n).1 + 10 * (s n).2 + 15)

theorem A : ∀ n, ((s n).1 + 5) ^ 2 + 10 = 11 * (s n).2 ^ 2 ∧ (s n).1 < (s (n + 1)).1 ∧ (s n).2 < (s (n + 1)).2
  | 0 | 1 => by decide
  | n + 2 => by grind [s, A n]

theorem B (m z : ℕ) (h : (m + 5) ^ 2 + 10 = 11 * z ^ 2) : ∃ n, s n = (m, z) := by
  by_cases g : m < 110
  · have : z < 40 := by nlinarith
    have : ∀ m < 110, ∀ z < 40, (m + 5) ^ 2 + 10 = 11 * z ^ 2 → s 0 = (m, z) ∨ s 1 = (m, z) := by decide +kernel
    grind
  · obtain ⟨u, _⟩ := le.dest (show 33 * z ≤ 10 * m + 45 by nlinarith)
    obtain ⟨v, _⟩ := le.dest (show 3 * m + 15 ≤ 10 * z by nlinarith)
    obtain ⟨n, _⟩ := B u v (by grind)
    use n + 2
    grind [s]

theorem OMA.solution : type_of% @OMA.S_oeis_a106521.main := by
  have M : StrictMono fun n => (s n).1 := strictMono_nat_of_lt_succ (by grind [A])
  have h : {m | IsSquare (∑ k ∈ Finset.range 11, (m + k) ^ 2)} = Set.range fun n => (s n).1 := by
    ext m
    simp [Finset.sum_range_succ]
    constructor
    · rintro ⟨r, h⟩
      obtain ⟨z, rfl⟩ : 11 ∣ r := prime_eleven.dvd_of_dvd_pow (n := 2) (by grind)
      grind [B m z (by grind)]
    · rintro ⟨n, rfl⟩
      use 11 * (s n).2
      grind [A]
  have i := h ▸ Set.infinite_range_of_injective M.injective
  have e n : a (n + 1) = (s n).1 := congrFun (((nth_strictMono i).range_inj M).1 ((range_nth_of_infinite i).trans h)) _
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, sub_mul, add_mul, mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C, e] <;> grind [s, a]

import OMAStatements.S_oeis_a349890
import Mathlib

open OMA.S_oeis_a349890

def r (x : ℤ) (E : ℕ) (n j : ℤ) := 6 * x = 6 * n * 2 ^ E - 2 * ((2 ^ E) ^ 2 - 1) - 3 * j * (j + 1) ∧ 0 ≤ j ∧ j < 2 ^ E ∧ j < n ∧ 2 ^ E ≤ 2 * n

theorem D {x n j E} : r x (E + 1) n j → let i := min j (2 * 2 ^ E - 1 - j); r x E (2 * n - 2 ^ E - j + i) i ∧ 2 * 2 ^ E + j ≤ 2 * n + i := by
  grind [r]

theorem W {x E n j F m i} (a : r x E n j) (b : r x F m i) : 0 < x ∧ if F = E then m = n ∧ i = j else F < E → 2 ^ F ≤ m := by
  induction E generalizing n j F m i with
  | zero => grind [r]
  | succ E h =>
    by_cases g : F = E + 1
    grind [h (D a).1 (D (g ▸ b)).1, r]
    grind [h (D a).1 b, D a, r]

theorem V {n k : ℕ} (_ : 1 ≤ k) (_ : k ≤ n) : r (T n k) (e n) n (k - 1) ∧ (n : ℤ) < 2 ^ e n := by
  have := @Nat.log_eq_iff 2 (e n - 1) n
  grind [e, T, r, Int.even_mul_pred_self k, sub_dvd_pow_sub_pow (4 : ℤ) 1 (e n), pow_right_comm (2 : ℤ) (e n) 2]

theorem OMA.solution : type_of% @OMA.S_oeis_a349890.main := by
  refine ⟨fun ⟨n, k⟩ ⟨a, b⟩ => (W (V a b).1 (V a b).1).1, fun ⟨n, k⟩ ⟨a, b⟩ ⟨m, i⟩ ⟨c, d⟩ h => ?_, fun x h => ?_⟩
  have v := V a b
  have w := V c d
  simp_all
  grind [W v.1 w.1, W w.1 v.1]
  by_contra g
  have (E : ℕ) : ∃ n j, r x E n j ∧ 2 ^ E ≤ n ∧ n + E ≤ 2 ^ E + x := by
    induction E with
    | zero => use x, 0; grind [r]
    | succ E k =>
      obtain ⟨n, j, k, _⟩ := k
      obtain ⟨m, i, _⟩ : ∃ m i, r x (E + 1) m i ∧ m - 2 * 2 ^ E < n - 2 ^ E := by
        obtain ⟨u, _ | _⟩ := Int.even_or_odd' (n + 2 ^ E)
        exacts [⟨u, j, by grind [r]⟩, ⟨u + 2 ^ E - j, 2 * 2 ^ E - 1 - j, by grind [r]⟩]
      by_cases m < 2 * 2 ^ E
      have := @Nat.log_eq_iff 2 E m.toNat
      zify at this
      have := @V m.toNat (i.toNat + 1)
      cases g ⟨(m.toNat, i.toNat + 1), by grind [r, e]⟩
      grind
  grind [this (x.toNat + 1)]

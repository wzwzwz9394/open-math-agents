import OMAStatements.S_oeis_a230113
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

open OMA.S_oeis_a230113

private def rs (u v n : ℕ) : ℕ × ℕ := ((consecutive u v n).1 % 9, (consecutive u v n).2 % 9)

private lemma rp (u v : ℕ) (h : rs u v 120 = rs u v 0) (n : ℕ) : rs u v (n + 120) = rs u v n := by
  have st (k : ℕ) : rs u v (k + 1) = ((rs u v k).2, ((rs u v k).1 + (rs u v k).2) % 9) := by
    simp [rs, consecutive, Nat.mod_add_mod, Nat.add_mod_mod]
  induction n with | zero => exact h | succ k ih => rw [show k + 1 + 120 = k + 120 + 1 by omega, st (k + 120), st k, ih]

private lemma sp (u v : ℕ) (hv : 0 < v) (n : ℕ) : 0 < (consecutive u v n).2 := by
  induction n with | zero => exact hv | succ n ih => change 0 < (consecutive u v n).1 + (consecutive u v n).2; omega

private lemma tc (n : ℕ) : term (n + 16) + term n = 9 := by
  have ip (k : ℕ) : 0 < input k := by
    unfold input; have := (by decide : ∀ i : Fin 8, 0 < residue i) ⟨k % 8, Nat.mod_lt _ (by decide)⟩; omega
  have tp (k : ℕ) : term (k + 32) = term k := by
    have hk := ip k
    have iper : input (k + 32) = input k + 120 := by
      unfold input; rw [show (k + 32) / 8 = k / 8 + 4 by omega,
        show (⟨(k + 32) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨k % 8, Nat.mod_lt _ (by decide)⟩ from Fin.ext (by dsimp; omega)]
      omega
    have hf := congrArg Prod.fst (rp 0 1 (by decide) (input k))
    have hl := congrArg Prod.fst (rp 2 1 (by decide) (input k - 1))
    change fib (input k + 120) % 9 = fib (input k) % 9 at hf
    change lucas (input k - 1 + 120) % 9 = lucas (input k - 1) % 9 at hl
    have re (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x % 9 = y % 9) : root x = root y := by simp [root, hx.ne', hy.ne', h]
    have fp (m : ℕ) (hm : 0 < m) : 0 < fib m := by cases m with | zero => omega | succ m => exact sp 0 1 (by decide) m
    have lp (m : ℕ) : 0 < lucas m := by cases m with | zero => decide | succ m => exact sp 2 1 (by decide) m
    unfold term; rw [iper, show input k + 120 - 1 = input k - 1 + 120 by omega,
      re _ _ (fp _ (by omega)) (fp _ hk) hf, re _ _ (lp _) (lp _) hl]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 32
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hn)
      rw [show k + 32 + 16 = k + 16 + 32 by omega, tp, tp]
      exact ih k (by omega)

private lemma rc (n : ℕ) (hn : 17 < n) : a n = a (n - 1) - a (n - 16) + a (n - 17) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change term (k+17) = term (k+16) - term (k+1) + term k
  have h := tc (k + 1)
  rw [show k + 1 + 16 = k + 17 by omega] at h
  have := tc k
  omega

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230113.main := ⟨rc, by
  rw [show ((1 - X : ℤ⟦X⟧) * (1 + X ^ 16)) = 1 - X ^ 1 + X ^ 16 - X ^ 17 by simp; ring]; ext n
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_mk, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow]
  by_cases hn : n ≤ 17
  · interval_cases n <;> decide
  · have := rc n (by omega); simp (disch := omega) only [if_pos, if_neg]; omega⟩

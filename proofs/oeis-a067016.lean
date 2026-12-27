import OMAStatements.S_oeis_a067016
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

-- Original Lean proof by @ivillar.

open OMA.S_oeis_a067016 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a067016.main := by
  let c (n : ℕ) : ℕ :=
    if n = 0 then 1 else if n = 1 then 4 else if n = 3 then 2 else 2 * n - 1 - n % 2

  have e (n : ℕ) : a n = c n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _|_|_|_|k <;> rw [a] <;> try rfl
      · refine le_antisymm (Finset.sup_le fun i _ => ?_) (le_trans ?_ (Finset.le_sup
          (Finset.mem_univ ⟨(k + 3) % 2, by omega⟩)))
        all_goals
          rw [ih _ (by omega), ih _ (by omega)]
          simp (disch := omega) [c]
          split_ifs <;> omega

  refine ⟨fun n hn => ?_, ?_⟩
  · rw [e, neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp (disch := omega) [c,h] <;> omega
  · rw [show ((1 - X) ^ 2 * (1 + X) : ℤ⟦X⟧) = 1 - X - X ^ 2 + X ^ 3 by ring]
    ext n
    simp only [map_add, map_sub, coeff_one, coeff_X_pow_mul', coeff_X_pow, coeff_X, ← map_ofNat C,
      coeff_C_mul, coeff_mk, sub_mul, add_mul, one_mul, e, c]
    rcases n with _|_|_|_|_|_|_|n <;> simp
    omega


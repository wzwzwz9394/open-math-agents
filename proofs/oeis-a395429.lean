import OMAStatements.S_oeis_a395429
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_oeis_a395429

lemma digit_bounds (x : ℕ) :
    leading x * 10 ^ Nat.log 10 x ≤ x ∧
      x < (leading x + 1) * 10 ^ Nat.log 10 x := by
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)⟩

lemma digit_lt_ten (x : ℕ) : leading x < 10 := by
  unfold leading
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) x

/-- The normalized values of two positive integers with the same leading digit differ by a factor less than two. -/
lemma same_digit_bound {x y : ℕ} (hy : 0 < y)
    (h : leading x = leading y) : x * 10 ^ Nat.log 10 y < 2 * y * 10 ^ Nat.log 10 x := by
  have hd : 1 ≤ leading y :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using Nat.pow_log_le_self 10 hy.ne')
  have a := (digit_bounds x).2
  rw [h] at a
  have b := Nat.mul_lt_mul_of_pos_right a (by positivity : 0 < 10 ^ Nat.log 10 y)
  have c := Nat.mul_le_mul_right (10 ^ Nat.log 10 x) (digit_bounds y).1
  nlinarith [Nat.mul_le_mul_right (10 ^ Nat.log 10 x * 10 ^ Nat.log 10 y) hd]

/-- Multiplying by a number whose first digit is 3 forces a different first digit. -/
lemma third_digit_changes {b c : ℕ} (hb : 0 < b) (hc : leading c = 3) :
    leading (b * c) ≠ leading b := by
  intro h
  let A := 10 ^ Nat.log 10 (b * c)
  let B := 10 ^ Nat.log 10 b
  let C := 10 ^ Nat.log 10 c
  obtain ⟨hl, hu⟩ := digit_bounds c
  rw [hc] at hl hu
  have hcp := lt_of_lt_of_le (by positivity) hl
  have hlo : c * B < 2 * A := (Nat.mul_lt_mul_left hb).1 (by
    simpa [A,B,mul_assoc,mul_comm,mul_left_comm] using same_digit_bound hb h)
  have hhi : A < 2 * (c * B) := (Nat.mul_lt_mul_left hb).1 (by
    simpa [A,B,mul_assoc,mul_comm,mul_left_comm] using
      same_digit_bound (Nat.mul_pos hb hcp) h.symm)
  have := Nat.mul_le_mul_right B hl
  have := Nat.mul_lt_mul_of_pos_right hu (show 0 < B by positivity)
  rcases le_or_gt (Nat.log 10 (b*c)) (Nat.log 10 b+Nat.log 10 c) with t|t
  · have g : A ≤ B*C := by unfold B C; rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) t
    unfold C at g; nlinarith
  · have g : B*C*10 ≤ A := by
      unfold B C
      rw [← pow_add,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) t
    unfold C at g; nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395429.main) := by
  rintro ⟨_, C, hC⟩
  let digits (i : Fin (10 ^ C + 1)) (k : Fin C) : Fin 10 :=
    ⟨leading ((k.1 + 1) ^ i.1), digit_lt_ten _⟩
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt digits (by simp)
  have impossible {u v : Fin (10 ^ C + 1)} (h : u.1 < v.1) :
      digits u ≠ digits v := by
    intro hs
    obtain ⟨k, hk₁, hk₂, hk₃⟩ := hC (v.1 - u.1) (by omega) 3 (by omega) (by omega)
    let p : Fin C := ⟨k - 1, by omega⟩
    have hn := congrArg Fin.val (congrFun hs p)
    dsimp [digits, p] at hn
    rw [Nat.sub_add_cancel hk₁, show v.1 = u.1 + (v.1 - u.1) by omega,
      pow_add] at hn
    exact third_digit_changes (pow_pos (by omega : 0 < k) _) hk₃ hn.symm
  exact (lt_or_gt_of_ne hij).elim (λ h ↦ impossible h heq) (λ h ↦ impossible h heq.symm)


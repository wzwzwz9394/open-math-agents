import OMAStatements.S_oeis_a279053
import Mathlib

namespace OMA.Helpers
open OMA.S_oeis_a279053

theorem cell_succ' (t : ℕ) (i j : ℤ) : cell 131 (t + 1) i j =
    Nat.testBit 131 ((cell 131 t i j).toNat + 2 * ((cell 131 t (i + 1) j).toNat +
      (cell 131 t (i - 1) j).toNat + (cell 131 t i (j + 1)).toNat +
      (cell 131 t i (j - 1)).toNat)) := rfl

theorem r_off : ∀ b1 b2 b3 b4 : Bool, (b1 || b2 || b3 || b4) = true →
    Nat.testBit 131 (false.toNat + 2 * (b1.toNat + b2.toNat + b3.toNat + b4.toNat)) = false := by
  decide

theorem r_zero : ∀ c : Bool,
    Nat.testBit 131 (c.toNat + 2 * (false.toNat + false.toNat + false.toNat + false.toNat)) = true := by
  decide

theorem r_full :
    Nat.testBit 131 (true.toNat + 2 * (true.toNat + true.toNat + true.toNat + true.toNat)) = false := by
  decide

theorem r_three : ∀ b1 b2 b3 b4 : Bool, b1.toNat + b2.toNat + b3.toNat + b4.toNat = 3 →
    Nat.testBit 131 (true.toNat + 2 * (b1.toNat + b2.toNat + b3.toNat + b4.toNat)) = true := by
  decide

theorem bt {α : Type} [DecidableEq α] {a b : α} (h : a = b) : (a == b) = true := by simp [h]

theorem bf {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) : (a == b) = false := by simp [h]

/-- The invariant: outside the light cone every cell has the background value, on the axis
the even cells are on and the odd ones off, and next to the axis the even cells are off. -/
def Inv (t : ℕ) : Prop :=
  (∀ i j : ℤ, t < i.natAbs + j.natAbs → cell 131 t i j = (t % 2 == 1)) ∧
  (∀ i : ℤ, i.natAbs ≤ t → cell 131 t i 0 = (i % 2 == 0)) ∧
  (∀ i j : ℤ, i.natAbs ≤ t → i % 2 = 0 → (j = 1 ∨ j = -1) → cell 131 t i j = false)

theorem inv_zero : Inv 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    show decide (i = 0 ∧ j = 0) = (0 % 2 == 1)
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [this]
  · intro i h
    have hi : i = 0 := by omega
    subst hi
    rfl
  · intro i j h _ hj
    have hi : i = 0 := by omega
    subst hi
    show decide ((0 : ℤ) = 0 ∧ j = 0) = false
    have : j ≠ 0 := by omega
    simp [this]

theorem axis_odd {t : ℕ} (hI : Inv t) {i : ℤ} (hi : i % 2 ≠ 0)
    (h : i.natAbs ≤ t ∨ (t < i.natAbs ∧ t % 2 = 0)) : cell 131 t i 0 = false := by
  rcases h with h | ⟨h1, h2⟩
  · rw [hI.2.1 i h]; exact bf hi
  · rw [hI.1 i 0 (by omega)]; exact bf (by omega)

theorem inv_succ {t : ℕ} (hI : Inv t) : Inv (t + 1) := by
  obtain ⟨hA, hB, hC⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    rw [cell_succ', hA i j (by omega), hA (i + 1) j (by omega), hA (i - 1) j (by omega),
      hA i (j + 1) (by omega), hA i (j - 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h0
    · rw [bf (show t % 2 ≠ 1 by omega), bt (show (t + 1) % 2 = 1 by omega)]
      exact r_zero false
    · rw [bt (show t % 2 = 1 by omega), bf (show (t + 1) % 2 ≠ 1 by omega)]
      exact r_full
  · intro i hi
    rw [cell_succ']
    simp only [zero_add, zero_sub]
    by_cases he : i % 2 = 0
    · rw [bt he]
      by_cases hit : i.natAbs ≤ t
      · rw [hB i hit, bt he, hC i 1 hit he (Or.inl rfl), hC i (-1) hit he (Or.inr rfl),
          axis_odd ⟨hA, hB, hC⟩ (i := i + 1) (by omega) (by omega),
          axis_odd ⟨hA, hB, hC⟩ (i := i - 1) (by omega) (by omega)]
        exact r_zero true
      · have ht : t % 2 = 1 := by omega
        have e1 : cell 131 t i 0 = true := by rw [hA i 0 (by omega)]; exact bt ht
        have e2 : cell 131 t i 1 = true := by rw [hA i 1 (by omega)]; exact bt ht
        have e3 : cell 131 t i (-1) = true := by rw [hA i (-1) (by omega)]; exact bt ht
        rw [e1, e2, e3]
        rcases le_or_gt 0 i with hpos | hneg
        · have e4 : cell 131 t (i + 1) 0 = true := by rw [hA (i + 1) 0 (by omega)]; exact bt ht
          have e5 : cell 131 t (i - 1) 0 = false := by
            rw [hB (i - 1) (by omega)]; exact bf (by omega)
          rw [e4, e5]
          rfl
        · have e4 : cell 131 t (i - 1) 0 = true := by rw [hA (i - 1) 0 (by omega)]; exact bt ht
          have e5 : cell 131 t (i + 1) 0 = false := by
            rw [hB (i + 1) (by omega)]; exact bf (by omega)
          rw [e4, e5]
          rfl
    · rw [bf he, axis_odd ⟨hA, hB, hC⟩ he (by omega)]
      apply r_off
      rcases le_or_gt 0 i with hpos | hneg
      · have e5 : cell 131 t (i - 1) 0 = true := by
          rw [hB (i - 1) (by omega)]; exact bt (by omega)
        rw [e5]; simp
      · have e5 : cell 131 t (i + 1) 0 = true := by
          rw [hB (i + 1) (by omega)]; exact bt (by omega)
        rw [e5]; simp
  · intro i j hi he hj
    rw [cell_succ']
    by_cases hit : i.natAbs ≤ t
    · rw [hC i j hit he hj]
      apply r_off
      rcases hj with rfl | rfl
      · have e : cell 131 t i (1 - 1) = true := by
          rw [show (1 : ℤ) - 1 = 0 by norm_num, hB i hit]; exact bt he
        rw [e]; simp
      · have e : cell 131 t i (-1 + 1) = true := by
          rw [show (-1 : ℤ) + 1 = 0 by norm_num, hB i hit]; exact bt he
        rw [e]; simp
    · have ht : t % 2 = 1 := by omega
      rw [hA i j (by omega), hA (i + 1) j (by omega), hA (i - 1) j (by omega),
        hA i (j + 1) (by omega), hA i (j - 1) (by omega), bt ht]
      exact r_full

theorem inv_all (t : ℕ) : Inv t := by
  induction t with
  | zero => exact inv_zero
  | succ t ih => exact inv_succ ih

/-- Sum of the even powers of ten up to `10 ^ m`. -/
def g (m : ℕ) : ℤ := ∑ k ∈ Finset.range (m + 1), if k % 2 = 0 then (10 : ℤ) ^ k else 0

theorem a_eq_g (n : ℕ) : a n = g n := by
  unfold a g
  rw [← Finset.sum_range_reflect (fun k => if k % 2 = 0 then (10 : ℤ) ^ k else 0) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [(inv_all n).2.1 _ (by omega)]
  simp only [beq_iff_eq, Nat.add_sub_cancel]
  by_cases h : (n - k) % 2 = 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem g_succ (m : ℕ) : g (m + 1) = g m + if (m + 1) % 2 = 0 then (10 : ℤ) ^ (m + 1) else 0 := by
  unfold g
  rw [Finset.sum_range_succ]

theorem g_even (m : ℕ) : 99 * g (2 * m) = 100 ^ (m + 1) - 1 ∧ g (2 * m + 1) = g (2 * m) := by
  have hodd : ∀ m : ℕ, g (2 * m + 1) = g (2 * m) := by
    intro m
    rw [g_succ, if_neg (by omega), add_zero]
  refine ⟨?_, hodd m⟩
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, g_succ, hodd, if_pos (by omega), mul_add, ih,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
    ring

theorem closed (n : ℕ) : (a n : ℚ) =
    (9 * (-2 : ℚ) ^ n * (5 : ℚ) ^ (n + 1) + 11 * (2 : ℚ) ^ n * (5 : ℚ) ^ (n + 1) - 1) / 99 := by
  rw [a_eq_g]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  all_goals
    try rw [(g_even m).2]
    have hq : (99 : ℚ) * (g (2 * m) : ℚ) = (100 : ℚ) ^ (m + 1) - 1 := by
      exact_mod_cast (g_even m).1
    rw [eq_div_iff (by norm_num),mul_comm,hq]
    simp only [pow_succ,pow_mul]
    norm_num
    rw [show (100:ℚ)^m = 4^m * 25^m by rw [← mul_pow]; norm_num]
    ring

end OMA.Helpers

open PowerSeries OMA.Helpers in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a279053.main := by
  refine ⟨closed, ?_, ?_⟩
  · rintro (_|_|_|n) hn <;> try omega
    simp [closed]
    ring
  · ext (_|_|_|m) <;>
      simp [closed,coeff_one,pow_succ,mul_add,mul_sub,sub_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> ring

import OMAReductions.R_oeis_a084673_R1
import Mathlib

-- Step oeis-a084673.R1.H1: hypothesis H1 of reduction oeis-a084673.R1
-- Credit: @ehsanmok

namespace OMA.A084673H1Aux

theorem rep_ofDigits_mul (m : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate m 1) + 1 = 10 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    ring

theorem repunit_eq (m : ℕ) :
    OMA.S_oeis_a084673.repunit m = Nat.ofDigits 10 (List.replicate m 1) := by
  unfold OMA.S_oeis_a084673.repunit
  rw [← rep_ofDigits_mul m, Nat.add_sub_cancel]
  omega

theorem rep_add (b k : ℕ) :
    Nat.ofDigits 10 (List.replicate (b + k) 1) =
      Nat.ofDigits 10 (List.replicate b 1) + 10 ^ b * Nat.ofDigits 10 (List.replicate k 1) := by
  rw [List.replicate_add, Nat.ofDigits_append, List.length_replicate]


private theorem rep_count (b : ℕ) :
    (Nat.digits 10 (Nat.ofDigits 10 (List.replicate b 1))).count 1 = b := by
  rw [Nat.digits_ofDigits 10 (by decide)]
  · simp
  · intro l hl
    have : l = 1 := (List.mem_replicate.mp hl).2
    omega
  · cases b <;> simp

private theorem changed_count (b k c : ℕ) (hc : c < 10) (hc1 : c ≠ 1) :
    (Nat.digits 10 (Nat.ofDigits 10 (List.replicate b 1 ++ c :: List.replicate k 1))).count 1
      = b + k := by
  by_cases h : k = 0 ∧ c = 0
  · rcases h with ⟨rfl, rfl⟩
    simpa [Nat.ofDigits_append_zero] using rep_count b
  rw [Nat.digits_ofDigits 10 (by decide)]
  · simp [List.count_append, hc1]
  · intro l hl
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hl
    omega
  · cases k with
    | zero =>
      have hc0 : c ≠ 0 := by intro hc0; exact h ⟨rfl, hc0⟩
      simp [hc0]
    | succ k => simp

end OMA.A084673H1Aux

open OMA.S_oeis_a084673 OMA.A084673H1Aux in
theorem OMA.solution : OMA.R_oeis_a084673_R1.H1 := by
  intro n _ p _ hp
  refine ⟨1, by decide, ?_⟩
  have hR (b : ℕ) (hb : b ≤ n) :
      repunit (n + 1) = Nat.ofDigits 10 (List.replicate b 1) +
        10 ^ b * (1 + 10 * Nat.ofDigits 10 (List.replicate (n - b) 1)) := by
    rw [repunit_eq, show n + 1 = b + (n - b + 1) by omega, rep_add,
      List.replicate_succ, Nat.ofDigits_cons]
  rcases hp with ⟨b, _, hbn, rfl⟩ | ⟨a, b, ha1, ha8, hbn, rfl⟩
  · have hval : repunit (n + 1) - 10 ^ b =
        Nat.ofDigits 10 (List.replicate b 1 ++ 0 :: List.replicate (n - b) 1) := by
      rw [hR b hbn, Nat.ofDigits_append, Nat.ofDigits_cons, List.length_replicate]
      rw [mul_add, mul_one, zero_add]
      omega
    rw [hval, changed_count b (n - b) 0 (by decide) (by decide)]
    omega
  · have hval : repunit (n + 1) + a * 10 ^ b =
        Nat.ofDigits 10 (List.replicate b 1 ++ (1 + a) :: List.replicate (n - b) 1) := by
      rw [hR b hbn, Nat.ofDigits_append, Nat.ofDigits_cons, List.length_replicate]
      ring
    rw [hval, changed_count b (n - b) (1 + a) (by omega) (by omega)]
    omega


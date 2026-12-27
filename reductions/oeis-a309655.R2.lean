import OMAStatements.S_oeis_a309655

/-!
# Odd crossing by a two-register recurrence

The first register j is the first odd prefix index with S j at
least twice the current prefix sum. The second is the overshoot.
Start at the empty prefix, with j = 1 and overshoot 2.
At most one pair of further primes is needed at each step.

H1 is the static parity bridge: a positive equality forces an odd
endpoint since only the first prime is even. H2 asks when the
overshoot equals the next debit, using no prefix sums, minima or
search over possible block lengths. Its universal exclusion is open.
Neither child is claimed proved here.

Credit: @TheBeems
-/

namespace OMA.R_oeis_a309655_R2
open OMA.S_oeis_a309655

def H1 : Prop :=
  ∀ n j : ℕ, 1 ≤ n → Odd j → S (j-2) < 2 * S n → 2 * S n ≤ S j →
    (a n = 0 ↔ S j = 2 * S n)

def H2 : Prop :=
  let P := Nat.nth Nat.Prime
  let step := fun (n : ℕ) (z : ℕ × ℕ) =>
    if 2 * P n ≤ z.2 then (z.1, z.2 - 2 * P n)
    else (z.1+2, z.2 + P z.1 + P (z.1+1) - 2 * P n)
  ∀ W : ℕ → ℕ × ℕ, W 0 = (1,2) → (∀ n, W (n+1) = step n (W n)) →
    ∀ n, (W n).2 = 2 * P n ↔ n = 1 ∨ n = 531

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309655.main := by
  intro parity hits
  let P := Nat.nth Nat.Prime
  let step := fun (n : ℕ) (z : ℕ × ℕ) =>
    if 2 * P n ≤ z.2 then (z.1, z.2 - 2 * P n)
    else (z.1+2, z.2 + P z.1 + P (z.1+1) - 2 * P n)
  let W : ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ) (1,2) step
  have hw : ∀ n, W (n+1) = step n (W n) := fun _ => rfl
  have start : W 0 = (1,2) := rfl
  have rule := hits W start hw
  have succ (n : ℕ) : S (n+1) = S n + P n := by simp only [S, Finset.sum_range_succ, P]
  have zero : S 0 = 0 := by simp [S]
  have mono : StrictMono S := strictMono_nat_of_lt_succ fun n => by
    rw [succ]
    exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime n).pos
  have pm : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have inv (n : ℕ) : Odd (W n).1 ∧ n < (W n).1 ∧
      (0 < n → S ((W n).1-2) < 2 * S n) ∧ S (W n).1 = 2 * S n + (W n).2 := by
    induction n with
    | zero =>
      rw [start]
      change Odd (1 : ℕ) ∧ 0 < 1 ∧ (0 < 0 → S (1-2) < 2 * S 0) ∧ S 1 = 2 * S 0 + 2
      refine ⟨⟨0, rfl⟩, by decide, by omega, ?_⟩
      rw [show S 1 = S 0 + P 0 from succ 0, zero]
      simp only [P, Nat.nth_prime_zero_eq_two, Nat.zero_add, Nat.mul_zero]
    | succ n ih =>
      obtain ⟨ho, hj, low, high⟩ := ih
      have more : S n < S (n+1) := mono (Nat.lt_succ_self n)
      have val := succ n
      rw [hw]
      by_cases h : 2 * P n ≤ (W n).2
      · simp only [step, if_pos h]
        refine ⟨ho, ?_, ?_, by omega⟩
        · by_contra no
          have cmp : S (W n).1 ≤ S (n+1) := mono.monotone (le_of_not_gt no)
          omega
        · intro _
          by_cases hn : n = 0
          · subst n
            rw [start]
            change S 0 < 2 * S 1
            have pos : S 0 < S 1 := mono (by decide)
            omega
          · have := low (by omega)
            omega
      · simp only [step, if_neg h]
        have h1 := succ (W n).1
        have h2 : S ((W n).1+2) = S ((W n).1+1) + P ((W n).1+1) := succ ((W n).1+1)
        have gt := pm hj
        have gt' : P (W n).1 < P ((W n).1+1) := pm (Nat.lt_succ_self (W n).1)
        refine ⟨?_, by omega, ?_, ?_⟩
        · obtain ⟨k,hk⟩ := ho
          exact ⟨k+1, by omega⟩
        · intro _
          rw [Nat.add_sub_cancel]
          omega
        · omega
  intro n
  cases n with
  | zero =>
    have ha : a 0 = 0 := by
      apply Nat.le_antisymm _ (Nat.zero_le _)
      unfold a
      exact Nat.sInf_le (s := {d : ℕ | ∃ m : ℕ, F 0 m + d = S 0})
        ⟨0, by simp [F, S]⟩
    simp [ha]
  | succ n =>
    obtain ⟨ho,_,lo,hi⟩ := inv (n+1)
    have hit : (W (n+1)).2 = 0 ↔ (W n).2 = 2 * P n := by
      have gt := pm (inv n).2.1
      have gt' : P (W n).1 < P ((W n).1+1) := pm (Nat.lt_succ_self (W n).1)
      rw [hw]
      by_cases h : 2 * P n ≤ (W n).2
      · simp only [step, if_pos h]
        omega
      · simp only [step, if_neg h]
        omega
    rw [parity (n+1) (W (n+1)).1 (by omega) ho (lo (by omega)) (by omega),
      hi, show 2 * S (n+1) + (W (n+1)).2 = 2 * S (n+1) ↔ (W (n+1)).2 = 0 by omega,
      hit, rule n]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end OMA.R_oeis_a309655_R2

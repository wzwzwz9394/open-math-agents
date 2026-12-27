import OMAStatements.S_oeis_a178536
import Mathlib

open Finset OMA.S_oeis_a178536
def f (d : ℕ) : ℤ := if d = 0 then 1 else d.fib
def S (n k : ℕ) : ℤ := ∑ r ∈ range n, if k ∣ n - r then f r else 0
theorem F (n : ℕ) : ∑ r ∈ range (n + 1), f r = (n + 2).fib := by
  induction n <;> simp_all [sum_range_succ, f, Nat.fib_add_two] <;> grind
theorem W (k n : ℕ) : ∑ i ∈ range (k + 1), S (n - i) (k + 1) = ∑ r ∈ range (n - k), f r := by
  have z (x) (h : x ≤ k) : S x (k + 1) = 0 := sum_eq_zero fun r hr => if_neg fun g => by grind [Nat.le_of_dvd (by grind) g]
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [sum_range_succ] at ih
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right]
    rcases lt_or_ge n k with h | h
    · grind [show n + 1 - k = n - k by omega]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have : S (m + k + 1) (k + 1) = S m (k + 1) + f m := by
      rw [S, add_assoc, sum_range_add, sum_range_succ', S]
      congr 1
      · refine sum_congr rfl fun r hr => ?_
        rw [Nat.sub_add_comm (by grind)]
        simp
      · rw [sum_eq_zero fun i hi => if_neg fun g => by grind [Nat.le_of_dvd (by grind) g]]
        simp
    simp_all [show m + k + 1 - k = m + 1 by omega, sum_range_succ]
    grind
theorem TS (n k : ℕ) (hk : 1 ≤ k) : T n k = S n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rw [T]
    split_ifs with h h2
    · exact (sum_eq_zero fun r hr => if_neg fun g => by grind [Nat.le_of_dvd (by grind) g]).symm
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (show 0 < n by omega)
      simp [h2, S, F]
      done
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
      have a := W j (n - 1)
      have b := W (j + 1) n
      have e (k) (hk : 1 ≤ k) : ∑ i ∈ range (j + 1), T (n - (i + 1)) k = ∑ i ∈ range (j + 1), S (n - (i + 1)) k := sum_congr rfl fun i _ => ih _ (by omega) _ hk
      simp only [Nat.sub_sub, add_comm 1, sum_range_succ', show j + 2 - 1 = j + 1 from rfl, e _ hk, e (j + 1) (by omega)] at *
      grind
def c (j : ℕ) : ℤ := (if j = 1 then 1 else 0) - (if 2 ∣ j then 1 else 0)
theorem C (n : ℕ) : ∑ r ∈ range (n + 1), f r * c (n + 1 - r) = if n + 1 = 1 then 1 else 0 := by
  have h : ∀ n, ∑ r ∈ range n, (if 2 ∣ n + 1 - r then f r else 0) = if n = 0 then 0 else f n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp [f]
    | more n ih _ =>
      have e : ∀ r ∈ range n, (if 2 ∣ n + 2 + 1 - r then f r else 0) = if 2 ∣ n + 1 - r then f r else 0 := by grind
      rw [sum_range_succ, sum_range_succ, sum_congr rfl e, ih]
      cases n <;> simp [f, Nat.fib_add_two] <;> grind
  have : ∑ x ∈ range n, (if n + 1 - x = 1 then f x else 0) = 0 := sum_eq_zero (by grind)
  simp [c, mul_sub, sum_sub_distrib, sum_range_succ, this, h]
  cases n <;> simp [f]
theorem OMA.solution : type_of% @OMA.S_oeis_a178536.main := by
  intro a h
  have b (n) (hn : 0 < n) : ∑ r ∈ range n, f r * ∑ k ∈ (n - r).divisors, a k = if n = 1 then 1 else 0 := by
    have e : ∀ k ∈ Icc 1 n, T n k * a k = ∑ r ∈ range n, (if k ∣ n - r then f r else 0) * a k := fun k hk => by rw [TS n k (mem_Icc.1 hk).1, S, sum_mul]
    rw [← h n hn, sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun r hr => ?_
    have : (n - r).divisors = {k ∈ Icc 1 n | k ∣ n - r} := by
      ext k
      have := Nat.le_of_dvd (m := k) (n := n - r)
      have := @Nat.pos_of_dvd_of_pos k (n - r)
      simp
      grind
    simp [this, sum_filter, mul_sum]
  have g (n) : 0 < n → ∑ k ∈ n.divisors, a k = c n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have x := (b _ hn).trans (C m).symm
      rw [sum_range_succ', sum_range_succ', sum_congr rfl fun r hr => by rw [ih (m + 1 - (r + 1)) (by omega) (by grind)]] at x
      simpa [f] using x
  intro n hn
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.1 g) n hn).symm.trans (Nat.sum_divisorsAntidiagonal' fun i j => ArithmeticFunction.moebius i * c j)

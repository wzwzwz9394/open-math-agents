import OMAReductions.R_oeis_a174989_R1_H2_R1_H2_R1
import Mathlib

open Finset OMA.S_oeis_a174989
open scoped ArithmeticFunction.Moebius

private lemma dvd_div_and_iff_mul_lcm_dvd {p d e A : ℕ} (hp : 0 < p) :
    (p ∣ A ∧ d ∣ A / p ∧ e ∣ A / p) ↔ p * Nat.lcm d e ∣ A := by
  constructor
  · rintro ⟨⟨q, rfl⟩, hd, he⟩
    rw [Nat.mul_div_cancel_left q hp] at hd he
    exact mul_dvd_mul_left p (Nat.lcm_dvd hd he)
  · intro h
    have hpa : p ∣ A := dvd_of_mul_right_dvd h
    obtain ⟨q, rfl⟩ := hpa
    rw [Nat.mul_div_cancel_left q hp]
    have hlcm : Nat.lcm d e ∣ q := (mul_dvd_mul_iff_left hp.ne').mp h
    exact ⟨dvd_mul_right p q, dvd_trans (Nat.dvd_lcm_left d e) hlcm,
      dvd_trans (Nat.dvd_lcm_right d e) hlcm⟩

theorem OMA.solution : OMA.R_oeis_a174989_R1_H2_R1_H2_R1.H1 := by
  intro k
  dsimp only []
  let t : ℕ := 2 ^ k
  let I : Finset ℕ := Ico (t ^ 3) (2 * t ^ 3)
  let ps : Finset ℕ := (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
  let Ds : Finset ℕ := (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).divisors
  change (∑ n ∈ I, ∑ p ∈ ps, if p ∣ a174989 n then
      (∑ d ∈ Ds, if d ∣ a174989 n / p then (μ d : ℝ) else 0) ^ 2 else 0) =
    ∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
      (μ d : ℝ) * (μ e : ℝ) * (((I.filter (fun n => p * Nat.lcm d e ∣ a174989 n)).card : ℝ))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
  have hexp : ∀ n ∈ I,
      (if p ∣ a174989 n then (∑ d ∈ Ds, if d ∣ a174989 n / p then (μ d : ℝ) else 0) ^ 2 else 0) =
      ∑ d ∈ Ds, ∑ e ∈ Ds,
        if p * Nat.lcm d e ∣ a174989 n then (μ d : ℝ) * (μ e : ℝ) else 0 := by
    intro n _
    rw [sq, Finset.sum_mul_sum]
    by_cases hpa : p ∣ a174989 n
    · rw [if_pos hpa]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      have hiff := dvd_div_and_iff_mul_lcm_dvd (d := d) (e := e) (A := a174989 n) hp_pos
      by_cases hd : d ∣ a174989 n / p <;> by_cases he : e ∣ a174989 n / p
      · rw [if_pos hd, if_pos he, if_pos (hiff.mp ⟨hpa, hd, he⟩)]
      · have hnot : ¬ (p * Nat.lcm d e ∣ a174989 n) := fun h => he (hiff.mpr h).2.2
        rw [if_pos hd, if_neg he, if_neg hnot, mul_zero]
      · have hnot : ¬ (p * Nat.lcm d e ∣ a174989 n) := fun h => hd (hiff.mpr h).2.1
        rw [if_neg hd, if_neg hnot, zero_mul]
      · have hnot : ¬ (p * Nat.lcm d e ∣ a174989 n) := fun h => hd (hiff.mpr h).2.1
        rw [if_neg hd, if_neg hnot, zero_mul]
    · rw [if_neg hpa]
      symm
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
      have hnot : ¬ (p * Nat.lcm d e ∣ a174989 n) :=
        fun h => hpa (dvd_of_mul_right_dvd h)
      rw [if_neg hnot]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hboole :
      (∑ n ∈ I, if p * Nat.lcm d e ∣ a174989 n then (μ d : ℝ) * (μ e : ℝ) else 0) =
      (μ d : ℝ) * (μ e : ℝ) * (((I.filter (fun n => p * Nat.lcm d e ∣ a174989 n)).card : ℝ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hboole

import OMAReductions.R_oeis_a174989_R1_H2_R1

namespace OMA.R_oeis_a174989_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a174989
open scoped ArithmeticFunction.Moebius

/-- Exact Selberg-square congruence-count expansion: for every `k : ℕ`, swapping summation order and expanding the inner Möbius square converts the block Selberg weight `S(k)` into `∑_{p ∈ ps} ∑_{d, e ∈ Ds} μ(d) μ(e) · #{n ∈ [t^3, 2t^3) : p * lcm(d, e) ∣ a174989(n)}`. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let t : ℕ := 2 ^ k
    let ps : Finset ℕ := (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
    let Ds : Finset ℕ := (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).divisors
    (∑ n ∈ Ico (t ^ 3) (2 * t ^ 3),
      ∑ p ∈ ps, if p ∣ a174989 n then
        (∑ d ∈ Ds, if d ∣ a174989 n / p then (μ d : ℝ) else 0) ^ 2 else 0) =
    ∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
      (μ d : ℝ) * (μ e : ℝ) *
        (((Ico (t ^ 3) (2 * t ^ 3)).filter (fun n => p * Nat.lcm d e ∣ a174989 n)).card : ℝ)

/-- Signed level-of-distribution remainder bound for the congruence counts `#{n ∈ [t^3, 2t^3) : p * lcm(d, e) ∣ a174989(n)} - t^3 / (p * lcm(d, e))`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let t : ℕ := 2 ^ k
    let ps : Finset ℕ := (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
    let Ds : Finset ℕ := (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).divisors
    |∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
      (μ d : ℝ) * (μ e : ℝ) *
        ((((Ico (t ^ 3) (2 * t ^ 3)).filter (fun n => p * Nat.lcm d e ∣ a174989 n)).card : ℝ) -
          (t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ)))| ≤
      (1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a174989_R1_H2_R1.H2 := by
  intro h1 ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  let t : ℕ := 2 ^ k
  let ps : Finset ℕ := (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
  let Ds : Finset ℕ := (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).divisors
  have hid := h1 k
  change (∑ n ∈ Ico (t ^ 3) (2 * t ^ 3),
      ∑ p ∈ ps, if p ∣ a174989 n then
        (∑ d ∈ Ds, if d ∣ a174989 n / p then (μ d : ℝ) else 0) ^ 2 else 0) =
    ∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
      (μ d : ℝ) * (μ e : ℝ) *
        (((Ico (t ^ 3) (2 * t ^ 3)).filter (fun n => p * Nat.lcm d e ∣ a174989 n)).card : ℝ) at hid
  have hbound := hK k hk
  change |∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
      (μ d : ℝ) * (μ e : ℝ) *
        ((((Ico (t ^ 3) (2 * t ^ 3)).filter (fun n => p * Nat.lcm d e ∣ a174989 n)).card : ℝ) -
          (t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ)))| ≤
      (1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) at hbound
  change |(∑ n ∈ Ico (t ^ 3) (2 * t ^ 3),
      ∑ p ∈ ps, if p ∣ a174989 n then
        (∑ d ∈ Ds, if d ∣ a174989 n / p then (μ d : ℝ) else 0) ^ 2 else 0) -
    (∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
      (μ d : ℝ) * (μ e : ℝ) * ((t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ))))| ≤
      (1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ)
  rw [hid]
  have hdiff :
      (∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
        (μ d : ℝ) * (μ e : ℝ) *
          (((Ico (t ^ 3) (2 * t ^ 3)).filter (fun n => p * Nat.lcm d e ∣ a174989 n)).card : ℝ)) -
      (∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
        (μ d : ℝ) * (μ e : ℝ) * ((t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ)))) =
      ∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
        (μ d : ℝ) * (μ e : ℝ) *
          ((((Ico (t ^ 3) (2 * t ^ 3)).filter (fun n => p * Nat.lcm d e ∣ a174989 n)).card : ℝ) -
            ((t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hdiff]
  exact hbound

end OMA.R_oeis_a174989_R1_H2_R1_H2_R1

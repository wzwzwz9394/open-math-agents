import OMAReductions.R_oeis_a269238_R1

/-!
# Reduction of oeis-a269238.R1.H2 via mod-10 gap divisibility `10 ∣ a n` and square-cutoff density

Every prime `P k` in the `7 (mod 10)` progression satisfies `P k % 10 = 7` with `P k < P (k + 1)`,
so every gap `a n = P (R n + 1) - P (R n)` is an exact multiple of `10`, making
`a n < 4 * (Nat.log 3 (e n)) ^ 2` equivalent to `5 * (a n / 10) + 1 ≤ 2 * (Nat.log 3 (e n)) ^ 2`.
Combined with a square-grid Tauberian sandwich along `N = m ^ 2`, natural density `1` reduces to
density `1` along square cutoffs `m ^ 2`.
-/

namespace OMA.R_oeis_a269238_R1_H2_R1

open OMA.S_oeis_a269238 Filter

/-- Every record gap `a n` is divisible by `10`, and density `1` along `N = m ^ 2` implies `AlmostAlways`. -/
def H1 : Prop :=
  (∀ n : ℕ, 10 ∣ a n) ∧
    (∀ Q : ℕ → Prop,
      Tendsto (fun m : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ Q n} : ℝ) / ((m ^ 2 : ℕ) : ℝ))
        atTop (nhds 1) →
      AlmostAlways Q)

/-- Square-cutoff density-1 bound on the reduced `10`-quotient `5 * (a n / 10) + 1 ≤ 2 * (Nat.log 3 (e n))^2`. -/
def H2 : Prop :=
  Tendsto (fun m : ℕ =>
    (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧
      5 * (a n / 10) + 1 ≤ 2 * Nat.log 3 (e n) ^ 2} : ℝ) / ((m ^ 2 : ℕ) : ℝ))
    atTop (nhds 1)

theorem main : H1 → H2 → OMA.R_oeis_a269238_R1.H2 := by
  rintro ⟨hdvd, hsq⟩ hdens
  apply hsq
  refine hdens.congr fun m => ?_
  have hset :
      {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ 5 * (a n / 10) + 1 ≤ 2 * Nat.log 3 (e n) ^ 2} =
      {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ a n < 4 * Nat.log 3 (e n) ^ 2} := by
    ext n
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    obtain ⟨q, hq⟩ := hdvd n
    rw [hq]
    omega
  rw [hset]

end OMA.R_oeis_a269238_R1_H2_R1

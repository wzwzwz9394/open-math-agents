import OMAReductions.R_oeis_a176014_R1

namespace OMA.R_oeis_a176014_R1_H2_R1

open OMA.S_oeis_a176014 Filter
open scoped Topology

/-- Exact finite level bound `collatz^[n] m = 1 → m ≤ 2^n`, unconditional positivity `0 < a(n)`, three-way `Set.ncard` modulo-3 partition `a(n) = c_0(n) + c_1(n) + c_2(n)`, and deduction of `c_2(n) / a(n) → 1 / 3` from pairwise residue balance. -/
def H1 : Prop :=
  let L := fun n : ℕ => {m : ℕ | 0 < m ∧ collatz^[n] m = 1 ∧ ∀ k < n, collatz^[k] m ≠ 1}
  let c := fun r n : ℕ => Set.ncard {m : ℕ | m ∈ L n ∧ m % 3 = r}
  (∀ n : ℕ, 0 < a n ∧ a n = c 0 n + c 1 n + c 2 n) ∧
  (Tendsto (fun n : ℕ => ((c 2 n : ℝ) - (c 0 n : ℝ)) / (a n : ℝ)) atTop (𝓝 0) →
   Tendsto (fun n : ℕ => ((c 2 n : ℝ) - (c 1 n : ℝ)) / (a n : ℝ)) atTop (𝓝 0) →
   Tendsto (fun n : ℕ =>
     (Set.ncard {m : ℕ | (0 < m ∧ collatz^[n] m = 1 ∧ ∀ k < n, collatz^[k] m ≠ 1) ∧ m % 3 = 2} : ℝ)
       / (a n : ℝ)) atTop (𝓝 (1 / 3)))

/-- Pairwise modulo-3 asymptotic balance `(c_2(n) - c_0(n)) / a(n) → 0` and `(c_2(n) - c_1(n)) / a(n) → 0` on Collatz first-hitting levels. -/
def H2 : Prop :=
  let L := fun n : ℕ => {m : ℕ | 0 < m ∧ collatz^[n] m = 1 ∧ ∀ k < n, collatz^[k] m ≠ 1}
  let c := fun r n : ℕ => Set.ncard {m : ℕ | m ∈ L n ∧ m % 3 = r}
  Tendsto (fun n : ℕ => ((c 2 n : ℝ) - (c 0 n : ℝ)) / (a n : ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => ((c 2 n : ℝ) - (c 1 n : ℝ)) / (a n : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a176014_R1.H2 := by
  rintro ⟨_, himp⟩ ⟨hb0, hb1⟩
  exact himp hb0 hb1

end OMA.R_oeis_a176014_R1_H2_R1

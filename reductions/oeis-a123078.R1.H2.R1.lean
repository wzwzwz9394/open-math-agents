import OMAReductions.R_oeis_a123078_R1

namespace OMA.R_oeis_a123078_R1_H2_R1

/-- Natural-density Abelian inversion: any predicate on `ℕ` whose prefix count `Nat.count P N / N` tends to `1 / 1000` is infinite and satisfies `Nat.nth P k ~ 1000 * k`. -/
def H1 : Prop :=
  ∀ P : ℕ → Prop, [DecidablePred P] →
    Filter.Tendsto (fun N : ℕ => (Nat.count P N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 1000 : ℝ)) →
    Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ => (Nat.nth P k : ℝ))
      (fun k : ℕ => 1000 * (k : ℝ))

/-- Natural density `1 / 1000` of indices `j` whose 1000-prime block sum is divisible by `1000`. -/
def H2 : Prop :=
  let P := fun j : ℕ => 1000 ∣ ∑ i ∈ Finset.range 1000, Nat.nth Nat.Prime (j + i)
  let _ : DecidablePred P := Classical.decPred P
  Filter.Tendsto (fun N : ℕ => (@Nat.count P (Classical.decPred P) N : ℝ) / (N : ℝ))
    Filter.atTop (nhds (1 / 1000 : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a123078_R1.H2 := by
  intro h1 h2
  let P := fun j : ℕ => 1000 ∣ ∑ i ∈ Finset.range 1000, Nat.nth Nat.Prime (j + i)
  letI : DecidablePred P := Classical.decPred P
  exact h1 P h2

end OMA.R_oeis_a123078_R1_H2_R1

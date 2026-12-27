import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (l : List ℕ), 499394569267541312903956611626701355662248240053797532906209275759746050788478724661150805192081408000000000000000000000000 ≤ n →
    (101 : ℕ).factorial ∣ n*(n-1) →
    (∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p.factorial ∣ n*(n-1)) →
    l.Pairwise (· ≥ ·) → (∀ a ∈ l, 1 < a) → (∀ a ∈ l, a ≤ n-2) →
    n*(n-1) ≠ (l.map Nat.factorial).prod

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (l : List ℕ), 499394569267541312903956611626701355662248240053797532906209275759746050788478724661150805192081408000000000000000000000000 ≤ n →
    (101 : ℕ).factorial ∣ n*(n-1) →
    (∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p.factorial ∣ n*(n-1)) →
    l.Pairwise (· ≥ ·) → (∀ a ∈ l, 1 < a) → (∀ a ∈ l, a ≤ n-2) →
    n*(n-1) ≠ (l.map Nat.factorial).prod

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H2_R1

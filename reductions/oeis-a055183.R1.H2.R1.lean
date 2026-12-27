import OMAReductions.R_oeis_a055183_R1

/-!
Split H2 at m = 484.
-/

namespace OMA.R_oeis_a055183_R1_H2_R1

open OMA.S_oeis_a055183

def H1 : Prop :=
  ∀ m : ℕ, 184 < m → m ≤ 484 → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ k v : ℕ, (stage k).count v = m

def H2 : Prop :=
  ∀ m : ℕ, 484 < m → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ k v : ℕ, (stage k).count v = m

theorem main : H1 → H2 → OMA.R_oeis_a055183_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 484
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a055183_R1_H2_R1

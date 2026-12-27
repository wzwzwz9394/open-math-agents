import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ m p c k : ℕ, m ≤ 300 → 1 < m → Squarefree m → p.Prime →
    (∀ q ∈ m.primeFactors, q < p) → 0 < c → m - 1 = (p - 1) * c →
    3 ≤ k → m + c ≠ k * m.totient

def H2 : Prop :=
  ∀ m p c k : ℕ, 300 < m → 1 < m → Squarefree m → p.Prime →
    (∀ q ∈ m.primeFactors, q < p) → 0 < c → m - 1 = (p - 1) * c →
    3 ≤ k → m + c ≠ k * m.totient

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 m p c k
  by_cases h : m ≤ 300
  · exact h1 m p c k h
  · exact h2 m p c k (Nat.lt_of_not_ge h)

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1

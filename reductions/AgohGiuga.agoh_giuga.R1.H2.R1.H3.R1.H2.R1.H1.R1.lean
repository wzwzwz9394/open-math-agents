import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → n.primeFactors.card = 3 →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    n % 4 = 1 → (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 → False

def H2 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → 4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    n % 4 = 1 → (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 → False

theorem main :
    H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hodd hsq hcard hdiv hmod hfilt
  by_cases h3 : n.primeFactors.card = 3
  · exact h1 n hodd hsq h3 hdiv hmod hfilt
  · exact h2 n hodd hsq (by omega) hdiv hmod hfilt

end OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H1_R1

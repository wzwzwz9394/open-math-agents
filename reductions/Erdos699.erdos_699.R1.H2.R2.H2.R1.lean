import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2
import Mathlib

-- Reduction Erdos699.erdos_699.R1.H2.R2.H2.R1
-- Split the higher-column symmetric-cancellation leaf at i = 4 versus i >= 5.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R2_H2_R1

private def Concl (n i j : ℕ) : Prop :=
  let c := Nat.gcd (n.choose i) (Nat.gcd (j.choose i) ((n - j).choose i))
  n.choose i / c ∈ Nat.smoothNumbers i →
    Nat.gcd c (n.choose j) ∉ Nat.smoothNumbers i

def H1 : Prop := ∀ n i j : ℕ, 4 ≤ i → i = 4 → i < j → 2 * j ≤ n → n ≤ j ^ 2 →
  3 * i < 2 * j → Concl n i j

def H2 : Prop := ∀ n i j : ℕ, 4 ≤ i → 5 ≤ i → i < j → 2 * j ≤ n → n ≤ j ^ 2 →
  3 * i < 2 * j → Concl n i j

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R2.H2 := by
  intro h1 h2 n i j hi hij hjn hsq hfar
  by_cases h4 : i = 4
  · exact h1 n i j hi h4 hij hjn hsq hfar
  · have h5 : 5 ≤ i := by omega
    exact h2 n i j hi h5 hij hjn hsq hfar

end OMA.R_Erdos699_erdos_699_R1_H2_R2_H2_R1

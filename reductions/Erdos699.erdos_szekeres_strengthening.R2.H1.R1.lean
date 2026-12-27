import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R2
import Mathlib

-- Reduction Erdos699.erdos_szekeres_strengthening.R2.H1.R1
-- Split the even-base carry family assertion by parity of the exponent a.

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H1_R1

def H1 : Prop := ∃ A : ℕ, ∀ a m s : ℕ, A < a → Even a → 0 < m → (2^a).Coprime s →
    2 < s*m → 2*s ≤ 2^a → 2^a*m-1 ∣ s*(2^a-s) →
    ∃ q e : ℕ, q.Prime ∧ 2 < q ∧ (q ∣ 2^a*m ∨ q ∣ 2^a*m-1) ∧
      0 < e ∧ (2^a*m) % q^e < (s*m) % q^e

def H2 : Prop := ∃ A : ℕ, ∀ a m s : ℕ, A < a → Odd a → 0 < m → (2^a).Coprime s →
    2 < s*m → 2*s ≤ 2^a → 2^a*m-1 ∣ s*(2^a-s) →
    ∃ q e : ℕ, q.Prime ∧ 2 < q ∧ (q ∣ 2^a*m ∨ q ∣ 2^a*m-1) ∧
      0 < e ∧ (2^a*m) % q^e < (s*m) % q^e

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_szekeres_strengthening_R2.H1 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, fun a m s ha hm hcop hsm hsle hdvd => ?_⟩
  by_cases he : Even a
  · exact hA1 a m s (by omega) he hm hcop hsm hsle hdvd
  · have ho : Odd a := Nat.not_even_iff_odd.mp he
    exact hA2 a m s (by omega) ho hm hcop hsm hsle hdvd

end OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H1_R1

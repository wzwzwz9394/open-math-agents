import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R2
import Mathlib

-- Reduction Erdos699.erdos_szekeres_strengthening.R2.H2.R1
-- Split the ternary carry family assertion by parity of k.

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H2_R1

def H1 : Prop := ∃ K : ℕ, ∀ k : ℕ, K < k → Even k →
    ∃ q e : ℕ, q.Prime ∧ 3 < q ∧ (q ∣ 3^k+1 ∨ q ∣ 3^k-1) ∧ 0 < e ∧
      q^e ≤ 2*(((3^k+1)/2) % q^e)

def H2 : Prop := ∃ K : ℕ, ∀ k : ℕ, K < k → Odd k →
    ∃ q e : ℕ, q.Prime ∧ 3 < q ∧ (q ∣ 3^k+1 ∨ q ∣ 3^k-1) ∧ 0 < e ∧
      q^e ≤ 2*(((3^k+1)/2) % q^e)

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_szekeres_strengthening_R2.H2 := by
  intro h1 h2
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  refine ⟨max K1 K2, fun k hk => ?_⟩
  by_cases he : Even k
  · exact hK1 k (by omega) he
  · have ho : Odd k := Nat.not_even_iff_odd.mp he
    exact hK2 k (by omega) ho

end OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H2_R1

import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1

-- Credit: @inho6019-star
-- Separate the finite (4,6) case from the remaining parameter ranges.
namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1
open OMA.S_de_bruijn_minimum_discrepancy

def H1 : Prop := ∃ w : ℕ → Fin 6, IsDeBruijn 4 6 w ∧
    ∀ s L (a b : Fin 6), L ≤ 6 ^ 4 → occ w a s L ≤ occ w b s L + 4

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ w : ℕ → Fin 5, IsDeBruijn n 5 w ∧
    ∀ s L (a b : Fin 5), L ≤ 5 ^ n → occ w a s L ≤ occ w b s L + n

def H3 : Prop := ∀ n k : ℕ, 3 ≤ n → 6 ≤ k → n ≠ 4 → ∃ w : ℕ → Fin k,
    IsDeBruijn n k w ∧ ∀ s L (a b : Fin k), L ≤ k ^ n → occ w a s L ≤ occ w b s L + n

def H4 : Prop := ∀ k : ℕ, 7 ≤ k → ∃ w : ℕ → Fin k, IsDeBruijn 4 k w ∧
    ∀ s L (a b : Fin k), L ≤ k ^ 4 → occ w a s L ≤ occ w b s L + 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 n k hn hk
  by_cases h5 : k = 5
  · subst k
    exact h2 n hn
  · have hk6 : 6 ≤ k := by omega
    by_cases h4n : n = 4
    · subst n
      by_cases h6 : k = 6
      · subst k
        exact h1
      · exact h4 k (by omega)
    · exact h3 n k hn hk6 h4n

end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1

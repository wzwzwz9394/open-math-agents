import OMAReductions.R_de_bruijn_minimum_discrepancy_R2
import Mathlib

-- Split the four-letter family from the remaining alphabet sizes, with bounded proof bundles.
namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1

open OMA.S_de_bruijn_minimum_discrepancy

def H1 : Prop := ∀ n : Nat, 3 ≤ n → n ≤ 7 →
  ∃ w : Nat → Fin 4, IsDeBruijn n 4 w ∧
    ∀ s L (a b : Fin 4), L ≤ 4 ^ n → occ w a s L ≤ occ w b s L + n

def H2 : Prop := ∃ w : Nat → Fin 4, IsDeBruijn 8 4 w ∧
  ∀ s L (a b : Fin 4), L ≤ 4 ^ 8 → occ w a s L ≤ occ w b s L + 8

def H3 : Prop := ∀ n : Nat, 9 ≤ n →
  ∃ w : Nat → Fin 4, IsDeBruijn n 4 w ∧
    ∀ s L (a b : Fin 4), L ≤ 4 ^ n → occ w a s L ≤ occ w b s L + n

def H4 : Prop := ∀ n k : Nat, 3 ≤ n → 5 ≤ k →
  ∃ w : Nat → Fin k, IsDeBruijn n k w ∧
    ∀ s L (a b : Fin k), L ≤ k ^ n → occ w a s L ≤ occ w b s L + n

theorem main : H1 → H2 → H3 → H4 → OMA.R_de_bruijn_minimum_discrepancy_R2.H2 := by
  intro h1 h2 h3 h4 n k hn hk
  by_cases e : k = 4
  · subst k
    by_cases hsmall : n ≤ 7
    · exact h1 n hn hsmall
    by_cases he : n = 8
    · subst n
      exact h2
    exact h3 n (by omega)
  · exact h4 n k hn (by omega)

end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1

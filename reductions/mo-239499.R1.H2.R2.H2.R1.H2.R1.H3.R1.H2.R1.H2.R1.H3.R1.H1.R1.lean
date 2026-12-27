import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1

private def Window (lo hi : ℕ) : Prop := ∀ m p q n : ℕ,
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  lo < m → m ≤ hi → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

def H1 : Prop := Window 367 431
def H2 : Prop := Window 431 495
def H3 : Prop := Window 495 541

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 m p q n hm hm9 hmr hlo hhi hp hq hpq hmod hmp hmq hbranch
  by_cases h431 : m ≤ 431
  · exact h1 m p q n hm hm9 hmr hlo h431 hp hq hpq hmod hmp hmq hbranch
  by_cases h495 : m ≤ 495
  · exact h2 m p q n hm hm9 hmr (by omega) h495 hp hq hpq hmod hmp hmq hbranch
  exact h3 m p q n hm hm9 hmr (by omega) hhi hp hq hpq hmod hmp hmq hbranch

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1

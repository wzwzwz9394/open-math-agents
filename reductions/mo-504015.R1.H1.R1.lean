import OMAReductions.R_mo_504015_R1

namespace OMA.R_mo_504015_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 31 ≤ q → q < 2048 → q % 4 = 1 →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ jacobiSym p q = -1 ∧ orderOf (q : ZMod p) = p - 1

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 2048 ≤ q → q < 4096 → q % 4 = 1 →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ jacobiSym p q = -1 ∧ orderOf (q : ZMod p) = p - 1

def H3 : Prop :=
  ∀ q : ℕ, q.Prime → 4096 ≤ q → q % 4 = 1 →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ jacobiSym p q = -1 ∧ orderOf (q : ZMod p) = p - 1

theorem main : H1 → H2 → H3 → OMA.R_mo_504015_R1.H1 := by
  intro lower upper tail q hp hlow hres
  rcases lt_or_ge q 2048 with h | h
  · exact lower q hp hlow h hres
  · rcases lt_or_ge q 4096 with h' | h'
    · exact upper q hp h h' hres
    · exact tail q hp h' hres

end OMA.R_mo_504015_R1_H1_R1

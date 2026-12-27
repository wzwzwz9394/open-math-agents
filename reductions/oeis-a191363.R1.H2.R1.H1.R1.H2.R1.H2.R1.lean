import OMAReductions.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ a u b p w : ℕ, a ≤ 300 → 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q^f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2^(a+1) < q) →
    u = (2^(a+1)-1)*b+2 →
    p.Prime → p%4=1 → p.Coprime w → u=p*w^2 →
    sigma 1 (w^2)%p=b%p → a%2=1 →
    1 < w → u.Coprime b → ((p+1)/2).Coprime w →
    (p+1)/2 ∣ 2^a*w^2+1 → (p%16=1 ∨ p%16=5) →
    (∀ q : ℕ, q.Prime → q ∣ (p+1)/2 → q%8=1 ∨ q%8=3) →
    sigma 1 u ≠ u+b

def H2 : Prop :=
  ∀ a u b p w : ℕ, 300 < a → 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q^f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2^(a+1) < q) →
    u = (2^(a+1)-1)*b+2 →
    p.Prime → p%4=1 → p.Coprime w → u=p*w^2 →
    sigma 1 (w^2)%p=b%p → a%2=1 →
    1 < w → u.Coprime b → ((p+1)/2).Coprime w →
    (p+1)/2 ∣ 2^a*w^2+1 → (p%16=1 ∨ p%16=5) →
    (∀ q : ℕ, q.Prime → q ∣ (p+1)/2 → q%8=1 ∨ q%8=3) →
    sigma 1 u ≠ u+b

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a u b p w
  by_cases h : a ≤ 300
  · exact h1 a u b p w h
  · exact h2 a u b p w (Nat.lt_of_not_ge h)

end OMA.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1_H2_R1

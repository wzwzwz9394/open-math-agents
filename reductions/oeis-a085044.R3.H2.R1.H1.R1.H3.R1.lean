import OMAReductions.R_oeis_a085044_R3_H2_R1_H1_R1

/-!
Split H3 at t = 300.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ t p s a : ℕ, t ≤ 300 → 2 ≤ t → p.Prime → Odd p → Odd a → p.Coprime a →
    (¬ ∃ p' q u : ℕ, p'.Prime ∧ q.Prime ∧ 2 ≠ p' ∧ 2 ≠ q ∧ p' ≠ q ∧
      1 + p'^2 = 2*q ∧ 0 < u ∧ (2*p'*q).Coprime u ∧ p^(4*s+1)*a^2 = p'^(2*t)*u) →
    (¬ ∃ q r : ℕ, q.Prime ∧ Odd q ∧ Odd r ∧ q.Coprime (p*a) ∧ r.Coprime (p*a) ∧
      r.divisors.card = 8 ∧ 1 + r = 2^(4*t+2)*q^2) →
    (¬ ∃ x p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ Odd p' ∧ Odd q' ∧ p' ≠ q' ∧
      p'.Coprime (p*a) ∧ q'.Coprime (p*a) ∧ x.Coprime (p*a) ∧
      (x^2).divisors.card = 2*t + 5 ∧ 2^t + p' = x ∧ x + 2^t = q') →
    (t = 2 → ¬ (3*5*41 : ℕ).Coprime (p*a) ∧ ¬ (5*17*53*67 : ℕ).Coprime (p*a) ∧
      ¬ (13*41*109*241 : ℕ).Coprime (p*a) ∧ ¬ (5*353*997 : ℕ).Coprime (p*a)) →
    (t = 3 → ¬ (5*281*419 : ℕ).Coprime (p*a) ∧ ¬ (3*7*11*13*107 : ℕ).Coprime (p*a)) →
    (t = 4 → ¬ (5*13 : ℕ).Coprime (p*a) ∧ ¬ (3*17 : ℕ).Coprime (p*a)) →
    (t = 7 → ¬ (5*23*37 : ℕ).Coprime (p*a) ∧ ¬ (13*17*43 : ℕ).Coprime (p*a)) →
    ∃ k : ℕ, 1 ≤ k ∧ (4^t*(p^(4*s+1)*a^2)).divisors.card + k.divisors.card =
      (4^t*(p^(4*s+1)*a^2) + k).divisors.card

def H2 : Prop :=
  ∀ t p s a : ℕ, 300 < t → 2 ≤ t → p.Prime → Odd p → Odd a → p.Coprime a →
    (¬ ∃ p' q u : ℕ, p'.Prime ∧ q.Prime ∧ 2 ≠ p' ∧ 2 ≠ q ∧ p' ≠ q ∧
      1 + p'^2 = 2*q ∧ 0 < u ∧ (2*p'*q).Coprime u ∧ p^(4*s+1)*a^2 = p'^(2*t)*u) →
    (¬ ∃ q r : ℕ, q.Prime ∧ Odd q ∧ Odd r ∧ q.Coprime (p*a) ∧ r.Coprime (p*a) ∧
      r.divisors.card = 8 ∧ 1 + r = 2^(4*t+2)*q^2) →
    (¬ ∃ x p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ Odd p' ∧ Odd q' ∧ p' ≠ q' ∧
      p'.Coprime (p*a) ∧ q'.Coprime (p*a) ∧ x.Coprime (p*a) ∧
      (x^2).divisors.card = 2*t + 5 ∧ 2^t + p' = x ∧ x + 2^t = q') →
    (t = 2 → ¬ (3*5*41 : ℕ).Coprime (p*a) ∧ ¬ (5*17*53*67 : ℕ).Coprime (p*a) ∧
      ¬ (13*41*109*241 : ℕ).Coprime (p*a) ∧ ¬ (5*353*997 : ℕ).Coprime (p*a)) →
    (t = 3 → ¬ (5*281*419 : ℕ).Coprime (p*a) ∧ ¬ (3*7*11*13*107 : ℕ).Coprime (p*a)) →
    (t = 4 → ¬ (5*13 : ℕ).Coprime (p*a) ∧ ¬ (3*17 : ℕ).Coprime (p*a)) →
    (t = 7 → ¬ (5*23*37 : ℕ).Coprime (p*a) ∧ ¬ (13*17*43 : ℕ).Coprime (p*a)) →
    ∃ k : ℕ, 1 ≤ k ∧ (4^t*(p^(4*s+1)*a^2)).divisors.card + k.divisors.card =
      (4^t*(p^(4*s+1)*a^2) + k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3_H2_R1_H1_R1.H3 := by
  intro h1 h2 t p s a
  by_cases h : t ≤ 300
  · exact h1 t p s a h
  · exact h2 t p s a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a085044_R3_H2_R1_H1_R1_H3_R1

import OMAReductions.R_oeis_a093245_R1

namespace OMA.R_oeis_a093245_R1_H1_R1

open OMA.S_oeis_a093245 Polynomial

def H1 : Prop := ∀ F : ℕ[X],
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ 9 ∧ ¬ 3 ∣ n ∧ F = (X ^ 2 + C n) ^ 2 + C n) →
    F.natDegree = 4 →
    Irreducible (F.map (Nat.castRingHom ℤ)) →
    Irreducible (F.map (Nat.castRingHom ℤ) + C 2) →
    (∀ q : ℕ, q.Prime → ∃ x : ZMod q,
      let y := (F.map (Nat.castRingHom (ZMod q))).eval x
      x*(x+2)*y*(y+2) ≠ 0) →
    ∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ (F.eval p).Prime ∧ (F.eval p+2).Prime

def H2 : Prop := ∀ F : ℕ[X],
    ¬ (∃ n : ℕ, 1 ≤ n ∧ n ≤ 9 ∧ ¬ 3 ∣ n ∧ F = (X ^ 2 + C n) ^ 2 + C n) →
    F.natDegree = 4 →
    Irreducible (F.map (Nat.castRingHom ℤ)) →
    Irreducible (F.map (Nat.castRingHom ℤ) + C 2) →
    (∀ q : ℕ, q.Prime → ∃ x : ZMod q,
      let y := (F.map (Nat.castRingHom (ZMod q))).eval x
      x*(x+2)*y*(y+2) ≠ 0) →
    ∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ (F.eval p).Prime ∧ (F.eval p+2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a093245_R1.H1 := by
  intro h1 h2 F hdeg hirr1 hirr2 hloc
  by_cases hfam : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 9 ∧ ¬ 3 ∣ n ∧ F = (X ^ 2 + C n) ^ 2 + C n
  · exact h1 F hfam hdeg hirr1 hirr2 hloc
  · exact h2 F hfam hdeg hirr1 hirr2 hloc

end OMA.R_oeis_a093245_R1_H1_R1

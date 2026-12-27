import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → p % 24 = 1 → p % 5 = 4 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∀ (s X : ℕ) [NeZero s], s.Coprime p → (4 * X = s + 1 ∨ 4 * X = s + p) →
      ∀ t : ℕ, t = 2 ∨ (-(p : ZMod s)) ^ t = 1 →
        t * (X.divisors.image (fun d : ℕ => (d : ZMod s))).card ≤ t / 2 * s.totient) →
    ∃ s X u v : ℕ, 0 < s ∧ s.Coprime p ∧ (4 * X = s + 1 ∨ 4 * X = s + p) ∧
      u ∣ X ∧ v ∣ X ∧ s ∣ u + p * v

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → p % 24 = 1 → p % 5 = 4 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∀ (s X : ℕ) [NeZero s], s.Coprime p → (4 * X = s + 1 ∨ 4 * X = s + p) →
      ∀ t : ℕ, t = 2 ∨ (-(p : ZMod s)) ^ t = 1 →
        t * (X.divisors.image (fun d : ℕ => (d : ZMod s))).card ≤ t / 2 * s.totient) →
    ∃ s X u v : ℕ, 0 < s ∧ s.Coprime p ∧ (4 * X = s + 1 ∨ 4 * X = s + p) ∧
      u ∣ X ∧ v ∣ X ∧ s ∣ u + p * v

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_Erdos242_erdos_242_R1_H1_R2_H2_R1_H2_R1

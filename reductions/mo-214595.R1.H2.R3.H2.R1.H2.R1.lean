import OMAReductions.R_mo_214595_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_214595_R1_H2_R3_H2_R1_H2_R1

/-- The modular witness used by the parent sieve. -/
private def oldWitness (t : ℕ) : Prop :=
  ∃ p k a s m e : ℕ, 1 < p ∧ p < 10 ^ 9 ∧ p < 10 ^ 2 ^ (3 + min a 1) ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
    a ≤ t ∧ s ∣ t - a ∧ a ≤ s + 5 ∧ s ≤ 10 ^ 9 ∧ e < m ∧ m < p ∧
    (10 ^ m ≡ 1 [MOD p]) ∧ (2 ^ (3 + 6 * a) ≡ e [MOD m]) ∧
    (e * 2 ^ (6 * s) ≡ e [MOD m]) ∧ (10 ^ e + k ≡ 0 [MOD p])

/-- A progression with a proper divisor at or above the old cap. -/
private def wideWitness (t : ℕ) : Prop :=
  ∃ p k a s m e : ℕ, 1000000000 ≤ p ∧ p < 2 ^ (3 + 6 * a) ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
    a ≤ t ∧ s ∣ t - a ∧ 0 < s ∧ s ≤ m ∧ e < m ∧ m < p ∧
    (10 ^ m ≡ 1 [MOD p]) ∧ (2 ^ (3 + 6 * a) ≡ e [MOD m]) ∧
    (e * 2 ^ (6 * s) ≡ e [MOD m]) ∧ (10 ^ e + k ≡ 0 [MOD p])

/-- Congruence restrictions on a prime divisor. -/
private def factorResidue (s k p : ℕ) : Prop :=
  match k with
  | 1 => 2 ^ (s + 2) ∣ p - 1 ∧
    (1 ≤ s → ((p % 5 = 1 ∨ p % 5 = 4) ↔ Even ((p - 1) / 2 ^ (s + 2))))
  | 3 => p % 3 = 1
  | 7 => p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4
  | 9 => p % 4 = 1
  | _ => False

/-- A necessary order bound on the negative offset modulo a prime divisor. -/
private def powerResidue (s k p : ℕ) : Prop :=
  (-(k : ZMod p)) ^ ((p - 1) / Nat.gcd (p - 1) (2 ^ (s + 1))) = 1

/-- Compute the residue of 10 ^ 2 ^ r modulo p by repeated squaring. -/
private def squareMod (p : ℕ) : ℕ → ℕ
  | 0 => 10 % p
  | r + 1 => (squareMod p r ^ 2) % p

/-- A divisor at most the square root, tested by modular squaring. -/
private def hasFactor (s k : ℕ) : Prop :=
  ∃ p : ℕ, 1 < p ∧ p ≤ 10 ^ 2 ^ s ∧ factorResidue s k p ∧
    powerResidue s k p ∧ (squareMod p (s + 1) + k) % p = 0

/-- Replace primality of each term with the absence of a bounded divisor satisfying
the congruence and power residue conditions. -/
def H1 : Prop :=
  ∀ s k : ℕ, k ∈ ({1, 3, 7, 9} : Finset ℕ) →
    ((10 ^ 2 ^ (s + 1) + k).Prime ↔ ¬ hasFactor s k)

/-- Finiteness of indices surviving all the divisor tests. -/
def H2 : Prop :=
  Set.Finite {t : ℕ | ¬ oldWitness t ∧ ¬ wideWitness t ∧
    ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬ hasFactor (2 + 6 * t) k}

theorem main : H1 → H2 → OMA.R_mo_214595_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2
  refine h2.subset ?_
  intro t ht
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro k hk
  have hr : 2 + 6 * t + 1 = 3 + 6 * t := by omega
  apply (h1 (2 + 6 * t) k hk).mp
  simpa only [hr] using ht.2.2 k hk

end OMA.R_mo_214595_R1_H2_R3_H2_R1_H2_R1

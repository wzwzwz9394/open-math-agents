import OMAReductions.R_Erdos478_erdos_478_R1_H2_R1

/-!
# Unit-Fraction Tolerance (`1 / m`) and Prime Residue Mod 4 Split for `Erdos478.erdos_478.R1.H2.R1.H1`

Eliminates the real tolerance `ε : ℝ` via Archimedean unit fractions `1 / (2 * m)` (`1 ≤ m`) and
splits odd primes `p ≥ 3` into their two residue classes modulo `4` via `max (max P₁ P₂) 3`:
- `H1`: primes `p ≡ 1 (mod 4)`;
- `H2`: primes `p ≡ 3 (mod 4)`.
-/

namespace OMA.R_Erdos478_erdos_478_R1_H2_R1_H1_R1

open scoped Classical

/-- Lower bound for missing factorial residues modulo primes `p ≡ 1 (mod 4)` at unit-fraction
tolerances `1 / (2 * m)` (`1 ≤ m`). -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p % 4 = 1 →
    1 / Real.exp 1 - 1 / (2 * (m : ℝ)) <
      (((Finset.univ : Finset (ZMod p)).filter
        (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card : ℝ) / (p : ℝ)

/-- Lower bound for missing factorial residues modulo primes `p ≡ 3 (mod 4)` at unit-fraction
tolerances `1 / (2 * m)` (`1 ≤ m`). -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p % 4 = 3 →
    1 / Real.exp 1 - 1 / (2 * (m : ℝ)) <
      (((Finset.univ : Finset (ZMod p)).filter
        (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card : ℝ) / (p : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos478_erdos_478_R1_H2_R1.H1 := by
  intro h1 h3 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  set m : ℕ := k + 1
  have hm : 1 ≤ m := by omega
  have hme : 1 / (2 * (m : ℝ)) < ε / 2 := by
    have h1m : 1 / (m : ℝ) < ε := by simpa [m] using hk
    have : 1 / (2 * (m : ℝ)) = (1 / (m : ℝ)) / 2 := by ring
    linarith
  obtain ⟨P₁, hP₁⟩ := h1 m hm
  obtain ⟨P₂, hP₂⟩ := h3 m hm
  refine ⟨max (max P₁ P₂) 3, ?_⟩
  intro p hp hge
  have hp_prime : p.Prime := hp.out
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hge
  have hodd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h14 | h34
  · have hlt := hP₁ p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge) h14
    linarith
  · have hlt := hP₂ p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge) h34
    linarith

end OMA.R_Erdos478_erdos_478_R1_H2_R1_H1_R1

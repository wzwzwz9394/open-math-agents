import OMAReductions.R_oeis_a339624_R1_H2_R1_H3_R1
import Mathlib

/-! The unbounded tail in @AaronChapman's exponent split.
A reversed short leading block is tested against one zero class for nonunits
and against two local unit orbits otherwise. The widths are logarithmic in k. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a339624_R1_H2_R1_H3_R1_H3_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a339624

private def front (n k w : ℕ) : ℕ :=
  Nat.ofDigits 10 (((Nat.digits 10 (n^k)).reverse).take w)

private def wide (k : ℕ) := min k (4 * Nat.log 2 k + 6)
private def narrow (k : ℕ) := 2 * Nat.log 10 k + 4

private lemma localEq {n k : ℕ} (hp : Pal (n^k)) (w d : ℕ) (hd : d ∣ 10) :
    front n k w % d^w = n^k % d^w := by
  unfold front
  rw [show (Nat.digits 10 (n^k)).reverse = _ from hp,
    ← Nat.self_mod_pow_eq_ofDigits_take w (n^k) (by decide : 2 ≤ 10)]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow_of_dvd hd w)

private def orbit (n k d : ℕ) : ℕ :=
  n^(k % Nat.totient (d ^ narrow k)) % d ^ narrow k

private lemma unitEq {n k d : ℕ} (hp : Pal (n^k)) (hc : Nat.Coprime n 10)
    (hd : d ∣ 10) (hl : 1 < d) :
    front n k (narrow k) % d ^ narrow k = orbit n k d := by
  rw [localEq hp _ _ hd]
  have hn : 1 < d ^ narrow k := one_lt_pow₀ hl (by unfold narrow; omega)
  exact Nat.pow_totient_mod hn ((hc.of_dvd_right hd).pow_right _)

/-- A divisibility test on leading digits only. -/
def H1 : Prop := ∀ n k : ℕ, 1 < n → n ≤ 25 → 40 < k → 1 < n.gcd 10 →
  ¬ (n.gcd 10) ^ wide k ∣ front n k (wide k)

/-- At least one of two short periodic residue tests must miss. -/
def H2 : Prop := ∀ n k : ℕ, 1 < n → n ≤ 25 → 40 < k → Nat.Coprime n 10 →
  front n k (narrow k) % 2 ^ narrow k ≠ orbit n k 2 ∨
  front n k (narrow k) % 5 ^ narrow k ≠ orbit n k 5

theorem main : H1 → H2 → OMA.R_oeis_a339624_R1_H2_R1_H3_R1.H3 := by
  intro h₁ h₂ n k hn hu hk hp
  by_cases hc : Nat.Coprime n 10
  · rcases h₂ n k hn hu hk hc with h|h
    · exact h (unitEq hp hc (by decide) (by decide))
    · exact h (unitEq hp hc (by decide) (by decide))
  · have hg : 1 < n.gcd 10 := by
      have := Nat.gcd_pos_of_pos_left 10 (by omega : 0 < n)
      unfold Nat.Coprime at hc
      omega
    apply h₁ n k hn hu hk hg
    apply Nat.dvd_of_mod_eq_zero
    rw [localEq hp _ _ (Nat.gcd_dvd_right n 10)]
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left n 10) _)
      (pow_dvd_pow n (min_le_left _ _)))

end
end OMA.R_oeis_a339624_R1_H2_R1_H3_R1_H3_R1


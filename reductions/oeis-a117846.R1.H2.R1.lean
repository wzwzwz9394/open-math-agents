import OMAReductions.R_oeis_a117846_R1
import Mathlib

/-!
# A carry-run obstruction for A117846
Credit: @Zihanbubu. Source: https://oeis.org/A117846
Uses the moving-modulus coordinates of @Amaya12138 in oeis-a117846.R1.

For a path that avoids zero, H1 gives a logarithmic lower bound on
the cumulative number of carries by charging each carry a full digit
budget. During a string of carries, the adjusted deficit k + 4 - u(k)
doubles exactly. Combined with the budget, this rules out runs as in H2,
whose required length is only of order log log k. H2 concerns the bits
of the scalar recurrence without any reachability condition.
-/

namespace OMA.R_oeis_a117846_R1_H2_R1
open Filter Finset OMA.S_oeis_a117846
open scoped Topology

/-- Each carry can pay for at most one binary digit budget up to time k. -/
def H1 : Prop :=
  ∀ (m : ℕ) (u w : ℕ → ℕ),
    (∀ k ≥ m, 0 < u k ∧ u k ≤ k) →
    (∀ k ≥ m, (u (k+1) = 2*u k ∧ w k = w (k+1)) ∨ w k < w (k+1)) →
    ∀ k ≥ m, k ≤ m + (w k + 1) * (Nat.log 2 k + 1)

/-- A run criterion on just the moving-modulus orbit, without the offset,
initial seed representation, or cumulative carry budget. -/
def H2 : Prop :=
  ∀ (m : ℕ) (u : ℕ → ℕ),
    (∀ k ≥ m, 0 < u k ∧ u k ≤ k) →
    (∀ k ≥ m, u (k+1) = (2*u k) % (k+3)) →
    ∀ N : ℕ, ∃ k ≥ N, ∃ L : ℕ, 4 * (Nat.log 2 k + 1) ≤ 2^L ∧
      ∀ j < L, k + j + 3 ≤ 2 * u (k+j)

lemma deficit (m : ℕ) (u : ℕ → ℕ) (hu : ∀ k ≥ m, u k ≤ k)
    (recU : ∀ k ≥ m, u (k+1) = (2*u k) % (k+3))
    (k : ℕ) (hk : m ≤ k) (L : ℕ)
    (hr : ∀ j < L, k+j+3 ≤ 2*u (k+j)) :
    (k+4-u k) * 2^L = k+L+4-u (k+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have a := ih fun j hj => hr j (by omega)
    rw [pow_succ, ← mul_assoc, a, ← Nat.add_assoc, recU (k+L) (by omega)]
    have b := hu (k+L) (by omega)
    have c := hr L (by omega)
    rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a117846_R1.H2 := by
  intro cost runs m u w _ budget recU recW
  by_contra! avoid
  have hu (k : ℕ) (hk : m ≤ k) : 0 < u k ∧ u k ≤ k := by
    have := budget k hk
    have := avoid k hk
    omega
  have hstep (k : ℕ) (hk : m ≤ k) :
      (u (k+1) = 2*u k ∧ w k = w (k+1)) ∨ w k < w (k+1) := by
    rw [recU k hk, recW k hk]
    rcases lt_or_ge (2*u k) (k+3) with h | h
    · exact .inl ⟨Nat.mod_eq_of_lt h, by rw [Nat.div_eq_of_lt h, add_zero]⟩
    · exact .inr (Nat.lt_add_of_pos_right (Nat.div_pos h (by omega)))
  obtain ⟨k,hk,L,hL,hr⟩ := runs m u (fun i hi => hu i hi) recU (2*m+1)
  have hmk : m ≤ k := by omega
  have c := cost m u w (fun i hi => hu i hi) hstep k hmk
  have hd := deficit m u (fun i hi => (hu i hi).2) recU k hmk L hr
  have b := budget k hmk
  have a := Nat.mul_le_mul (show w k + 4 ≤ k+4-u k by omega) (le_refl (2^L : ℕ))
  have e := Nat.mul_le_mul_left (w k + 1) hL
  have p : L < 2^L := Nat.lt_two_pow_self
  rw [hd] at a
  rw [show w k + 4 = (w k + 1) + 3 by omega, Nat.add_mul] at a
  rw [← Nat.mul_assoc, Nat.mul_comm (w k + 1) 4, Nat.mul_assoc] at e
  omega

end OMA.R_oeis_a117846_R1_H2_R1

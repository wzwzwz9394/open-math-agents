import OMAReductions.R_Erdos890_erdos_890_parts_a_R2

/-!
Take the window starting at k! t + 1. Removing j from its j-th entry
leaves a linear form with constant term one. These forms have no local
obstruction to simultaneous primality since t = 0 works modulo every prime.
The remaining conjectural input allows prime powers as well.
-/

namespace OMA.R_Erdos890_erdos_890_parts_a_R2_H2_R1

open Finset

/-- Every small index divides the common step, giving an exact factorization. -/
def H1 : Prop :=
  ∀ k j t : ℕ, 1 ≤ j → j ≤ k →
    Nat.factorial k * t + j = j * (Nat.factorial k / j * t + 1)

/-- Simultaneous prime powers for the reciprocal slopes of the factorial. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ p e : ℕ, Nat.Prime p ∧
      Nat.factorial k / j * t + 1 = p ^ e

theorem factorization : H1 := by
  intro k j t hj hjk
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.dvd_factorial hj hjk)]

theorem main : H1 → H2 → OMA.R_Erdos890_erdos_890_parts_a_R2.H2 := by
  intro splitForm powers k hk B
  obtain ⟨t, ht, forms⟩ := powers k hk B
  refine ⟨Nat.factorial k * t + 1, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right t (Nat.factorial_pos k)
    rw [Nat.one_mul] at h
    omega
  calc
    _ ≤ ∑ _i ∈ range k, (1 : ℕ) := by
      apply sum_le_sum
      intro i hi
      have hj : 1 + i ≤ k := by have := mem_range.mp hi; omega
      obtain ⟨p, e, hp, he⟩ := forms (1 + i) (by omega) hj
      rw [Nat.add_assoc, splitForm k (1 + i) t (by omega) hj, he]
      unfold Erdos890.omegaGt
      refine (card_le_card (t := {p}) ?_).trans (by simp)
      intro q hq
      obtain ⟨hqf, hlarge⟩ := mem_filter.mp hq
      obtain ⟨hqprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hqf
      rcases hqprime.dvd_mul.mp hdvd with hsmall | hpow
      · have := Nat.le_of_dvd (by omega : 0 < 1 + i) hsmall
        omega
      · exact mem_singleton.mpr ((Nat.dvd_prime hp).mp
          (hqprime.dvd_of_dvd_pow hpow) |>.resolve_left hqprime.ne_one)
    _ = k := by simp

end OMA.R_Erdos890_erdos_890_parts_a_R2_H2_R1

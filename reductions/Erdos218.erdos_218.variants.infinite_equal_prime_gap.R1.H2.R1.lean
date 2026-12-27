import OMAReductions.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1

/-!
Fix the common difference at six and sieve one residue class modulo 210.
H1 is a finite covering certificate, decidable by testing offsets 48 through 58.
H2 is a sufficient special case of the prime tuples conjecture. The forms
are admissible since at zero they take distinct prime values and at one
none is divisible by any of 47, 53, 59. This restriction loses generality.
-/

namespace OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 47 < r → r < 59 → r ≠ 53 →
    ∃ q : ℕ, 1 < q ∧ q < 47 ∧ q ∣ 210 ∧ q ∣ r

def H2 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
    (210 * k + 47).Prime ∧ (210 * k + 53).Prime ∧ (210 * k + 59).Prime

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1.H2 := by
  intro cover triples N
  obtain ⟨k, hk, hp, hm, he⟩ := triples N
  have exclude (m : ℕ) (lo : 210 * k + 47 < m) (hi : m < 210 * k + 59)
      (ne : m ≠ 210 * k + 53) : ¬ m.Prime := by
    obtain ⟨q, hq, hsmall, hbase, hr⟩ :=
      cover (m - 210 * k) (by omega) (by omega) (by omega)
    have hd : q ∣ m := by
      have h := dvd_add (dvd_mul_of_dvd_left hbase k) hr
      rwa [Nat.add_sub_of_le (by omega : 210 * k ≤ m)] at h
    intro prime
    rcases (Nat.dvd_prime prime).mp hd with h | h <;> omega
  refine ⟨210 * k + 47, 3, by omega, by decide, hp, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact hm
  · rw [Nat.add_assoc]
    exact he
  · intro m lo hi
    exact exclude m lo (by omega) (by omega)
  · intro m lo hi
    exact exclude m (by omega) (by omega) (by omega)

end OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1_H2_R1

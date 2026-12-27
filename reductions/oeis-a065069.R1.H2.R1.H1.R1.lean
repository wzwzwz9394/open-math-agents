import OMAReductions.R_oeis_a065069_R1_H2_R1
import Mathlib

/-! Any repeated prime in the 13 outstanding Fibonacci numbers must
also be a Fibonacci-Wieferich prime. A kernel-checked product tree
removes small primes and all the possible index divisors. The remaining
test is restricted to divisors of the neighboring-index gcd with a
size bound coming from strong divisibility. -/

namespace OMA.R_oeis_a065069_R1_H2_R1_H1_R1

/-- The general two-way square test, independent of the index list. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 5 < p → p.Coprime n →
    (p^2 ∣ Nat.fib n ↔ p ∣ Nat.fib n ∧
      (p^2 ∣ Nat.fib (p-1) ∨ p^2 ∣ Nat.fib (p+1)))

/-- Eliminate all primes up to the exact product-tree cutoff. -/
def H2 : Prop :=
  ∀ n ∈ ([1711, 2189, 2947, 3151, 3197, 3406, 5017, 6501, 6754, 6773, 8128, 8515, 10603] : List ℕ), n ≠ 0 ∧ n ≤ 65536 ∧
    ∀ p : ℕ, p.Prime → p^2 ∣ Nat.fib n → 65536 < p

/-- Exclude a Wall-Sun-Sun prime in the explicit gcd window.
Only ordinary divisibility at n is asked about. -/
def H3 : Prop :=
  ∀ n ∈ ([1711, 2189, 2947, 3151, 3197, 3406, 5017, 6501, 6754, 6773, 8128, 8515, 10603] : List ℕ),
    ∀ p : ℕ, p.Prime → 65536 < p → ∀ m ∈ ({p-1,p+1} : Set ℕ),
      p^2 ∣ Nat.fib m → 48 ≤ Nat.gcd n m → p^2 ≤ Nat.fib (Nat.gcd n m) →
        ¬ p ∣ Nat.fib n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a065069_R1_H2_R1.H1 := by
  intro transfer small exclude n hn
  obtain ⟨hn0,ht,large⟩ := small n hn
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp h
  rw [← pow_two] at h
  have hb : 65536 < p := large p hp h
  have hn' := Nat.pos_of_ne_zero hn0
  have hc : p.Coprime n :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn' (by omega))
  obtain ⟨hd,hp'⟩ := (transfer p n hp (by omega) hc).mp h
  have step (m : ℕ) (hm : m ∈ ({p-1,p+1} : Set ℕ)) (hw : p^2 ∣ Nat.fib m) : False := by
    have hg := Nat.dvd_gcd h hw
    rw [← Nat.fib_gcd] at hg
    have hg' := Nat.gcd_pos_of_pos_left m hn'
    have hbound := Nat.le_of_dvd (Nat.fib_pos.mpr hg') hg
    apply exclude n hn p hp hb m hm hw _ hbound hd
    by_contra! hsmall
    have hl := Nat.fib_mono (show Nat.gcd n m ≤ 47 by omega)
    have hu : Nat.fib 47 < 65536^2 := by decide +kernel
    have hv := Nat.pow_le_pow_left hb.le 2
    omega
  rcases hp' with h' | h'
  · exact step (p-1) (by simp) h'
  · exact step (p+1) (by simp) h'

end OMA.R_oeis_a065069_R1_H2_R1_H1_R1

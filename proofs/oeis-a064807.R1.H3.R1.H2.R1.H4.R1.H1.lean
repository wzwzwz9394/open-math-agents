import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1

/-!
Proof of `oeis-a064807.R1.H3.R1.H2.R1.H4.R1.H1`.
If `2 ∣ n` and `n` has at least `6` distinct prime factors, then `n` is divisible by `2` and
at least `5` odd primes `≥ 3`, so `n ≥ 2 * 3 ^ 5 = 486`, contradicting `n ≤ 300`.
-/

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro n _ hle hmod _ h2 _ _ _ hcard _ _ _
  have hn0 : n ≠ 0 := by omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  let S := n.primeFactors.erase 2
  have hScard : 5 ≤ S.card := by
    have h : S.card = n.primeFactors.card - 1 := Finset.card_erase_of_mem h2mem
    omega
  have hprod3 : 3 ^ S.card ≤ ∏ p ∈ S, p := by
    calc 3 ^ S.card = ∏ _ ∈ S, 3 := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => by
          have hpne : p ≠ 2 := (Finset.mem_erase.mp hp).1
          have hpp : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
          have := hpp.two_le
          omega
  have hpow : 3 ^ 5 ≤ 3 ^ S.card := Nat.pow_le_pow_right (by omega) hScard
  have hprod_eq : 2 * ∏ p ∈ S, p = ∏ p ∈ n.primeFactors, p :=
    Finset.mul_prod_erase n.primeFactors (fun p => p) h2mem
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  omega

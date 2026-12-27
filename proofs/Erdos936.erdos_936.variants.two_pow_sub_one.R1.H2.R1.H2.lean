import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R1

/-!
# Multiplicativity of the radical over coprime positive integers

Proves `OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R1.H2`:
for coprime positive natural numbers `a` and `b`, the product of the prime
factors of `a * b` equals the product of the prime factors of `a` times the
product of the prime factors of `b`.

By `Nat.primeFactors_mul`, `(a * b).primeFactors = a.primeFactors ∪ b.primeFactors`,
and coprimality makes the two finite sets disjoint, so `Finset.prod_union` closes
the identity.
-/

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R1.H2 := by
  intro a b ha hb hcop
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union]
  refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
  have hd : p ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
  rw [hcop.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

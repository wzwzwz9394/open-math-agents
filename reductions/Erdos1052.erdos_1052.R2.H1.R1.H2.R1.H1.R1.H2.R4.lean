import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-!
# Compress the exponents of incoming blocks

If q divides p+1 for odd primes q and p then q is coprime to
p-1. Raising to q is injective on the units modulo p and fixes
minus one. Thus a source with exponent m times a power of q
can supply p only if its compressed shift r^m+1 already does.

H2 asks for a finite list of source bases and residual exponents
for each fixed q. The discarded power of q can vary without a
bound. This is a stronger structural conjecture than a numerical
deficit bound: the possible supplying primes themselves are then
in a fixed finite union of prime supports. Neither the list nor
its existence is assumed to follow from the balance identity.
Both children remain open in this file.

Credit: @TheBeems
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R4
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p q r m k : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ 2 →
    q ∣ p + 1 → p ∣ 1 + r ^ (m * q^k) → p ∣ 1 + r^m

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ A : Finset (ℕ × ℕ),
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let c := ∏ r ∈ R, r ^ n.factorization r
      let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
      4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      ∀ p ∈ T, q ∣ p+1 →
        ∃ z ∈ A, z.1 ∈ n.primeFactors ∧
          (∃ k : ℕ, n.factorization z.1 = z.2 * q^k) ∧
          p ∣ 1 + z.1 ^ n.factorization z.1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro strip cover q
  by_cases hq : q.Prime ∧ q ≠ 2
  · obtain ⟨A, hA⟩ := cover q hq.1 hq.2
    let U := A.biUnion (fun z => (1 + z.1 ^ z.2).primeFactors)
    let w (p : ℕ) := (p+1).factorization q
    refine ⟨∑ p ∈ U, w p, ?_⟩
    intro n hn
    dsimp only
    intro hs hr ha hprime hne
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    have incl : T ⊆ S := Finset.filter_subset _ _
    have subset : T.filter (fun p => q ∣ p+1) ⊆ U := by
      intro p h
      obtain ⟨hp,hd⟩ := Finset.mem_filter.mp h
      obtain ⟨hpf,hodd,_⟩ := Finset.mem_filter.mp (incl hp)
      have pp := Nat.prime_of_mem_primeFactors hpf
      obtain ⟨z,hz,_,⟨k,hk⟩,hsup⟩ := hA n hn hs hr ha p hp hd
      rw [hk] at hsup
      have small := strip p q z.1 z.2 k pp hodd hprime hne hd hsup
      exact Finset.mem_biUnion.mpr ⟨z,hz,Nat.mem_primeFactors.mpr
        ⟨pp,small,by positivity⟩⟩
    have hprod : (∏ p ∈ T, ordCompl[2] (p+1)).factorization q = ∑ p ∈ T, w p := by
      rw [Nat.factorization_prod_apply (fun p _ =>
        (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne')]
      apply Finset.sum_congr rfl
      intro p _
      simp [w, Nat.factorization_ordCompl, Finsupp.erase_ne hne]
    have trim : (∑ p ∈ T.filter (fun p => q ∣ p+1), w p) = ∑ p ∈ T, w p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hd : q ∣ p+1
      · rw [if_pos hd]
      · rw [if_neg hd]
        exact (Nat.factorization_eq_zero_of_not_dvd hd).symm
    have le : (∑ p ∈ T, w p) ≤ ∑ p ∈ U, w p := by
      rw [← trim]
      exact Finset.sum_le_sum_of_subset subset
    have eq := sink_balance hn incl hne
    rw [hprod] at eq
    exact eq.symm.le.trans (add_le_add le_rfl le)
  · refine ⟨0, ?_⟩
    intro n hn
    dsimp only
    intro hs hr ha hprime hne
    exact (hq ⟨hprime,hne⟩).elim

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R4

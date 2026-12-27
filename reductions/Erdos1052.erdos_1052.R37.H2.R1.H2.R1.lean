import OMAReductions.R_Erdos1052_erdos_1052_R37_H2_R1

/-! Reduce odd-edge sparsity to finiteness at fixed abundance and a uniform bound on chain heads. -/

namespace OMA.R_Erdos1052_erdos_1052_R37_H2_R1_H2_R1

open Finset
open scoped Classical

/-- At fixed abundance, a bound on the number of heads leaves only finitely
many pairwise coprime block sets. A link runs from y to x = 2^h y - 1. -/
def H1 : Prop :=
  ∀ (k : ℕ) (r : ℝ), {S : Finset ℕ |
    (∀ a ∈ S, 1 < a) ∧
    (∀ a ∈ S, ∀ b ∈ S, a < b → a.Coprime b) ∧
    (S.filter fun x => ¬∃ y ∈ S, 1 < y ∧ Odd y ∧ y < x ∧ Odd x ∧
      ∃ h : ℕ, 1 ≤ h ∧ h ≤ 4 ∧ x + 1 = 2 ^ h * y).card ≤ k ∧
    (∏ a ∈ S, (1 + (a : ℝ)⁻¹)) = r}.Finite

/-- Uniformly bound the heads of the whole-block chains. The even block
is isolated and contributes one head. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, 0 < n → 4 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    let S := n.primeFactors.image fun p => p ^ n.factorization p
    (S.filter fun x => ¬∃ y ∈ S, 1 < y ∧ Odd y ∧ y < x ∧ Odd x ∧
      ∃ h : ℕ, 1 ≤ h ∧ h ≤ 4 ∧ x + 1 = 2 ^ h * y).card ≤ k

lemma blocks_facts {n : ℕ} (hn : 0 < n)
    (bal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    let S := n.primeFactors.image fun p => p ^ n.factorization p
    (∀ a ∈ S, 1 < a) ∧
    (∀ a ∈ S, ∀ b ∈ S, a < b → a.Coprime b) ∧
    S.card = n.primeFactors.card ∧ (∏ a ∈ S, (1 + (a : ℝ)⁻¹)) = 2 := by
  intro S
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have hi : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq he
    change p ^ n.factorization p = q ^ n.factorization q at he
    have hf := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    rw [he, Nat.primeFactors_prime_pow (hexp q hq).ne' (Nat.prime_of_mem_primeFactors hq)] at hf
    exact (singleton_inj.mp hf).symm
  refine ⟨?_, ?_, card_image_of_injOn hi, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact one_lt_pow' (Nat.prime_of_mem_primeFactors hp).one_lt (hexp p hp).ne'
  · intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) (by rintro rfl; exact lt_irrefl _ hab)
  have hprod : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R37.prod_primeFactors_pow_self hn.ne'
  have hsum : ∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast bal
  have hrow (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 + (↑(p ^ n.factorization p : ℕ) : ℝ)⁻¹ =
      (1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p := by
    have hpos : 0 < (p : ℝ) ^ n.factorization p := by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    push_cast
    field_simp
    ring
  unfold S
  rw [prod_image hi, prod_congr rfl hrow, prod_div_distrib, hsum, hprod]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R37_H2_R1.H2 := by
  intro shapes ⟨k, hk⟩
  obtain ⟨B, hb⟩ := ((shapes k 2).image Finset.card).bddAbove
  refine ⟨B * B, ?_⟩
  intro n hn ha bal
  obtain ⟨hg, hc, hcard, he⟩ := blocks_facts hn bal
  have bound : n.primeFactors.card ≤ B :=
    hb ⟨_, ⟨hg, hc, hk n hn ha bal, he⟩, hcard⟩
  have hs := (card_le_card (erase_subset 2 n.primeFactors)).trans bound
  apply (card_filter_le _ _).trans
  rw [card_product]
  exact Nat.mul_le_mul hs hs

end OMA.R_Erdos1052_erdos_1052_R37_H2_R1_H2_R1

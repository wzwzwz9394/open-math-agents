import OMAReductions.R_Erdos396_erdos_396_R39

namespace OMA.R_Erdos396_erdos_396_R39_H2_R1

open Finset

/-- A local bound, since any common prime power dividing n+1 and n-i divides i+1. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → p ≤ k → p ^ ((k + 1) * (k + 1)) ∣ n + 1 →
    (∑ i ∈ range (k + 1), (n - i).factorization p) ≤ ((k + 1) * (k + 1))

/-- Find a point in a fixed progression avoiding large-prime digit obstructions.
Only prime powers with a small residue need to be tested. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ ((k + 1) * (k + 1)) ∣ n + 1) ∧
    ∀ p a : ℕ, p.Prime → k < p → n % p ^ a ≤ k → a ≤ ((Ico 1 (Nat.log p (n + n) + 1)).filter
      fun j => p ^ j ≤ n % p ^ j + n % p ^ j).card

lemma kummer (n p : ℕ) (hp : p.Prime) :
    n.centralBinom.factorization p = ((Ico 1 (Nat.log p (n + n) + 1)).filter
      fun j => p ^ j ≤ n % p ^ j + n % p ^ j).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.factorization_choose' hp (Nat.lt_succ_self _)

lemma forced (n p b : ℕ) (hp : p.Prime) (h : p ^ b ∣ n + 1) :
    b ≤ n.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n+n) < Nat.log p (n+n) + b + 1 by omega)]
  have hc : (Ico 1 (b+1)).card = b := by simp
  apply le_trans hc.ge
  apply card_le_card
  intro j hj
  obtain ⟨hl, hu⟩ := mem_Ico.mp hj
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, by omega⟩, ?_⟩
  have hd := dvd_trans (pow_dvd_pow p (show j ≤ b by omega)) h
  have ht : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt ht] at hz
  by_contra! hn
  rw [Nat.mod_eq_of_lt (show n % p ^ j + 1 < p ^ j by omega)] at hz
  exact Nat.succ_ne_zero _ hz

lemma pos (k m : ℕ) : (∏ q ∈ (range (k+1)).filter Nat.Prime, q ^ m.factorization q) ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun q hq =>
    pow_ne_zero _ (mem_filter.mp hq).2.ne_zero

lemma valuation (k m p : ℕ) :
    ((∏ q ∈ (range (k+1)).filter Nat.Prime, q ^ m.factorization q)).factorization p = if p ≤ k then m.factorization p else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (mem_filter.mp hq).2.ne_zero)]
  by_cases h : p ∈ (range (k+1)).filter Nat.Prime
  · obtain ⟨hk, hp⟩ := mem_filter.mp h
    rw [sum_eq_single_of_mem p h, hp.factorization_pow]
    · simp [Nat.le_of_lt_succ (mem_range.mp hk)]
    · intro q hq hne
      rw [(mem_filter.mp hq).2.factorization_pow]
      simp [hne, Ne.symm hne]
  · rw [sum_eq_zero]
    · simp only [mem_filter, mem_range, Nat.lt_succ_iff] at h
      by_cases hk : p ≤ k
      · simp [Nat.factorization_eq_zero_of_not_prime _ (fun hp => h ⟨hk, hp⟩)]
      · simp [hk]
    · intro q hq
      have hne : q ≠ p := by rintro rfl; contradiction
      rw [(mem_filter.mp hq).2.factorization_pow]
      simp [hne, Ne.symm hne]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R39.H2 := by
  intro h1 h2 k
  obtain ⟨n, hn, hs, hr⟩ := h2 k
  refine ⟨n, hn, ?_, ?_⟩
  · change (∏ i ∈ range (k+1), (∏ q ∈ (range (k+1)).filter Nat.Prime, q ^ (n-i).factorization q)) ∣ n.centralBinom
    apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr
      (fun i _ => pos k (n-i))) (Nat.centralBinom_pos n).ne').mp
    intro p
    rw [Nat.factorization_prod_apply (fun i _ => pos k (n-i))]
    simp_rw [valuation]
    by_cases hk : p ≤ k
    · simp only [if_pos hk]
      by_cases hp : p.Prime
      · exact (h1 k n p hn hp hk (hs p hp hk)).trans (forced n p _ hp (hs p hp hk))
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · simp [hk]
  · intro i hi
    change (n-i) / (∏ q ∈ (range (k+1)).filter Nat.Prime, q ^ (n-i).factorization q) ∣ n.centralBinom
    have hm : n-i ≠ 0 := by simp at hi; omega
    have hd : (∏ q ∈ (range (k+1)).filter Nat.Prime, q ^ (n-i).factorization q) ∣ n-i := by
      apply (Nat.factorization_le_iff_dvd (pos _ _) hm).mp
      intro p
      rw [valuation]
      split <;> simp
    apply (Nat.factorization_le_iff_dvd
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd)
        (Nat.pos_of_ne_zero (pos _ _))).ne' (Nat.centralBinom_pos n).ne').mp
    intro p
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, valuation]
    by_cases hk : p ≤ k
    · simp [hk]
    simp only [if_neg hk, tsub_zero]
    by_cases hp : p.Prime
    · rw [kummer n p hp]
      apply hr p _ hp (by omega)
      have hd' : p ^ (n-i).factorization p ∣ n-i := Nat.ordProj_dvd _ _
      have he : n = (n-i) + i := by simp at hi; omega
      calc
        _ = ((n-i) + i) % p ^ (n-i).factorization p := congrArg (· % p ^ (n-i).factorization p) he
        _ ≤ k := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd', zero_add, Nat.mod_mod]
          exact (Nat.mod_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R39_H2_R1

import OMAReductions.R_Erdos396_erdos_396_R38

namespace OMA.R_Erdos396_erdos_396_R38_H2_R1

open Nat Finset

/-- If the low digits of n are all maximal and contain m, subtracting
m needs no borrows, so the binomial coefficient is a p-adic unit. -/
def H1 : Prop :=
  ∀ m n p r : ℕ, m ≤ n → p.Prime → m < p ^ r → p ^ r ∣ n + 1 →
    (n.choose m).factorization p = 0

/-- Find a point in a fixed progression where the large prime factors
of the binomial coefficient occur simply and each admits one carry. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ≤ n ∧ m.factorial ^ (m + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → m < p → p ∣ n.choose m →
      ¬ p ^ 2 ∣ n.choose m ∧ ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R38.H2 := by
  intro unit sieve k
  let m := k + 1
  obtain ⟨n, hn, hd, hs⟩ := sieve m (Nat.succ_pos k)
  refine ⟨n, hn, ?_⟩
  intro p hp hdiv
  right
  change p ∣ n.descFactorial m at hdiv
  change (n.descFactorial m).factorization p ≤ _
  rw [descFactorial_eq_factorial_mul_choose] at hdiv ⊢
  have hc := (Nat.choose_pos hn).ne'
  rw [Nat.factorization_mul (factorial_ne_zero m) hc, Finsupp.add_apply,
    centralBinom_eq_two_mul_choose]
  by_cases small : p ≤ m
  · have hd' := dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr small) (m + 1)) hd
    have hm : m < p ^ (m + 1) :=
      lt_trans (Nat.lt_succ_self m) (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left hp.two_le _))
    rw [unit m n p _ hn hp hm hd', add_zero]
    let a := m.factorial.factorization p
    have ha : p ^ a ∣ n + 1 :=
      dvd_trans (Nat.ordProj_dvd m.factorial p)
        (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero m)) hd)
    let b := Nat.log p (2 * n) + a + 1
    rw [Nat.factorization_choose hp (by omega : n ≤ 2 * n)
      (show Nat.log p (2 * n) < b by unfold b; omega), show 2 * n - n = n by omega]
    have size : (Ico 1 (a + 1)).card = a := by simp
    apply size.ge.trans
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hil⟩ := Finset.mem_Ico.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi, by unfold b; omega⟩, ?_⟩
    have hpow : 1 < p ^ i := one_lt_pow₀ hp.one_lt (by omega)
    have hz := Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow p (by omega : i ≤ a)) ha)
    rw [Nat.add_mod_eq_sub, Nat.mod_eq_of_lt hpow] at hz
    change p ^ i ≤ n % p ^ i + n % p ^ i
    split at hz
    · simp at hz
    · rename_i h
      have bound : p ^ i ≤ n % p ^ i + 1 := le_of_not_gt h
      have pos : 1 ≤ n % p ^ i := by omega
      exact bound.trans (Nat.add_le_add_left pos _)
  · have hf := mt hp.dvd_factorial.mp small
    obtain ⟨hsq, j, hj, hcarry⟩ := hs p hp (by omega) ((hp.dvd_mul.mp hdiv).resolve_left hf)
    rw [Nat.factorization_eq_zero_of_not_dvd hf, zero_add]
    have hle : (n.choose m).factorization p ≤ 1 := by
      rw [hp.pow_dvd_iff_le_factorization hc] at hsq
      omega
    apply hle.trans
    rw [Nat.factorization_choose hp (by omega : n ≤ 2 * n)
      (show Nat.log p (2 * n) < Nat.log p (2 * n) + j by omega),
      show 2 * n - n = n by omega]
    apply Finset.card_pos.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, ?_⟩, by simpa [two_mul] using hcarry⟩⟩
    have hlog := Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
    omega

end OMA.R_Erdos396_erdos_396_R38_H2_R1

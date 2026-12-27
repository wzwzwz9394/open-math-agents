import OMAReductions.R_Erdos396_erdos_396_R46

namespace OMA.R_Erdos396_erdos_396_R46_H2_R1

open Nat Finset

/-- Local lemma for the progression. The final m digits are p-1, so subtracting
m needs no borrow and doubling produces at least m carries. -/
def H1 : Prop :=
  ∀ m n p : ℕ, m ≤ n → p.Prime → p ^ m ∣ n + 1 →
    (n.descFactorial m).factorization p ≤ n.centralBinom.factorization p

/-- Find a block on a prescribed small-prime progression whose product is
squarefree outside the cutoff and has one doubling carry for each such divisor. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n B : ℕ, m ≤ n ∧ m ≤ B ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ m ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial m →
      ¬ p ^ 2 ∣ n.descFactorial m ∧
      ∃ i : ℕ, 0 < i ∧ p ^ i ≤ 2 * (n % p ^ i)

lemma digit_bound (m n p : ℕ) (hm : m ≤ n) (hp : p.Prime)
    (h : (n.descFactorial m).factorization p ≤ n.centralBinom.factorization p) :
    m + (p.digits (n - m)).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum := by
  have leg (a : ℕ) : (p - 1) * a.factorial.factorization p + (p.digits a).sum = a := by
    rw [sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (digit_sum_le p a)]
  have hd : n.descFactorial m ≠ 0 := by
    simp [descFactorial_eq_zero_iff_lt, hm]
  have ha := leg n
  have hnLeg := leg n
  have hb := leg (2 * n)
  have hc := leg (n - m)
  have e := factorial_mul_descFactorial hm
  have f : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] using
      (choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega))
  have hn := factorial_ne_zero n
  have hz := (centralBinom_pos n).ne'
  have ea := congrArg (fun x : ℕ => x.factorization p) e
  have eb := congrArg (fun x : ℕ => x.factorization p) f
  simp only [Nat.factorization_mul (factorial_ne_zero _) hd, Nat.factorization_mul (mul_ne_zero hz hn) hn,
    Nat.factorization_mul hz hn, Finsupp.coe_add, Pi.add_apply] at ea eb
  rw [← eb, mul_add, mul_add] at hb
  rw [← ea, mul_add] at ha
  have := Nat.mul_le_mul_left (p - 1) h
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R46.H2 := by
  intro small blocks k
  obtain ⟨n, B, hn, _, hs, hl⟩ := blocks (k + 1) (by omega)
  refine ⟨n, hn, ?_⟩
  intro p hp hd
  apply digit_bound _ _ _ hn hp
  rcases le_or_gt p B with h | h
  · exact small _ _ _ hn hp (hs p hp h)
  obtain ⟨hsq, i, hi, hc⟩ := hl p hp h hd
  have hz : n.descFactorial (k + 1) ≠ 0 := by
    exact fun he => (Nat.not_lt_of_ge hn) (descFactorial_eq_zero_iff_lt.mp he)
  rw [hp.pow_dvd_iff_le_factorization hz] at hsq
  apply le_trans (show (n.descFactorial (k + 1)).factorization p ≤ 1 by omega)
  rw [centralBinom_eq_two_mul_choose, factorization_choose hp (by omega)
    (show Nat.log p (2 * n) < Nat.log p (2 * n) + i + 1 by omega)]
  apply Finset.card_pos.mpr
  exact ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hi, by omega⟩, by
    rwa [show 2 * n - n = n by omega, ← two_mul]⟩⟩

end OMA.R_Erdos396_erdos_396_R46_H2_R1

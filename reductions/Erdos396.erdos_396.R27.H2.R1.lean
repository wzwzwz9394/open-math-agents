import OMAReductions.R_Erdos396_erdos_396_R27

namespace OMA.R_Erdos396_erdos_396_R27_H2_R1

open Finset

/-- A single prime power in the interval covers the valuation in excess of
the factorial of the interval length. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime →
    ∃ a : ℕ, n % (p ^ a) ≤ k ∧
      (n.descFactorial (k + 1)).factorization p ≤ (k + 1).factorial.factorization p + a

/-- Find a simultaneous digit pattern. Whenever the last a base-p digits
represent a number at most k, doubling must produce at least a carries
plus a fixed allowance depending only on the window length and p. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, 3 * k + 3 ≤ n ∧
    ∀ p : ℕ, p.Prime → ∀ a : ℕ, n % (p ^ a) ≤ k →
      (k + 1).factorial.factorization p + a ≤
        ((Ico 1 (Nat.log p (n + n) + 1)).filter
          (fun i => p ^ i ≤ n % (p ^ i) + n % (p ^ i))).card

theorem interval_bound : H1 := by
  intro k n p hk hp
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hk).ne',
    Finsupp.add_apply, Nat.factorization_choose hp hk (Nat.lt_succ_self _)]
  let S := (Ico 1 (Nat.log p n + 1)).filter
    (fun i => p ^ i ≤ (k + 1) % (p ^ i) + (n - (k + 1)) % (p ^ i))
  change ∃ a : ℕ, n % (p ^ a) ≤ k ∧ _ + S.card ≤ _ + a
  by_cases h : S.Nonempty
  · let a := S.max' h
    have ha : a ∈ S := S.max'_mem h
    have hc := (mem_filter.mp ha).2
    refine ⟨a, ?_, Nat.add_le_add_left ?_ _⟩
    · have hmod : n % (p ^ a) =
          ((k + 1) % (p ^ a) + (n - (k + 1)) % (p ^ a)) % (p ^ a) := by
        rw [← Nat.add_mod, Nat.add_sub_of_le hk]
      rw [hmod, Nat.mod_eq_sub_mod hc]
      have hlt := Nat.mod_lt (n - (k + 1)) (pow_pos hp.pos a)
      have hle := Nat.mod_le (k + 1) (p ^ a)
      exact (Nat.mod_le _ _).trans (by omega)
    · have hs : S ⊆ Icc 1 a := by
        intro i hi
        exact mem_Icc.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1, S.le_max' i hi⟩
      simpa using card_le_card hs
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨0, by rw [pow_zero, Nat.mod_one]; exact Nat.zero_le _, by simp⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R27.H2 := by
  intro bound digits k
  obtain ⟨n, hn, hd⟩ := digits k
  have carry (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : n % (p ^ a) ≤ k) :
      (k + 1).factorial.factorization p + a ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    exact hd p hp a ha
  refine ⟨n, by omega, ?_, ?_⟩
  · intro m hm hp
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    have hres : n % (m ^ 1) ≤ k := by
      rw [pow_one, Nat.mod_eq_sub_mod hu]
      exact (Nat.mod_le _ _).trans (by omega)
    have hpos := carry m hp 1 hres
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
      (by omega) hu (by omega)] at hpos
    omega
  · intro p hp _
    obtain ⟨a, ha, hb⟩ := bound k n p (by omega) hp
    exact hb.trans (carry p hp a ha)

end OMA.R_Erdos396_erdos_396_R27_H2_R1

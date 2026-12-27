import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @josephabickel

open ArithmeticFunction ArithmeticFunction.sigma Finset

/-- Group a length-`5(t+1)` geometric sum into five-term blocks. -/
private lemma geom_group_five (p t : ℕ) :
    ∑ k ∈ range (5 * (t + 1)), p ^ k =
      (∑ i ∈ range 5, p ^ i) * ∑ j ∈ range (t + 1), p ^ (5 * j) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hlen : 5 * (t + 1 + 1) = 5 * (t + 1) + 5 := by ring
    rw [hlen, sum_range_add, ih]
    have hshift :
        ∑ k ∈ range 5, p ^ (5 * (t + 1) + k) =
          p ^ (5 * (t + 1)) * ∑ i ∈ range 5, p ^ i := by
      simp [pow_add, mul_sum]
    rw [hshift, add_comm, mul_comm (p ^ (5 * (t + 1))), ← mul_add]
    congr 1
    exact (add_comm _ _).trans (sum_range_succ _ _).symm

/-- `(1 + p + p^2 + p^3 + p^4) / 5` at `p = 10k+1`. -/
private lemma cyclotomic5_quot (k : ℕ) :
    ∑ i ∈ range 5, (10 * k + 1) ^ i =
      5 * (2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) := by
  simp [sum_range_succ]
  ring

theorem OMA.solution :
    OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1.H1 := by
  intro hpoly p e u hp hu hu1 hp1 h5
  have h1 := (ZMod.natCast_eq_natCast_iff' p 1 5).mp (by simpa using hp1)
  have h2 := hp.eq_two_or_odd
  obtain ⟨k, rfl⟩ : ∃ k, p = 10 * k + 1 := ⟨p / 10, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, e = 5 * t + 4 := ⟨e / 5, by omega⟩
  have := hp.two_le
  rw [sigma_one_apply_prime_pow hp, show 5 * t + 4 + 1 = 5 * (t + 1) by ring, geom_group_five,
    cyclotomic5_quot, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  exact hpoly k t u (by omega) hp hu hu1

import OMAReductions.R_mo_500007_R1_H2_R1_H1_R1
import Mathlib

/-! A uniform weighted bound for primes with small multiplicative order. -/

-- Credit: @bigdegenenergy

open Finset

namespace OMA.P_mo_500007_R1_H2_R1_H1_R1_H2
noncomputable section

private def cutoff (d : ℕ) : ℕ := (d * (Nat.log 2 d + 1)) ^ 2

private def lowOrder (a p : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ cutoff d ≤ p ∧ p ∣ a ^ d - 1

private def lowMass (a m : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ range m, if p.Prime ∧ lowOrder a p then Real.log p / p else 0

private def denominator (d : ℕ) : ℝ :=
  (d : ℝ) * ((Nat.log 2 d : ℝ) + 1) ^ 2

private theorem reciprocal_nonneg (d : ℕ) : 0 ≤ 1 / denominator d := by
  unfold denominator
  positivity

private theorem condensed_cap (m : ℕ) :
    (∑ j ∈ range m, 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 - 2 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hpos : 0 < (m : ℝ) + 1 := by positivity
    have hpos' : 0 < (m : ℝ) + 1 + 1 := by positivity
    have h : 1 / ((m : ℝ) + 1) ^ 2 ≤ 2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 1 + 1) := by
      field_simp
      nlinarith [m.cast_nonneg (α := ℝ)]
    linarith only [ih, h]

private theorem reciprocal_cap (m : ℕ) : (∑ d ∈ range m, 1 / denominator d) ≤ 2 := by
  have hmono ⦃i j : ℕ⦄ (hi : 0 < i) (hij : i ≤ j) :
      1 / denominator j ≤ 1 / denominator i := by
    apply one_div_le_one_div_of_le
    · unfold denominator
      have : (0 : ℝ) < i := by exact_mod_cast hi
      positivity
    · unfold denominator
      have hlogs : (Nat.log 2 i : ℝ) ≤ (Nat.log 2 j : ℝ) :=
        by exact_mod_cast Nat.log_mono_right hij
      have hcast : (i : ℝ) ≤ j := by exact_mod_cast hij
      gcongr
  calc
    _ ≤ ∑ d ∈ range (2 ^ m), 1 / denominator d :=
      sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_two_pow_self.le)
        (fun d _ _ ↦ reciprocal_nonneg d)
    _ ≤ 1 / denominator 0 + ∑ j ∈ range m, (2 ^ j : ℕ) • (1 / denominator (2 ^ j)) :=
      le_sum_condensed hmono m
    _ = ∑ j ∈ range m, 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [show 1 / denominator 0 = 0 by simp [denominator], zero_add]
      apply sum_congr rfl
      intro j _
      rw [nsmul_eq_mul, denominator, Nat.log_pow (by decide : 1 < 2), Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    _ ≤ 2 := (condensed_cap m).trans (sub_le_self _ (by positivity))

private theorem weight_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) / p := by
  rcases p.eq_zero_or_pos with rfl | hp
  · simp
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp)) p.cast_nonneg

private theorem sum_factors_log_le {q : ℕ} (hq : 0 < q) {s : Finset ℕ}
    (hs : s ⊆ q.primeFactors) :
    (∑ p ∈ s, Real.log (p : ℝ)) ≤ Real.log q := by
  have hdiv : (∏ p ∈ s, p) ∣ q :=
    (prod_dvd_prod_of_subset s q.primeFactors id hs).trans (Nat.prod_primeFactors_dvd q)
  have hpos : ∀ p ∈ s, 0 < (p : ℝ) := fun p hp ↦
    by exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hp)).pos
  rw [← Real.log_prod (fun p hp ↦ (hpos p hp).ne')]
  refine Real.log_le_log (prod_pos hpos) ?_
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hq hdiv

private noncomputable def row (a d p : ℕ) : ℝ := by
  classical
  exact if p.Prime ∧ 0 < d ∧ cutoff d ≤ p ∧ p ∣ a ^ d - 1
    then Real.log p / p else 0

private theorem row_nonneg (a d p : ℕ) : 0 ≤ row a d p := by
  unfold row
  split_ifs
  · exact weight_nonneg p
  · exact le_rfl

private theorem row_bound {a : ℕ} (ha : 2 ≤ a) (d m : ℕ) :
    (∑ p ∈ range m, row a d p) ≤ Real.log (a : ℝ) * (1 / denominator d) := by
  classical
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [row, denominator]
  let q := a ^ d - 1
  let s := (range m).filter fun p ↦ p.Prime ∧ 0 < d ∧ cutoff d ≤ p ∧ p ∣ q
  have hpow : 2 ≤ a ^ d := by
    calc
      2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ d := pow_le_pow_right₀ (by omega) (by omega)
  have hq : 0 < q := by dsimp [q]; omega
  have hs : s ⊆ q.primeFactors := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact Nat.mem_primeFactors.mpr ⟨h.1, h.2.2.2, hq.ne'⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcR : (0 : ℝ) < (cutoff d : ℝ) := by
    unfold cutoff
    exact_mod_cast (show 0 < (d * (Nat.log 2 d + 1)) ^ 2 by positivity)
  have hqlog : Real.log (q : ℝ) ≤ (d : ℝ) * Real.log a := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast hq)
    exact_mod_cast Nat.sub_le (a ^ d) 1
  calc
    (∑ p ∈ range m, row a d p) =
        ∑ p ∈ s, Real.log p / p := by simp [s, q, row, sum_filter]
    _ ≤ ∑ p ∈ s, Real.log p / (cutoff d : ℝ) := by
      apply sum_le_sum
      intro p hp
      have h := (mem_filter.mp hp).2
      exact div_le_div_of_nonneg_left
        (Real.log_nonneg (by exact_mod_cast h.1.one_le)) hcR
        (by exact_mod_cast h.2.2.1)
    _ = (∑ p ∈ s, Real.log p) / (cutoff d : ℝ) := by rw [sum_div]
    _ ≤ ((d : ℝ) * Real.log a) / (cutoff d : ℝ) :=
      div_le_div_of_nonneg_right ((sum_factors_log_le hq hs).trans hqlog) hcR.le
    _ = Real.log a * (1 / denominator d) := by
      unfold cutoff denominator
      push_cast
      field_simp

theorem low_bound : OMA.R_mo_500007_R1_H2_R1_H1_R1.H2 := by
  classical
  change ∀ a : ℕ, 2 ≤ a → ∀ m : ℕ, lowMass a m ≤ 2 * Real.log a
  intro a ha m
  have hlog : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  calc
    lowMass a m ≤ ∑ p ∈ range m, ∑ d ∈ range m, row a d p := by
      unfold lowMass
      apply sum_le_sum
      intro p hp
      split_ifs with h
      · obtain ⟨hprime, d, hd, hcut, hdvd⟩ := h
        have hle : d ≤ cutoff d := by
          unfold cutoff
          calc
            d ≤ d * (Nat.log 2 d + 1) := Nat.le_mul_of_pos_right _ (by omega)
            _ ≤ (d * (Nat.log 2 d + 1)) ^ 2 := by
              have h : 1 ≤ d * (Nat.log 2 d + 1) :=
                show 0 < d * (Nat.log 2 d + 1) by positivity
              conv_lhs => rw [← pow_one (d * (Nat.log 2 d + 1))]
              exact pow_le_pow_right₀ h (by decide)
        have hdmem : d ∈ range m :=
          mem_range.mpr ((hle.trans hcut).trans_lt (mem_range.mp hp))
        simpa [row, hprime, hd, hcut, hdvd] using
          (single_le_sum (fun e _ ↦ row_nonneg a e p) hdmem)
      · exact sum_nonneg (fun d _ ↦ row_nonneg a d p)
    _ = ∑ d ∈ range m, ∑ p ∈ range m, row a d p := sum_comm
    _ ≤ ∑ d ∈ range m, Real.log a * (1 / denominator d) :=
      sum_le_sum (fun d _ ↦ row_bound ha d m)
    _ = (∑ d ∈ range m, 1 / denominator d) * Real.log a := by rw [mul_comm, mul_sum]
    _ ≤ 2 * Real.log a := mul_le_mul_of_nonneg_right (reciprocal_cap m) hlog

end

end OMA.P_mo_500007_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_500007_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_500007_R1_H2_R1_H1_R1_H2.low_bound
